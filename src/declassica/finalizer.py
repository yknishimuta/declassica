from __future__ import annotations

import hashlib
import json
import os
import shutil
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Callable, Mapping, Sequence
from uuid import uuid4


class FinalizationError(RuntimeError):
    pass


class InventoryCompletenessError(FinalizationError):
    pass


class AuditCompletenessError(FinalizationError):
    pass


def _canonical_json(value: object) -> bytes:
    return json.dumps(
        value, ensure_ascii=False, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")


def _digest(value: object) -> str:
    return hashlib.sha256(_canonical_json(value)).hexdigest()


def _duplicate_ids(ids: Sequence[str]) -> tuple[str, ...]:
    counts = Counter(ids)
    return tuple(sorted(item for item, count in counts.items() if count != 1))


def validate_inventory_ids(
    expected: Sequence[str], observed: Sequence[str]
) -> None:
    expected_duplicates = _duplicate_ids(expected)
    observed_duplicates = _duplicate_ids(observed)
    if expected_duplicates or observed_duplicates:
        raise InventoryCompletenessError(
            "duplicate inventory IDs: "
            f"expected={expected_duplicates}, observed={observed_duplicates}"
        )
    expected_set = set(expected)
    observed_set = set(observed)
    missing = tuple(sorted(expected_set - observed_set))
    unexpected = tuple(sorted(observed_set - expected_set))
    if missing or unexpected:
        raise InventoryCompletenessError(
            f"inventory IDs differ: missing={missing}, unexpected={unexpected}"
        )


def validate_audits(
    required_declarations: Sequence[str], audits: Mapping[str, str]
) -> None:
    try:
        validate_inventory_ids(required_declarations, tuple(audits))
    except InventoryCompletenessError as error:
        raise AuditCompletenessError(f"incomplete declaration audits: {error}") from error
    for declaration in required_declarations:
        output = audits[declaration].strip()
        if not output:
            raise AuditCompletenessError(
                f"empty assumption audit for {declaration}"
            )
        if "Axioms:" in output or "Assumptions:" in output:
            raise AuditCompletenessError(
                f"forbidden assumptions in audit for {declaration}"
            )


@dataclass(frozen=True)
class DependencyOrigin:
    logical_id: str
    physical_path: str
    sha256: str
    generation_id: str


def validate_dependency_origins(
    expected: Mapping[str, DependencyOrigin],
    observed: Mapping[str, DependencyOrigin],
) -> None:
    validate_inventory_ids(tuple(expected), tuple(observed))
    differences = {
        logical_id: {
            "expected": asdict(expected[logical_id]),
            "observed": asdict(observed[logical_id]),
        }
        for logical_id in expected
        if expected[logical_id] != observed[logical_id]
    }
    if differences:
        raise FinalizationError(f"dependency origin mismatch: {differences}")


@dataclass(frozen=True)
class GenerationManifest:
    schema_version: int
    case_id: str
    contract_sha256: str
    profile_sha256: str
    environment: Mapping[str, str]
    dependencies: Mapping[str, str]
    inputs: Mapping[str, str]
    generated: Mapping[str, str]
    clients: Mapping[str, str]
    checker: Mapping[str, str]
    generation_id: str

    @classmethod
    def create(
        cls,
        *,
        case_id: str,
        contract_sha256: str,
        profile_sha256: str,
        environment: Mapping[str, str],
        dependencies: Mapping[str, str],
        inputs: Mapping[str, str],
        generated: Mapping[str, str],
        clients: Mapping[str, str],
        checker: Mapping[str, str],
    ) -> "GenerationManifest":
        payload = {
            "schema_version": 1,
            "case_id": case_id,
            "contract_sha256": contract_sha256,
            "profile_sha256": profile_sha256,
            "environment": dict(environment),
            "dependencies": dict(dependencies),
            "inputs": dict(inputs),
            "generated": dict(generated),
            "clients": dict(clients),
            "checker": dict(checker),
        }
        return cls(**payload, generation_id=_digest(payload))

    @classmethod
    def from_dict(cls, value: Mapping[str, object]) -> "GenerationManifest":
        manifest = cls(
            schema_version=int(value["schema_version"]),
            case_id=str(value["case_id"]),
            contract_sha256=str(value["contract_sha256"]),
            profile_sha256=str(value["profile_sha256"]),
            environment=dict(value["environment"]),  # type: ignore[arg-type]
            dependencies=dict(value["dependencies"]),  # type: ignore[arg-type]
            inputs=dict(value["inputs"]),  # type: ignore[arg-type]
            generated=dict(value["generated"]),  # type: ignore[arg-type]
            clients=dict(value["clients"]),  # type: ignore[arg-type]
            checker=dict(value["checker"]),  # type: ignore[arg-type]
            generation_id=str(value["generation_id"]),
        )
        if _digest(manifest.digest_payload()) != manifest.generation_id:
            raise FinalizationError("generation ID does not match bound payload")
        return manifest

    def digest_payload(self) -> dict[str, object]:
        value = asdict(self)
        del value["generation_id"]
        return value

    def as_dict(self) -> dict[str, object]:
        return asdict(self)


@dataclass(frozen=True)
class ReuseDecision:
    reusable: bool
    invalidated_by: tuple[str, ...]


def reuse_decision(
    prior: GenerationManifest, requested: GenerationManifest
) -> ReuseDecision:
    if prior.generation_id == requested.generation_id:
        return ReuseDecision(True, ())
    prior_payload = prior.digest_payload()
    requested_payload = requested.digest_payload()
    changed = tuple(
        key
        for key in prior_payload
        if prior_payload[key] != requested_payload.get(key)
    )
    return ReuseDecision(False, changed)


def validate_file_hashes(root: Path, expected: Mapping[str, str]) -> None:
    paths = tuple(root.rglob("*"))
    if any(path.is_symlink() for path in paths):
        raise FinalizationError("accepted tree must own its artifacts")
    observed_paths = tuple(
        sorted(str(path.relative_to(root)) for path in paths if path.is_file())
    )
    validate_inventory_ids(tuple(expected), observed_paths)
    wrong = {
        relative: {
            "expected": digest,
            "observed": hashlib.sha256((root / relative).read_bytes()).hexdigest(),
        }
        for relative, digest in expected.items()
        if hashlib.sha256((root / relative).read_bytes()).hexdigest() != digest
    }
    if wrong:
        raise FinalizationError(f"generated file hash mismatch: {wrong}")


def _validate_native_evidence(manifest: GenerationManifest, evidence: Mapping | None, root: Path) -> None:
    """Bind native acceptance to the same generation as the seven host gates."""
    if "native_codec" not in manifest.checker:
        return
    if not isinstance(evidence, Mapping):
        raise FinalizationError("native generation requires host acceptance evidence")
    gates = evidence.get("gates")
    gate_names = {"G-TYPE", "G-ASSUMPTIONS", "G-COMPLETE", "G-REPLAY",
                  "G-COVERAGE", "G-CLOSURE", "G-COMPUTATION"}
    if (not isinstance(gates, Mapping) or gates.keys() != gate_names
            or any(not isinstance(gate, Mapping) or gate.get("status") != "PASS"
                   for gate in gates.values())):
        raise FinalizationError("native publication requires all seven passing gates")
    native = evidence.get("native")
    readback = manifest.generated.get("native-readback.json")
    closure = manifest.generated.get("native-closure.json")
    if (not isinstance(native, Mapping) or not readback or not closure
            or native.get("sha256") != readback
            or gates["G-TYPE"].get("native_evidence_sha256") != readback
            or gates["G-CLOSURE"].get("native_evidence_sha256") != closure):
        raise FinalizationError("native readback and closure must be bound to the same generation")
    if _digest(gates) != manifest.checker.get("native_gates_sha256"):
        raise FinalizationError("native gate digest differs")
    readback_report = json.loads((root / "native-readback.json").read_text())
    if readback_report.get("codec") != manifest.checker["native_codec"]:
        raise FinalizationError("native readback codec differs from generation")
    declarations = readback_report["declarations"]
    count = len(declarations)
    if (not count or count != native.get("declarations")
            or count != gates["G-ASSUMPTIONS"].get("native_audited_declarations")
            or count != gates["G-COVERAGE"].get("declarations")):
        raise FinalizationError("native declaration inventory differs")
    clients = {module.rsplit(".", 1)[-1]: sha for module, sha in manifest.clients.items()}
    if not clients or len(clients) != len(manifest.clients) or any(
        manifest.generated.get(f"client/{name}.v") != sha for name, sha in clients.items()
    ):
        raise FinalizationError("native client source inventory differs")
    client_outputs = {f"{name}.v": manifest.generated.get(f"client/{name}.vo") for name in clients}
    if None in client_outputs.values() or gates["G-REPLAY"].get("client_vo_sha256") != client_outputs:
        raise FinalizationError("native client compiled artifacts differ")
    loaded = json.loads((root / "native-closure.json").read_text())["actual_artifacts"]
    expected_target_objects = {f"target/{name}": sha for name, sha in manifest.generated.items()
                               if name.endswith(".vo")}
    if (loaded != gates["G-CLOSURE"].get("actual_artifacts")
            or {name: sha for name, sha in loaded.items() if name.startswith("target/")}
            != expected_target_objects
            or any(manifest.dependencies.get(name) != sha for name, sha in loaded.items()
                   if not name.startswith("target/"))):
        raise FinalizationError("native closure artifacts differ")


def load_verified_receipt(path: Path) -> GenerationManifest:
    value = json.loads(path.read_text(encoding="utf-8"))
    claimed = value.pop("receipt_sha256", None)
    if not claimed or _digest(value) != claimed:
        raise FinalizationError("receipt digest mismatch")
    if value.get("status") != "VERIFIED":
        raise FinalizationError("receipt is not VERIFIED")
    manifest = GenerationManifest.from_dict(value["generation"])
    accepted = path.parent / "accepted"
    if not accepted.is_dir():
        raise FinalizationError("verified receipt has no co-published accepted tree")
    validate_file_hashes(accepted, manifest.generated)
    _validate_native_evidence(manifest, value.get("evidence"), accepted)
    return manifest


def _write_json(path: Path, value: object) -> None:
    path.write_text(
        json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )


def _sync_path(path: Path) -> None:
    descriptor = os.open(path, os.O_RDONLY)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def atomic_publish(
    candidate: Path,
    output_root: Path,
    manifest: GenerationManifest,
    *,
    evidence: Mapping[str, object] | None = None,
    before_commit: Callable[[], None] | None = None,
) -> Path:
    """Publish a complete generation behind one atomic `current` switch.

    Hidden preparation directories and unreferenced complete generations are
    never considered successful. A receipt and accepted tree are members of
    the same immutable generation directory.
    """

    if not candidate.is_dir():
        raise FinalizationError(f"candidate directory is missing: {candidate}")
    validate_file_hashes(candidate, manifest.generated)
    _validate_native_evidence(manifest, evidence, candidate)
    output_root.mkdir(parents=True, exist_ok=True)
    generations = output_root / "generations"
    generations.mkdir(exist_ok=True)
    destination = generations / manifest.generation_id
    if destination.exists():
        raise FinalizationError(
            f"generation already exists and is immutable: {manifest.generation_id}"
        )
    preparation = output_root / f".publish-{uuid4().hex}"
    try:
        preparation.mkdir()
        shutil.copytree(candidate, preparation / "accepted")
        validate_file_hashes(preparation / "accepted", manifest.generated)
        receipt_payload = {
            "schema_version": 1,
            "status": "VERIFIED",
            "generation": manifest.as_dict(),
            "evidence": dict(evidence or {}),
        }
        receipt_payload["receipt_sha256"] = _digest(receipt_payload)
        _write_json(preparation / "receipt.json", receipt_payload)
        for directory, _directories, files in os.walk(preparation, topdown=False):
            for filename in files:
                _sync_path(Path(directory) / filename)
            _sync_path(Path(directory))
        if before_commit is not None:
            before_commit()
        os.replace(preparation, destination)
        _sync_path(generations)
        temporary_link = output_root / f".current-{uuid4().hex}"
        temporary_link.symlink_to(destination.relative_to(output_root), True)
        os.replace(temporary_link, output_root / "current")
        _sync_path(output_root)
    finally:
        if preparation.exists():
            shutil.rmtree(preparation)
    return destination
