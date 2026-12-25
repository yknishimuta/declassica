"""Portable release wrapper for the fixed Rocq 9.2 selective Sets profile.

The external release anchor pins templates and checker sources. The runtime
environment supplies locations, which are then checked by content and kernel.
"""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import re
import shutil

from .isolation import require_run_destination
from .native_protocol import canonical, strict_json
from .toolchain_lock import validate_installation


DATA = Path(__file__).resolve().parent / "data/release_sets92"
STATUS = "SELECTIVE_LOCAL_VERIFIED"
SCHEMA = "declassica.release-sets92-receipt.v1"
RUNTIME = Path("src/declassica/data/selective_sets92")
FILES = ("selection-template.json", "toolchain-lock-template.json",
         "foundation-correspondence-template.json", "client-bindings-template.json",
         "foundation-profile-template.json", "checker-source-pins.json",
         "foundation-certificate-template.json")
FOUNDATION_FILES = ("kernel.log", "AuditFoundation0.v", "AuditFoundation1.v",
                    "Stdlib/Sets/Ensembles.v", "Stdlib/Sets/Ensembles.vo",
                    "Stdlib/Sets/Finite_sets.v", "Stdlib/Sets/Finite_sets.vo",
                    "Stdlib/Sets/Powerset_facts.v", "Stdlib/Sets/Powerset_facts.vo")


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def _file(path: Path, expected: str, reason: str) -> Path:
    require(path.is_file() and not path.is_symlink() and digest(path) == expected,
            reason)
    return path


def _write(path: Path, value: dict) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
    return digest(path)


def _expand(value: object, replacements: dict[str, str]) -> object:
    if isinstance(value, str):
        for old, new in replacements.items():
            value = value.replace(old, new)
        require("${" not in value, "UNRESOLVED_PORTABLE_INPUT")
        return value
    if isinstance(value, list):
        return [_expand(item, replacements) for item in value]
    if isinstance(value, dict):
        return {key: _expand(item, replacements) for key, item in value.items()}
    return value


def _anchor(companion: Path, path: Path, sha256: str) -> tuple[dict, dict]:
    anchor = strict_json(_file(path, sha256, "EXTERNAL_ANCHOR_DRIFT").read_bytes())
    require(anchor.get("schema") == "declassica.release-sets92-anchor.v1"
            and anchor.get("version") == "0.2.0a3"
            and anchor.get("environment_id") == "p06-r2-sets92-foundation-v3",
            "RELEASE_ANCHOR_SCOPE")
    _file(Path(__file__), anchor["wrapper_sha256"], "RUNNING_WRAPPER_DRIFT")
    _file(companion / "src/declassica/release_sets92.py", anchor["wrapper_sha256"],
          "COMPANION_WRAPPER_DRIFT")
    _file(companion / "pyproject.toml", anchor["metadata_sha256"], "METADATA_DRIFT")
    for relative, expected in anchor["product_sources"].items():
        _file(Path(__file__).resolve().parent / Path(relative).name, expected,
              "RUNNING_DEPENDENCY_DRIFT:" + relative)
        _file(companion / relative, expected, "COMPANION_DEPENDENCY_DRIFT:" + relative)
    for relative, expected in anchor["checker_sources"].items():
        _file(Path(__file__).resolve().parent / Path(relative).name, expected,
              "RUNNING_CHECKER_DRIFT:" + relative)
        _file(companion / relative, expected, "COMPANION_CHECKER_DRIFT:" + relative)
    for name, expected in anchor["templates"].items():
        _file(DATA / name, expected, "TEMPLATE_DRIFT:" + name)
        _file(companion / "src/declassica/data/release_sets92" / name, expected,
              "COMPANION_TEMPLATE_DRIFT:" + name)
    require(set(anchor["templates"]) == set(FILES), "TEMPLATE_SCOPE")
    require(set(anchor["foundation_files"]) == set(FOUNDATION_FILES),
            "FOUNDATION_FILE_SCOPE")
    profile = strict_json((DATA / "foundation-profile-template.json").read_bytes())
    return anchor, profile


def _snapshot(companion: Path, anchor: dict) -> dict:
    marker = strict_json((companion / "SNAPSHOT.json").read_bytes())
    files = marker.get("sha256")
    require(isinstance(files, dict) and re.fullmatch(r"[0-9a-f]{40}",
                                                  marker.get("commit", "")),
            "COMPANION_SNAPSHOT_SCHEMA")
    require(marker["commit"] == anchor["source_commit"]
            and hashlib.sha256(canonical(files)).hexdigest()
            == anchor["source_inventory_sha256"], "COMPANION_SNAPSHOT_PIN")
    for relative, expected in files.items():
        path = companion / relative
        _file(path, expected, "COMPANION_FILE_DRIFT:" + relative)
    actual = {str(path.relative_to(companion)) for path in companion.rglob("*")
              if path.is_file() and path.name != "SNAPSHOT.json"}
    require(actual == set(files), "COMPANION_UNREVIEWED_FILE")
    return marker


def _environment(path: Path, anchor: dict) -> tuple[dict, Path, Path, Path]:
    env = strict_json(path.read_bytes())
    require(env.get("schema") == "declassica.release-sets92-environment.v1"
            and set(env) == {"schema", "toolchain_prefix", "engine_root",
                             "foundation_root"},
            "ENVIRONMENT_SCHEMA")
    toolchain = Path(env["toolchain_prefix"]).resolve(strict=True)
    engine = Path(env["engine_root"]).resolve(strict=True)
    foundation = Path(env["foundation_root"]).resolve(strict=True)
    require(toolchain.is_dir() and engine.is_dir() and not toolchain.is_symlink()
            and not engine.is_symlink() and foundation.is_dir()
            and not foundation.is_symlink(), "ENVIRONMENT_PATH")
    return env, toolchain, engine, foundation


def _configure(repository: Path, selection_sha: str, lock_sha: str,
               profile_sha: str, bindings_sha: str) -> None:
    from . import (selective_builder, selective_foundation,
                   selective_foundation_certify as certify,
                   selective_local_freeze as freeze,
                   selective_local_receipt as receipt,
                   selective_product_checker as checker,
                   selective_verification_core as core)
    data = repository / RUNTIME
    selective_builder.REPO = repository
    selective_foundation.REPO = repository
    certify.ROOT = repository
    certify.DATA = data
    certify.SELECTION_SHA256 = selection_sha
    certify.LOCK_SHA256 = lock_sha
    core.REPO = repository
    checker.REPO = repository
    checker.R2_SELECTION_SHA256 = selection_sha
    checker.R2_PROFILE_SHA256 = profile_sha
    checker.R2_CLIENT_BINDINGS_SHA256 = bindings_sha
    checker.APPROVED[selection_sha] = {
        "environment_id": "p06-r2-sets92-foundation-v3",
        "toolchain_lock_sha256": lock_sha,
        "foundation_profile_sha256": profile_sha,
    }
    freeze.REPO = repository
    freeze.SELECTION = data / "selection.json"
    freeze.PROFILE = data / "foundation-profile-r2.json"
    receipt.REPO = repository
    receipt.R2_SELECTION_SHA256 = selection_sha
    receipt.R2_PROFILE_SHA256 = profile_sha
    receipt.R2_CLIENT_BINDINGS_SHA256 = bindings_sha


def _prepare(companion: Path, environment: Path, anchor: dict,
             profile_template: dict, output: Path, *, create: bool,
             recheck_output: Path | None = None) -> dict:
    from . import selective_foundation_certify as certify
    from .selective_foundation_verify import verify as verify_foundation
    _snapshot(companion, anchor)
    _, toolchain, engine, supplied_foundation = _environment(environment, anchor)
    repository = output / "source"
    if create:
        shutil.copytree(companion, repository)
    else:
        require(repository.is_dir() and not repository.is_symlink(), "SOURCE_COPY_MISSING")
    data = repository / RUNTIME
    replacements = {"${TOOLCHAIN_PREFIX}": str(toolchain),
                    "${ENGINE_ROOT}": str(engine)}
    portable = repository / "src/declassica/data/release_sets92"
    lock = _expand(strict_json((portable / "toolchain-lock-template.json").read_bytes()),
                   replacements)
    lock_path = data / "locks/toolchain.native-dev.lock.json"
    if create:
        lock_sha = _write(lock_path, lock)
    else:
        lock_sha = digest(_file(lock_path, digest(lock_path), "RUNTIME_LOCK_MISSING"))
        require(strict_json(lock_path.read_bytes()) == lock, "RUNTIME_LOCK_DRIFT")
    require(lock.get("prefix") == str(toolchain)
            and lock.get("installation_sha256") == anchor["installation_sha256"],
            "TOOLCHAIN_LOCK_SCOPE")
    validate_installation(lock)
    replacements["${RUNTIME_LOCK_SHA256}"] = lock_sha
    selection = _expand(strict_json((portable / "selection-template.json").read_bytes()),
                        replacements)
    selection_path = data / "selection.json"
    if create:
        selection_sha = _write(selection_path, selection)
    else:
        require(strict_json(selection_path.read_bytes()) == selection,
                "RUNTIME_SELECTION_DRIFT")
        selection_sha = digest(selection_path)
    require(selection["toolchain_lock"] == {
        "path": str(RUNTIME / "locks/toolchain.native-dev.lock.json"),
        "sha256": lock_sha}, "SELECTION_LOCK_SCOPE")
    _configure(repository, selection_sha, lock_sha, "", "")
    foundation = output / "foundation"
    if create:
        foundation.mkdir()
    else:
        require(foundation.is_dir() and not foundation.is_symlink(),
                "FOUNDATION_COPY_MISSING")
    for relative, expected in anchor["foundation_files"].items():
        source = supplied_foundation / relative
        require(source.resolve(strict=True).is_relative_to(supplied_foundation),
                "FOUNDATION_SOURCE_OUTSIDE_ROOT")
        _file(source, expected, "SUPPLIED_FOUNDATION_DRIFT:" + relative)
        target = foundation / relative
        if create:
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        require(target.resolve(strict=True).is_relative_to(foundation),
                "FOUNDATION_COPY_OUTSIDE_ROOT")
        _file(target, expected, "FOUNDATION_COPY_DRIFT:" + relative)
    certificate = _expand(strict_json((portable / "foundation-certificate-template.json")
                                      .read_bytes()), {**replacements,
            "${FOUNDATION_ROOT}": str(foundation),
            "${RUNTIME_SELECTION_SHA256}": selection_sha,
            "${RUNTIME_LOCK_SHA256}": lock_sha})
    cert_path = foundation / "certificate.json"
    if create:
        cert_sha = _write(cert_path, certificate)
    else:
        require(strict_json(cert_path.read_bytes()) == certificate,
                "FOUNDATION_CERTIFICATE_DRIFT")
        cert_sha = digest(cert_path)
    expected_modules = profile_template["modules"]
    require(certificate["root"] == str(foundation)
            and certificate["vo_sha256"] == anchor["foundation_vo_sha256"]
            and certificate["vo_sha256"] == {name: row["vo_sha256"]
                                             for name, row in expected_modules.items()}
            and certificate["source_sha256"] == {name: row["source_sha256"]
                                                 for name, row in expected_modules.items()},
            "FOUNDATION_ARTIFACT_UNCERTIFIED")
    fa = {"schema": "declassica.selective-sets92-foundation-anchor.v1",
          "id": "rel01r-sets92-foundation-v1", "certifier_commit": "548ad22",
          "certifier_sha256": digest(Path(certify.__file__)),
          "selection_sha256": selection_sha, "toolchain_lock_sha256": lock_sha,
          "certificate": {"path": str(cert_path),
                          "sha256": cert_sha},
          "modules": list(certify.MODULES),
          "scope": "Rocq 9.2.0 -boot; three fixed Sets modules"}
    fa_path = data / "foundation-anchor-r2.json"
    if create:
        fa_sha = _write(fa_path, fa)
    else:
        require(strict_json(fa_path.read_bytes()) == fa, "FOUNDATION_ANCHOR_DRIFT")
        fa_sha = digest(fa_path)
    # The verification method performs fresh kernel and declaration readback.
    require(create or recheck_output is not None, "RECHECK_OUTPUT_MISSING")
    verification = (output if create else recheck_output) / "foundation-precheck"
    verified = verify_foundation(fa_path, fa_sha, verification)
    require(verified["status"] == "FOUNDATION_CERTIFIED", "FOUNDATION_RECHECK")
    repl = {**replacements, "${RUNTIME_SELECTION_SHA256}": selection_sha,
            "${RUNTIME_FOUNDATION_ANCHOR_SHA256}": fa_sha,
            "${RUNTIME_CERTIFICATE_SHA256}": cert_sha}
    correspondence = _expand(strict_json((portable / "foundation-correspondence-template.json").read_bytes()), repl)
    correspondence_path = data / "foundation-correspondence-r2.json"
    if create:
        correspondence_sha = _write(correspondence_path, correspondence)
    else:
        require(strict_json(correspondence_path.read_bytes()) == correspondence,
                "CORRESPONDENCE_DRIFT")
        correspondence_sha = digest(correspondence_path)
    repl["${RUNTIME_CORRESPONDENCE_SHA256}"] = correspondence_sha
    profile = _expand(copy.deepcopy(profile_template), repl)
    profile_path = data / "foundation-profile-r2.json"
    if create:
        profile_sha = _write(profile_path, profile)
    else:
        require(strict_json(profile_path.read_bytes()) == profile,
                "FOUNDATION_PROFILE_DRIFT")
        profile_sha = digest(profile_path)
    bindings = _expand(strict_json((portable / "client-bindings-template.json").read_bytes()), repl)
    bindings_path = data / "client-bindings-r2.json"
    if create:
        bindings_sha = _write(bindings_path, bindings)
    else:
        require(strict_json(bindings_path.read_bytes()) == bindings,
                "CLIENT_BINDINGS_DRIFT")
        bindings_sha = digest(bindings_path)
    _configure(repository, selection_sha, lock_sha, profile_sha, bindings_sha)
    from . import selective_local_receipt as receipt
    old_anchor = strict_json((repository / "src/declassica/data/release_sets92/checker-source-pins.json").read_bytes())
    derived = {**old_anchor, "id": "rel01r-sets92-local-checker-v1",
               "checker_commit": "REL-01R", "selection_sha256": selection_sha,
               "toolchain_lock_sha256": lock_sha,
               "foundation_anchor_sha256": fa_sha,
               "foundation_profile_sha256": profile_sha,
               "client_bindings_sha256": bindings_sha}
    checker_anchor = data / "checker-anchor-r2-v2.json"
    if create:
        checker_anchor_sha = _write(checker_anchor, derived)
    else:
        require(strict_json(checker_anchor.read_bytes()) == derived,
                "CHECKER_ANCHOR_DRIFT")
        checker_anchor_sha = digest(checker_anchor)
    receipt.anchored(checker_anchor, checker_anchor_sha)
    marker = {"schema": "declassica.release-sets92-materialization.v1",
              "source_commit": strict_json((repository / "SNAPSHOT.json").read_bytes())["commit"],
              "selection_sha256": selection_sha}
    marker_path = repository / "RELEASE_ENVIRONMENT.json"
    if create:
        _write(marker_path, marker)
    else:
        require(strict_json(marker_path.read_bytes()) == marker,
                "MATERIALIZATION_MARKER_DRIFT")
    return {"repository": repository, "selection": selection, "selection_sha256": selection_sha,
            "foundation_anchor": fa_path, "foundation_anchor_sha256": fa_sha,
            "checker_anchor": checker_anchor, "checker_anchor_sha256": checker_anchor_sha,
            "installation_sha256": lock["installation_sha256"]}


def _result(anchor: dict, anchor_sha256: str, prepared: dict,
            independent: dict, inner: Path) -> dict:
    return {"schema": "declassica.release-sets92-check.v1", "status": STATUS,
            "release_anchor_sha256": anchor_sha256,
            "source_commit": anchor["source_commit"],
            "selection_template_sha256": anchor["templates"]["selection-template.json"],
            "installation_sha256": prepared["installation_sha256"],
            "foundation_template_sha256": anchor["templates"]["foundation-certificate-template.json"],
            "runtime_certificate_sha256": digest(prepared["repository"].parent
                                                 / "foundation/certificate.json"),
            "foundation_vo_sha256": anchor["foundation_vo_sha256"],
            "generation_id": independent["generation_id"],
            "inner_receipt_sha256": digest(inner),
            "checker_anchor_sha256": prepared["checker_anchor_sha256"],
            "scope": "fixed Rocq 9.2 Sets two theorems and three clients"}


def issue(companion: Path, environment: Path, anchor_path: Path,
          anchor_sha256: str, output: Path) -> Path:
    from .selective_builder import run_pipeline
    from .selective_local_freeze import freeze
    from .selective_product_checker import check
    from .selective_local_receipt import issue as issue_inner, verify_receipt
    companion = companion.resolve(strict=True)
    anchor, profile = _anchor(companion, anchor_path, anchor_sha256)
    _, toolchain, engine, foundation = _environment(environment, anchor)
    output = require_run_destination(output, (companion, toolchain, engine,
                                               foundation, anchor_path))
    require(not output.exists(), "OUTPUT_EXISTS")
    output.mkdir(parents=True)
    prepared = _prepare(companion, environment, anchor, profile, output, create=True)
    generation = output / "generation"
    run_pipeline(prepared["selection"], generation,
                 foundation_anchor=prepared["foundation_anchor"],
                 foundation_anchor_sha256=prepared["foundation_anchor_sha256"])
    check_input = freeze(generation)
    checker_output = output / "checker"
    checker_output.mkdir()
    checked = check(check_input, checker_output)
    checked["input_file_sha256"] = digest(generation / "p02-input.json")
    (checker_output / "result.json").write_text(json.dumps(checked, indent=2) + "\n")
    inner = issue_inner(generation / "p02-input.json", checker_output / "result.json",
                        prepared["checker_anchor"], prepared["checker_anchor_sha256"],
                        output / "receipt-issuer")
    independent = verify_receipt(inner, generation / "p02-input.json",
                                 prepared["checker_anchor"],
                                 prepared["checker_anchor_sha256"],
                                 output / "receipt-recheck")
    require(independent["status"] == STATUS, "INDEPENDENT_RECHECK_INCOMPLETE")
    result = _result(anchor, anchor_sha256, prepared, independent, inner)
    outer = {"schema": SCHEMA, "status": STATUS, "check": result,
             "check_sha256": hashlib.sha256(canonical(result)).hexdigest()}
    path = output / "receipt.json"
    path.write_bytes(canonical(outer) + b"\n")
    return path


def reverify(companion: Path, environment: Path, receipt_path: Path,
             anchor_path: Path, anchor_sha256: str, output: Path) -> dict:
    from .selective_local_receipt import verify_receipt
    companion = companion.resolve(strict=True)
    anchor, profile = _anchor(companion, anchor_path, anchor_sha256)
    saved = strict_json(receipt_path.read_bytes())
    require(saved.get("schema") == SCHEMA and saved.get("status") == STATUS
            and saved.get("check_sha256") == hashlib.sha256(canonical(saved.get("check"))).hexdigest()
            and saved["check"].get("release_anchor_sha256") == anchor_sha256,
            "RELEASE_RECEIPT_BINDING")
    run = receipt_path.parent.resolve(strict=True)
    output = require_run_destination(output, (companion, run, anchor_path))
    require(not output.exists(), "OUTPUT_EXISTS")
    prepared = _prepare(companion, environment, anchor, profile, run,
                        create=False, recheck_output=output)
    generation = run / "generation"
    inner = run / "receipt-issuer/receipt.json"
    require(digest(inner) == saved["check"]["inner_receipt_sha256"],
            "INNER_RECEIPT_DRIFT")
    actual = verify_receipt(inner, generation / "p02-input.json",
                            prepared["checker_anchor"],
                            prepared["checker_anchor_sha256"], output / "receipt-recheck")
    require(actual["status"] == STATUS
            and canonical(_result(anchor, anchor_sha256, prepared, actual, inner))
            == canonical(saved["check"]), "RELEASE_RECEIPT_CONTENT_DRIFT")
    return actual
