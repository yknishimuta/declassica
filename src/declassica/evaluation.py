"""Read-only evaluation ledger for run results and published generations."""
from __future__ import annotations

import csv
import json
import sys
from collections import Counter
from pathlib import Path

from .finalizer import FinalizationError, _digest, load_verified_receipt
from .project import _sha256


def case_list(repository: Path) -> list[dict]:
    catalog = json.loads((repository / "docs/baseline/references/cases.json").read_text())
    activated = {}
    for path in sorted((repository / "cases").rglob("activation.json")):
        case = json.loads(path.read_text())
        activated[case["case_id"]] = str(path.relative_to(repository))
    cases = {case["id"]: {"case_id": case["id"], "split": case["split"],
                          "files": case["target_file_count"],
                          "activation": activated.pop(case["id"], None)}
             for case in catalog["cases"]}
    for row in catalog["cases"]:
        if "command" in row:
            cases[row["id"]]["command"] = row["command"]
    for name, path in activated.items():
        cases[name] = {"case_id": name, "activation": path,
                       "split": "local", "files": None}
    for path in sorted((repository / "cases/evaluation").glob("*.json")):
        plan = json.loads(path.read_text())
        if "case_id" not in plan:
            continue
        entry = cases.setdefault(plan["case_id"], {
            "case_id": plan["case_id"], "activation": None, "split": plan["split"],
            "files": plan["target_file_count"],
        })
        entry["fixed_evaluation_plan"] = str(path.relative_to(repository))
    return list(cases.values())


def inspect(path: Path, expected: dict | None = None) -> dict:
    manifest = load_verified_receipt(path)
    observed = {
        "generation": manifest.generation_id, "inputs": _digest(manifest.inputs),
        "contract": manifest.contract_sha256, "profile": manifest.profile_sha256,
        "checker": _digest(manifest.checker),
    }
    for key, digest in (expected or {}).items():
        if observed[key] != digest:
            raise FinalizationError(f"receipt binding mismatch: {key}")
    return {"status": "VERIFIED", "binding": observed, "case_id": manifest.case_id}


def dependency_delta(data: dict) -> dict:
    result = data.get("evidence", data)
    dependency = result.get("classical_dependency") or result.get("classical_dependency_diff", {})
    before, after = dependency.get("before"), dependency.get("after")
    if not isinstance(before, dict) or not isinstance(after, dict) or not before:
        return {"before": None, "after": None, "removed": None, "new": None,
                "legacy": dependency or None}
    comparable = before.keys() & after.keys()
    return {
        "before": sorted(name for name in before if before[name]),
        "after": sorted(name for name in after if after[name]),
        "removed": sorted(name for name in comparable if before[name] and not after[name]),
        "new": sorted(name for name in comparable if after[name] and not before[name]),
        "audited_before": len(before), "audited_after": len(after),
    }


def ledger_row(path: Path, historical: dict | None = None) -> dict:
    data = json.loads(path.read_text())
    evidence = data.get("evidence", {})
    generation = data.get("generation", {})
    receipt = (path if "receipt_sha256" in data and generation else
               path.parent / data["receipt"] if isinstance(data.get("receipt"), str) else None)
    current_verified = None
    if receipt is not None and generation and data.get("status") == "VERIFIED":
        current_verified = inspect(receipt, {"generation": generation["generation_id"]})
    inventory = data.get("inventory", evidence.get("inventory", {}))
    delta = dependency_delta(data)
    attempts = data.get("candidate_attempts", {})
    rules = {
        rule: dict(counts)
        for rule, counts in _rule_counts(attempts).items()
    }
    timing = data.get("budget", {})
    if not isinstance(timing, dict):
        timing = {}
    checkpoint_path = path.parent / "checkpoint.json"
    saved = {}
    if checkpoint_path.is_file():
        from .checkpoint import read_snapshot
        saved = read_snapshot(checkpoint_path)
    blocked_preflight = (data.get("status") == "UNSUPPORTED"
                         and data.get("phase") == "preflight"
                         and data.get("compiled") is False)
    recorded = {
        "record": str(path), "case_id": data.get("case_id") or generation.get("case_id"),
        "terminal_status": data.get("status"), "strategy": data.get("strategy"),
        "phase": data.get("phase"), "reason": data.get("reason"),
        "operational_outcome": data.get("outcome", "baseline_unavailable" if blocked_preflight else None),
        "conversion_attempted": data.get("conversion_attempted", False if blocked_preflight else None),
        "toolchain_installation": data.get("installation_sha256"),
        "toolchain_lock": data.get("toolchain_sha256"),
        "classification": data.get("classification", evidence.get("classification")),
        "verification_scope": data.get("verification_scope", evidence.get("verification_scope")),
        "published_artifact_checked": current_verified is not None,
        "generation": generation.get("generation_id"), "snapshot": data.get("snapshot"),
        "manifest_inputs": generation.get("inputs"),
        "contract": generation.get("contract_sha256"), "profile": generation.get("profile_sha256"),
        "toolchain": data.get("toolchain", generation.get("environment")),
        "transformer_commit": data.get("transformer_commit"),
        "files": data.get("project_file_count"),
        "required_declarations": inventory.get("declarations", len(evidence["required"])
                                               if "required" in evidence else None),
        "classical_dependency_delta": delta,
        "other_assumption_delta": data.get("other_assumption_delta"),
        "rewrites_reported_by_transformer": data.get("rewrite_count"),
        "rewritten_declarations": data.get("rewritten_declarations"),
        "propagated_removals": data.get("propagated_removals"),
        "candidates_by_rule": rules or None,
        "candidate_attempts_measured": timing.get("candidate_attempt_count"),
        "elapsed_seconds": timing.get("elapsed_seconds", evidence.get("elapsed_seconds")),
        "phase_seconds": timing.get("stage_seconds"),
        "peak_memory_bytes": timing.get("peak_memory_bytes"),
        "checkpoint_reuse_count": len(saved["reused_jobs"]) if saved else None,
        "invalidated_modules": data.get("module_reuse", {}).get("invalidated"),
        "remaining": saved.get("remaining"),
        "gates": data.get("gates", evidence.get("gates")),
    }
    annotation = (historical or {}).get(_sha256(path), {})
    if annotation:
        recorded["historical_evidence"] = annotation["basis"]
        for key in ("files", "rewritten_declarations", "propagated_removals",
                    "other_assumption_delta"):
            if key in annotation:
                recorded[key] = annotation[key]
    else:
        recorded["historical_evidence"] = None
    for key in ("partition", "verification_unit", "classical_delta_observed",
                "deleted_internal_declarations", "axiom_category_overlap"):
        recorded[key] = annotation.get(key)
    if recorded["partition"] is None and recorded["terminal_status"] in {
        "UNKNOWN", "UNSUPPORTED", "CANCELLED", "ERROR", "INVALID_INPUT",
    }:
        recorded["partition"] = "operational_or_unresolved"
    recorded["counts"] = {
        "rewritten": len(recorded["rewritten_declarations"])
        if recorded["rewritten_declarations"] is not None else None,
        "propagated": len(recorded["propagated_removals"])
        if recorded["propagated_removals"] is not None else None,
    }
    return recorded


def _rule_counts(attempts: object) -> dict[str, Counter]:
    counters: dict[str, Counter] = {}
    if isinstance(attempts, dict):
        for entries in attempts.values():
            for entry in entries:
                counters.setdefault(entry["candidate_id"], Counter())[entry["status"]] += 1
    return counters


def write_ledger(paths: list[Path], format: str, *,
                 facts: Path | None = None, stream=None) -> None:
    stream = stream or sys.stdout
    historical = json.loads(facts.read_text()) if facts else {}
    rows = [ledger_row(path, historical) for path in paths]
    summary = Counter((row["strategy"] or "unrecorded", row["terminal_status"]) for row in rows)
    if format == "json":
        partitions = Counter(row["partition"] or "unclassified" for row in rows)
        formal_units = {
            (row["verification_unit"], row["case_id"])
            for row in rows
            if row["terminal_status"] == "VERIFIED" and row["verification_unit"]
        }
        print(json.dumps({
            "runs": rows,
            "rates": rates(rows),
            "run_counts_by_partition": dict(partitions),
            "verified_case_counts_by_unit": dict(Counter(unit for unit, _ in formal_units)),
            "run_status_by_strategy": [
                {"strategy": strategy, "status": status, "count": count}
                for (strategy, status), count in summary.items()
            ],
        }, indent=2), file=stream)
    else:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        for row in rows:
            writer.writerow({key: json.dumps(value, sort_keys=True)
                             if isinstance(value, (dict, list)) else value
                             for key, value in row.items()})


def rates(rows: list[dict]) -> dict:
    """Keep preflight and historically unrecorded trials out of conversion rates."""
    def count(values):
        return {"verified": sum(row["terminal_status"] == "VERIFIED" for row in values),
                "denominator": len(values)}

    by_toolchain: dict[str, list[dict]] = {}
    for row in rows:
        identity = row.get("toolchain_installation") or row.get("toolchain_lock")
        if identity:
            by_toolchain.setdefault(identity, []).append(row)
    known_attempts = [row for row in rows if row.get("conversion_attempted") is True]
    return {
        "operational": count(rows),
        "attempted_conversion": count(known_attempts),
        "conversion_attempt_missing": sum(row.get("conversion_attempted") is None for row in rows),
        "by_toolchain": {
            identity: {"toolchain": group[0].get("toolchain"), "operational": count(group),
                       "attempted_conversion": count([row for row in group
                                                      if row.get("conversion_attempted") is True])}
            for identity, group in by_toolchain.items()
        },
        "by_operational_outcome": dict(Counter(
            row.get("operational_outcome") or "unrecorded" for row in rows
        )),
    }
