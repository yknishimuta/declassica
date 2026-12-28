"""Opt-in module planning for the structure-preserving native project route.

This is a source/build planning guard. It does not certify proof dependencies;
the native readback, loaded-artifact audit, and seven gates remain mandatory.
"""
from __future__ import annotations

import hashlib
from pathlib import Path

from .b78_generation import Module, plan


def regeneration_plan(files, module_loads: dict[str, list[str]], records: dict,
                      baseline: Path) -> dict:
    """Plan the affected local modules from checked baseline build edges."""
    names = {str(item.relative_path) for item in files}
    if not names or set(module_loads) != names or len(names) != len(files):
        raise ValueError("NATIVE_STRUCTURE_MODULE_GRAPH")
    modules = []
    replaced = set()
    for item in files:
        name = str(item.relative_path)
        source = baseline / item.relative_path
        artifact = source.with_suffix(".vo")
        if not source.is_file() or not artifact.is_file() or artifact.is_symlink():
            raise ValueError("NATIVE_STRUCTURE_BASELINE_ARTIFACT")
        dependencies = module_loads[name]
        if len(dependencies) != len(set(dependencies)):
            raise ValueError("NATIVE_STRUCTURE_MODULE_GRAPH")
        # External libraries are separately checked by native artifact-origin
        # and closure audits. Only local source edges belong in this plan.
        local = tuple(dependency for dependency in dependencies if dependency in names)
        digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
        modules.append(Module(name, local, True, digest, digest))
        if any(records[declaration.id.qualified].disposition == "CONVERTED"
               for declaration in item.inventory.declarations):
            replaced.add(name)
    if not replaced:
        return {"scope": "local_source_module_plan", "provided": [], "rebuild": [],
                "reuse": sorted(names), "required": sorted(names),
                "note": "no converted declaration; target compile and audits still required"}
    result = plan(tuple(modules), roots=tuple(sorted(names)),
                  replaced=frozenset(replaced), limit=128)
    result["scope"] = "local_source_module_plan"
    return result


def require_no_affected_reuse(regeneration: dict, reused: list[str]) -> None:
    """A parent run may supply only modules outside the replacement cone."""
    if (not isinstance(regeneration, dict)
            or set(reused) - set(regeneration["required"])
            or set(reused) & (set(regeneration["provided"]) |
                              set(regeneration["rebuild"]))):
        raise ValueError("NATIVE_STRUCTURE_AFFECTED_MODULE_REUSED")
