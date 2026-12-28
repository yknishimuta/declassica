"""Bounded, target-generation proof application for an indexed native lemma.

This is an auxiliary research check. It does not replace the accepted target
body or make a type-shape match into proof evidence.
"""

from __future__ import annotations

import re
from pathlib import Path

from .native_dependencies import read_dependency_graph
from .native_materialize import read_declaration
from .native_protocol import canonical, digest
from .package_probe import checked_origins


_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)+")


def application_source(goal: str, candidate: str) -> str:
    if not _NAME.fullmatch(goal) or not _NAME.fullmatch(candidate) or goal == candidate:
        raise ValueError("NATIVE_INDEX_APPLICATION_NAME")
    modules = sorted({goal.rsplit(".", 1)[0], candidate.rsplit(".", 1)[0]})
    from .native_plan import _INSPECTION, _DEPENDENCY_INSPECTION
    return (f"{_INSPECTION}{_DEPENDENCY_INSPECTION}\n"
            f"From Ltac2 Require Import Message.\nRequire {' '.join(modules)}.\n"
            f"Definition indexed : ltac:(let T := type of {goal} in exact T).\n"
            f"Proof. eauto 8 using {candidate}. Qed.\n"
            "Goal True.\n"
            "  let rows := assumptions constr:(indexed) in\n"
            "  if List.is_empty rows then Message.print (Message.of_string \"NATIVE_INDEX_AXIOMS_EMPTY\")\n"
            "  else Message.print (Message.of_string \"NATIVE_INDEX_AXIOMS_PRESENT\");\n"
            "  emit \"indexed\" constr:(indexed) constr:(indexed) false;\n"
            "  dependency_graph constr:(indexed); exact I. Qed.\n")


def verify_application(log: str, goal, candidate: str) -> dict:
    actual = read_declaration(log, "indexed")
    graph = read_dependency_graph(log)
    if ("NATIVE_INDEX_AXIOMS_EMPTY" not in log.splitlines()
            or actual.public_type.tree != goal.public_type.tree
            or actual.constraints != goal.constraints
            or not graph["budget_complete"]
            or graph["root"] != actual.canonical
            or graph["classical_paths"] or graph["other_assumption_paths"]
            or any(status in {"assumption", "unavailable", "primitive", "section_variable"}
                   for status in graph["nodes"].values())
            or any(dst not in graph["nodes"] for _, _, dst in graph["edges"])
            or not any(kind == "body_term" and src == actual.canonical and dst == candidate
                       for kind, src, dst in graph["edges"])):
        raise ValueError("NATIVE_INDEX_APPLICATION_UNVERIFIED")
    return {"actual_body_sha256": actual.body.sha256,
            "actual_type_sha256": actual.public_type.sha256,
            "universe_sha256": digest(canonical(actual.constraints)),
            "dependency_graph_sha256": digest(canonical(graph)),
            "direct_dependency": candidate,
            "axioms_empty": True, "typed_application": True}
