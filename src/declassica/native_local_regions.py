"""Provisional AST regions for a typed, structure-preserving native rewrite.

The kernel graph identifies proof dependencies; source tactic spans offer
possible replacement boundaries. Name occurrence alone never proves the
kernel occurrence corresponds to that source tactic, so these descriptors
cannot be used as accepted proof candidates.
"""
from __future__ import annotations

import hashlib
import re

from .native_dependencies import assumption_paths
from .native_reconstruction import typed_reconstruction_scopes, ReconstructionError


def plan_local_regions(source: bytes, proof_span, ast_log: str, declaration, graph: dict,
                       forbidden: set[str], *, limit: int = 16) -> dict:
    if (limit < 1 or len(forbidden) == 0 or not graph.get("budget_complete")
            or graph.get("root") != declaration.canonical
            or hashlib.sha256(source).hexdigest() != proof_span.source_sha256):
        raise ValueError("NATIVE_LOCAL_REGION_INPUT")
    try:
        typed = typed_reconstruction_scopes(declaration, graph, forbidden, scope_limit=128)
    except ReconstructionError as error:
        return {"status": "TYPED_REGION_UNAVAILABLE", "reason": str(error),
                "regions": [], "typed_complete": False}
    if not typed["complete"] or not typed["sites"]:
        return {"status": "TYPED_REGION_UNAVAILABLE", "reason": typed.get("status"),
                "regions": [], "typed_complete": False}
    first_hops = sorted({path[0][2] for path in assumption_paths(graph, forbidden)
                         if path and path[0][0] == "body_term"
                         and path[0][1] == declaration.canonical})
    events = []
    for line in ast_log.splitlines():
        parts = line.split()
        if len(parts) != 5 or parts[:2] != ["DECLASSICA_NATIVE_SPAN", "tactic"]:
            continue
        try:
            start, end = map(int, parts[3:])
        except ValueError:
            raise ValueError("NATIVE_LOCAL_REGION_AST") from None
        if proof_span.start <= start < end <= proof_span.end:
            events.append((start, end, source[start:end].decode("utf-8")))
    if len(events) != len(set((start, end) for start, end, _ in events)):
        raise ValueError("NATIVE_LOCAL_REGION_AST")
    matched = {name: [(start, end) for start, end, text in events
                      if re.search(r"\b" + re.escape(name.rsplit(".", 1)[-1]) + r"\b", text)]
               for name in first_hops}
    if not first_hops or any(not spans for spans in matched.values()):
        return {"status": "SOURCE_MAPPING_UNAVAILABLE", "reason": "implicit or absent first hop",
                "first_hops": first_hops, "matched": matched, "regions": [],
                "typed_complete": True}
    spans = sorted({span for rows in matched.values() for span in rows},
                   key=lambda pair: (pair[1] - pair[0], pair[0]))[:limit]
    return {"status": "PROVISIONAL_AST_REGIONS", "reason": "source/kernel alignment requires a typed goal probe",
            "first_hops": first_hops, "matched": matched, "typed_complete": True,
            "kernel_sites": [{"reference": site["reference"], "path": site["path"],
                              "term_role": site["term_role"]} for site in typed["sites"]],
            "regions": [{"start": start, "end": end,
                         "source_sha256": hashlib.sha256(source[start:end]).hexdigest()}
                        for start, end in spans],
            "proof_generated": False, "source_kernel_alignment_verified": False}
