import hashlib
from types import SimpleNamespace
from unittest.mock import patch
import unittest

from declassica.native_local_regions import plan_local_regions


class LocalRegionsTest(unittest.TestCase):
    def test_source_span_is_provisional_even_with_typed_kernel_site(self):
        source = b"Proof. exact (classic P). Qed."
        span = SimpleNamespace(start=0, end=len(source),
                               source_sha256=hashlib.sha256(source).hexdigest())
        name = "Stdlib.Logic.Classical_Prop.classic"
        graph = {"root": "A.proof", "budget_complete": True,
                 "nodes": {"A.proof": "opaque", name: "assumption"},
                 "edges": [("body_term", "A.proof", name)]}
        typed = {"complete": True, "sites": [{"reference": name,
                 "path": [0], "term_role": "proof_term"}]}
        start = source.index(b"exact")
        end = source.index(b". Qed") + 1
        ast = f"DECLASSICA_NATIVE_SPAN tactic x {start} {end}\n"
        with patch("declassica.native_local_regions.typed_reconstruction_scopes",
                   return_value=typed):
            result = plan_local_regions(source, span, ast,
                                        SimpleNamespace(canonical="A.proof"), graph, {name})
        self.assertEqual(result["status"], "PROVISIONAL_AST_REGIONS")
        self.assertEqual((result["regions"][0]["start"], result["regions"][0]["end"]),
                         (start, end))
        self.assertFalse(result["proof_generated"])
        self.assertFalse(result["source_kernel_alignment_verified"])

    def test_partial_graph_and_source_drift_fail_closed(self):
        source = b"Proof. exact I. Qed."
        span = SimpleNamespace(start=0, end=len(source),
                               source_sha256=hashlib.sha256(source).hexdigest())
        graph = {"root": "A.proof", "budget_complete": False, "nodes": {}, "edges": []}
        with self.assertRaisesRegex(ValueError, "NATIVE_LOCAL_REGION_INPUT"):
            plan_local_regions(source, span, "", SimpleNamespace(canonical="A.proof"),
                               graph, {"A.classic"})
        graph["budget_complete"] = True
        span.source_sha256 = "0" * 64
        with self.assertRaisesRegex(ValueError, "NATIVE_LOCAL_REGION_INPUT"):
            plan_local_regions(source, span, "", SimpleNamespace(canonical="A.proof"),
                               graph, {"A.classic"})


if __name__ == "__main__":
    unittest.main()
