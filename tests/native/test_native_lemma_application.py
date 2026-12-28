import unittest
from unittest.mock import patch

from declassica.native_lemma_application import application_source, verify_application
from declassica.native_materialize import NativeDeclaration, NativeTerm


def declaration(name):
    typ = NativeTerm(("prop",), frozenset(), "Prop", "native-term-v2")
    body = NativeTerm(("ctor", "I", "I", 0, 1, ((), (), "")),
                      frozenset(), "I", "native-term-v2")
    return NativeDeclaration(name, name, typ, typ, body, ())


class LemmaApplicationTest(unittest.TestCase):
    def test_source_uses_indexed_identity_without_target_specific_script(self):
        source = application_source("A.Downstream.goal", "A.Upstream.lemma")
        self.assertIn("eauto 8 using A.Upstream.lemma", source)
        self.assertIn("type of A.Downstream.goal", source)
        with self.assertRaisesRegex(ValueError, "NAME"):
            application_source("A.Downstream.goal", "A.Upstream.lemma; Admitted")

    def test_actual_body_must_use_selected_lemma_and_match_goal(self):
        goal = declaration("A.Downstream.goal")
        actual = declaration("B81IndexTrial.IndexedApplication.indexed")
        graph = {"root": actual.canonical, "budget_complete": True,
                 "classical_paths": [], "other_assumption_paths": [],
                 "edges": [("body_term", actual.canonical, "A.Upstream.lemma")],
                 "nodes": {actual.canonical: "opaque", "A.Upstream.lemma": "opaque"}}
        with patch("declassica.native_lemma_application.read_declaration", return_value=actual), \
                patch("declassica.native_lemma_application.read_dependency_graph", return_value=graph):
            result = verify_application("NATIVE_INDEX_AXIOMS_EMPTY\n", goal,
                                        "A.Upstream.lemma")
            self.assertTrue(result["typed_application"])
            with self.assertRaisesRegex(ValueError, "UNVERIFIED"):
                verify_application("NATIVE_INDEX_AXIOMS_EMPTY\n", goal, "A.Other.lemma")
            graph["budget_complete"] = False
            with self.assertRaisesRegex(ValueError, "UNVERIFIED"):
                verify_application("NATIVE_INDEX_AXIOMS_EMPTY\n", goal,
                                   "A.Upstream.lemma")


if __name__ == "__main__":
    unittest.main()
