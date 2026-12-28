import json
import unittest

from declassica.native_lemma_index import build_index, find
from declassica.native_materialize import NativeDeclaration, NativeTerm


def declaration(name="A.lemma", constraints=()):
    typ = NativeTerm(("prop",), frozenset(), "Prop", "native-term-v2")
    body = NativeTerm(("ctor", "I", "I", 0, 1, ((), (), "")),
                      frozenset(), "I", "native-term-v2")
    return NativeDeclaration(name, name, typ, typ, body, constraints)


class NativeLemmaIndexTest(unittest.TestCase):
    def setUp(self):
        self.actual = declaration()
        self.key = "target/theories/Lemma.vo"
        self.sha = "a" * 64
        self.ledger = {self.actual.canonical: {
            "target_artifact_key": self.key, "target_vo_sha256": self.sha,
            "actual": {"public_type_sha256": self.actual.public_type.sha256,
                       "body_sha256": self.actual.body.sha256}}}
        self.graph = {"root": self.actual.canonical, "budget_complete": True,
                      "nodes": {self.actual.canonical: "opaque"}, "edges": []}

    def test_checked_index_search_and_saved_json(self):
        index = build_index({self.actual.canonical: self.actual},
                            {self.actual.canonical: self.graph}, self.ledger,
                            {self.key: self.sha})
        saved = json.loads(json.dumps(index))
        goal = declaration("A.goal")
        self.assertEqual(find(saved, goal, loaded_origins={self.key: self.sha},
                              generation_content_sha256=saved["generation_content_sha256"]),
                         [self.actual.canonical])
        self.assertEqual(find(saved, self.actual, loaded_origins={self.key: self.sha},
                              generation_content_sha256=saved["generation_content_sha256"]), [])
        with self.assertRaisesRegex(ValueError, "GENERATION"):
            find(saved, self.actual, loaded_origins={self.key: self.sha},
                 generation_content_sha256="b" * 64)
        with self.assertRaisesRegex(ValueError, "GENERATION"):
            find(saved, goal, loaded_origins={self.key: "b" * 64},
                 generation_content_sha256=saved["generation_content_sha256"])
        different_universe = declaration("A.goal", constraints=(("u", "v"),))
        self.assertEqual(find(saved, different_universe, loaded_origins={self.key: self.sha},
                              generation_content_sha256=saved["generation_content_sha256"]), [])

    def test_unverified_dependency_is_not_indexed(self):
        graph = dict(self.graph)
        graph["nodes"] = {**graph["nodes"], "A.unsafe": "assumption"}
        index = build_index({self.actual.canonical: self.actual},
                            {self.actual.canonical: graph}, self.ledger,
                            {self.key: self.sha})
        self.assertEqual(index["entries"], [])
        self.assertEqual(index["skipped"][self.actual.canonical],
                         "ASSUMPTION_OR_UNKNOWN_DEPENDENCY")
        graph["budget_complete"] = False
        index = build_index({self.actual.canonical: self.actual},
                            {self.actual.canonical: graph}, self.ledger,
                            {self.key: self.sha})
        self.assertEqual(index["entries"], [])
        with self.assertRaisesRegex(ValueError, "ORIGIN"):
            build_index({self.actual.canonical: self.actual},
                        {self.actual.canonical: self.graph}, self.ledger,
                        {self.key: "b" * 64})


if __name__ == "__main__":
    unittest.main()
