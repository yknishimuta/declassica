import json
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from declassica.native_dependencies import (CLASSIC, assumption_paths,
                                            bind_declaration_evidence,
                                            dependency_graph_diagnostics,
                                            read_dependency_graph,
                                            reconstruction_frontier)
from declassica.native_materialize import (NativeDeclaration, NativeTerm, Reference)


class DependenciesTest(unittest.TestCase):
    def test_partial_graph_diagnostics_never_certify_absence(self):
        graph = {"budget_complete": False, "nodes": {"A.root": "opaque",
                 "A.classic": "assumption"},
                 "edges": [("body_term", "A.root", "A.missing")]}
        result = dependency_graph_diagnostics(graph)
        self.assertFalse(result["complete"])
        self.assertEqual(result["pending_sample"], ["A.missing"])
        self.assertEqual(result["observed_assumptions"], ["A.classic"])

    def test_bound_declaration_separates_direct_inherited_and_basis_paths(self):
        def term(*references):
            return NativeTerm(("prop",), frozenset(references), "Prop", "native-term-v2")
        decl = NativeDeclaration("A.root", "A.root", term(), term(), term())
        graph = {"root": "A.root", "budget_complete": True,
                 "nodes": {"A.root": "opaque", "A.helper": "opaque", CLASSIC: "assumption",
                           "Corelib.Init.Logic.unsafe": "assumption"},
                 "edges": [["body_term", "A.root", "A.helper"],
                           ["body_term", "A.helper", CLASSIC],
                           ["public_type", "A.root", "Corelib.Init.Logic.unsafe"]]}
        with TemporaryDirectory() as tmp:
            artifact = Path(tmp) / "A.vo"
            artifact.write_bytes(b"checked kernel object")
            sha = hashlib.sha256(artifact.read_bytes()).hexdigest()
            bound = bind_declaration_evidence(
                decl, graph, artifact=artifact, artifact_key="source/A.vo",
                checked_origins={"source/A.vo": sha}, generation="g1",
                module_loads=["A.Predecessor"], basis_axioms={"Corelib.Init.Logic.unsafe"})
            self.assertEqual(bound["classical_dependency"], "INHERITED_CLASSICAL")
            self.assertEqual(bound["other_assumptions"], [])
            self.assertEqual(bound["basis_assumptions"], ["Corelib.Init.Logic.unsafe"])
            self.assertEqual(bound["module_loads"], ["A.Predecessor"])
            self.assertEqual(bound["artifact_sha256"], sha)
            self.assertNotIn("artifact", bound)
            self.assertEqual(bound["generation"], "g1")
            graph["nodes"]["A.root"] = "transparent"
            with self.assertRaisesRegex(ValueError, "INCOMPLETE_DEPENDENCY_GRAPH"):
                bind_declaration_evidence(
                    decl, graph, artifact=artifact, artifact_key="source/A.vo",
                    checked_origins={"source/A.vo": sha}, generation="g1",
                    module_loads=[], basis_axioms=set())
            preserved = bind_declaration_evidence(
                decl, graph, artifact=artifact, artifact_key="source/A.vo",
                checked_origins={"source/A.vo": sha}, generation="g1",
                module_loads=[], basis_axioms=set(), expected_root_status="transparent")
            self.assertEqual(preserved["classical_dependency"], "INHERITED_CLASSICAL")
            graph["nodes"]["A.root"] = "opaque"
            graph["edges"].append(["body_term", "A.root", CLASSIC])
            bound = bind_declaration_evidence(
                decl, graph, artifact=artifact, artifact_key="source/A.vo",
                checked_origins={"source/A.vo": sha}, generation="g1",
                module_loads=[], basis_axioms=set())
            self.assertEqual(bound["classical_dependency"], "DIRECT_CLASSICAL")
            self.assertEqual(bound["other_assumptions"], ["Corelib.Init.Logic.unsafe"])
            with self.assertRaisesRegex(ValueError, "DEPENDENCY_ARTIFACT_ORIGIN"):
                bind_declaration_evidence(
                    decl, graph, artifact=artifact, artifact_key="source/A.vo",
                    checked_origins={"source/A.vo": "0" * 64}, generation="g1",
                    module_loads=[], basis_axioms=set())
            graph["budget_complete"] = False
            with self.assertRaisesRegex(ValueError, "INCOMPLETE_DEPENDENCY_GRAPH"):
                bind_declaration_evidence(
                    decl, graph, artifact=artifact, artifact_key="source/A.vo",
                    checked_origins={"source/A.vo": sha}, generation="g1",
                    module_loads=[], basis_axioms=set())

    def test_native_graph_rejects_duplicate_and_unavailable_vertices(self):
        hx = lambda value: value.encode().hex()
        payload = ["native-dependencies-v1", hx("A.root"), True,
                   [["opaque", hx("A.root")], ["opaque", hx("A.root")]], []]
        with self.assertRaisesRegex(ValueError, "NATIVE_DEPENDENCY_GRAPH_DUPLICATE"):
            read_dependency_graph("DECLASSICA_NATIVE_DEPENDENCIES " + json.dumps(payload))
        payload[3] = [["unavailable", hx("A.root")]]
        with self.assertRaisesRegex(ValueError, "NATIVE_DEPENDENCY_GRAPH_INCOMPLETE"):
            read_dependency_graph("DECLASSICA_NATIVE_DEPENDENCIES " + json.dumps(payload))
        payload[3] = [["opaque", hx("A.root")], ["primitive", hx("A.kernel")]]
        with self.assertRaisesRegex(ValueError, "NATIVE_DEPENDENCY_GRAPH_INCOMPLETE"):
            read_dependency_graph("DECLASSICA_NATIVE_DEPENDENCIES " + json.dumps(payload))

    def test_reconstruction_frontier_separates_local_and_inherited_classical_use(self):
        def term(*references):
            return NativeTerm(("prop",), frozenset(references), "Prop", "native-term-v2")

        helper = Reference("const", "A.helper", "A.helper")
        classical = Reference("const", CLASSIC, CLASSIC)
        root = NativeDeclaration("A.root", "A.root", term(), term(), term(helper))
        graph = {"root": "A.root", "budget_complete": False,
                 "nodes": {"A.root": "opaque", "A.helper": "opaque"},
                 "edges": [["body_term", "A.root", "A.helper"]],
                 "classical_paths": []}
        plan = reconstruction_frontier(root, graph, [["A.helper", "axiom", CLASSIC]])
        self.assertFalse(plan["graph_complete"])
        self.assertEqual(plan["obligations"][0]["kind"], "OPAQUE_DEPENDENCY")
        self.assertEqual(plan["obligations"][0]["declaration"], "A.helper")
        self.assertFalse(plan["frontier_sources_verified"])

        direct = NativeDeclaration("A.local", "A.local", term(), term(), term(classical))
        graph = {"root": "A.local", "budget_complete": True,
                 "nodes": {"A.local": "opaque", CLASSIC: "assumption"},
                 "edges": [["body_term", "A.local", CLASSIC]],
                 "classical_paths": [[["body_term", "A.local", CLASSIC]]]}
        plan = reconstruction_frontier(direct, graph, [])
        self.assertEqual(plan["obligations"][0]["kind"], "LOCAL_CONSTRUCTIVE_PROOF")
        self.assertEqual(plan["obligations"][0]["declaration"], "A.local")
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "Local.v"
            source.write_text("Theorem local : True. Proof. exact I. Qed.\n")
            origin = {"A.local": {"path": str(source),
                                  "sha256": hashlib.sha256(source.read_bytes()).hexdigest()}}
            self.assertTrue(reconstruction_frontier(direct, graph, [], origin)
                            ["frontier_sources_verified"])
            source.write_text("changed\n")
            self.assertFalse(reconstruction_frontier(direct, graph, [], origin)
                             ["frontier_sources_verified"])

    def test_paths_separate_type_and_body_and_respect_converted_frontier(self):
        def hx(value):
            return value.encode().hex()

        payload = [
            "native-dependencies-v1", hx("A.root"), True,
            [["opaque", hx(name)] for name in ("A.root", "A.helper", "A.public")]
            + [["assumption", hx(CLASSIC)]],
            [[kind, hx(src), hx(dst)] for kind, src, dst in (
                ("body_term", "A.root", "A.helper"),
                ("public_type", "A.root", "A.public"),
                ("body_term", "A.helper", CLASSIC),
                ("public_type", "A.public", CLASSIC),
                ("body_term", "A.helper", "A.public"),
                ("body_term", "A.public", "A.helper"),
            )],
        ]
        graph = read_dependency_graph("DECLASSICA_NATIVE_DEPENDENCIES " + json.dumps(payload))
        paths = graph["classical_paths"]
        self.assertEqual([path[0][0] for path in paths], ["body_term", "public_type"])
        self.assertEqual(assumption_paths(graph, {CLASSIC}, stop={"A.helper"}), [paths[1]])
