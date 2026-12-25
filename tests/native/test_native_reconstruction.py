import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from declassica.native_materialize import NativeDeclaration, NativeTerm, ProofSpan, Reference
from declassica.native_reconstruction import (
    classical_uses, classical_dependency_sites, classify_attempt, dependency_order, prepare_generated_copy,
    typed_reconstruction_scopes,
    reconstruction_routes, verify_actual_declaration,
    verify_target_dependency_origins,
    ReconstructionError,
)
from declassica.native_plan import NativePlan, NativePlanError, _discovery_blocks


def term(tree):
    return NativeTerm(tree, frozenset(), "I", "native-term-v2")


def declaration(name, body, public=("prop",)):
    return NativeDeclaration(name, name, term(public), term(public), term(body))


class ReconstructionTest(unittest.TestCase):
    def test_driver_guidance_requires_complete_quoted_body_first_hop(self):
        bad = "Stdlib.Logic.Classical_Prop.classic"
        helper = "A.helper"
        body = ("lambda", 1, ("prop",),
                ("app", ("const", "helper", helper, ((), (), "")), (("rel", 1),)))
        source = declaration("A.root", body)
        quoted = NativeTerm(body, frozenset({Reference("const", helper, helper)}),
                            "I", "native-term-v2")
        source = NativeDeclaration(source.user, source.canonical, source.public_type,
                                   source.body_type, quoted)
        graph = {"root": source.canonical, "budget_complete": True,
                 "nodes": {"A.root": "opaque", helper: "opaque", bad: "assumption"},
                 "edges": [("body_term", "A.root", helper),
                           ("body_term", helper, bad)]}
        self.assertEqual(NativePlan._guided_references(None, source, graph), (helper,))
        graph["budget_complete"] = False
        self.assertEqual(NativePlan._guided_references(None, source, graph), ())
        graph["budget_complete"] = True
        missing = NativeDeclaration(source.user, source.canonical, source.public_type,
                                    source.body_type, term(body))
        with self.assertRaisesRegex(NativePlanError, "NATIVE_GUIDED_FIRST_HOP_MISMATCH"):
            NativePlan._guided_references(None, missing, graph)

    def test_source_guided_scopes_keep_opaque_origin_and_bound_expansion(self):
        bad = "Stdlib.Logic.Classical_Prop.classic"
        helper = "A.helper"
        body = ("lambda", 1, ("prop",),
                ("app", ("const", "helper", helper, ((), (), "")), (("rel", 1),)))
        original = declaration("A.root", body)
        graph = {"root": original.canonical, "budget_complete": True,
                 "nodes": {"A.root": "opaque", helper: "opaque", bad: "assumption"},
                 "edges": [("body_term", "A.root", helper),
                           ("body_term", helper, bad)]}
        plan = typed_reconstruction_scopes(original, graph, {bad})
        self.assertEqual(plan["sites"][0]["reference"], helper)
        self.assertEqual(plan["regions"][0]["path"], [3])
        self.assertEqual(plan["regions"][0]["site_indexes"], [0])
        self.assertEqual(plan["regions"][0]["type_status"], "KERNEL_PROBE_REQUIRED")
        self.assertTrue(plan["complete"])
        self.assertEqual(plan["regions"][-1]["reconstruction_tier"], "GOAL_DIRECTED")
        limited = typed_reconstruction_scopes(original, graph, {bad}, scope_limit=1)
        self.assertFalse(limited["complete"])
        self.assertEqual(limited["status"], "SCOPE_BUDGET_EXHAUSTED")
        graph["budget_complete"] = False
        with self.assertRaisesRegex(ReconstructionError, "INCOMPLETE_DEPENDENCY_GRAPH"):
            typed_reconstruction_scopes(original, graph, {bad})

    def test_kernel_type_report_keeps_multiline_goal(self):
        rows = _discovery_blocks("NATIVE_DISCOVERY_SITE root/1\n"
            "NATIVE_DISCOVERY_REFERENCE_TYPE (forall P : Prop,\n"
            "                                   P \\/ ~ P)\n"
            "NATIVE_DISCOVERY_COUNT 1\n")
        self.assertEqual(rows["NATIVE_DISCOVERY_REFERENCE_TYPE"],
                         ["(forall P : Prop,\n                                   P \\/ ~ P)"])

    def test_target_edges_require_loaded_same_generation_artifacts(self):
        ledger = {
            "A.base": {"target_artifact_key": "target/theories/Base.vo",
                       "target_vo_sha256": "a" * 64,
                       "target_dependency_vo_sha256": {}},
            "A.next": {"target_artifact_key": "target/theories/Next.vo",
                       "target_vo_sha256": "b" * 64,
                       "target_dependency_vo_sha256": {"A.base": "a" * 64}},
        }
        edges = [{"source": "A.next", "target": "A.base", "kind": "body_term"}]
        origins = {"target/theories/Base.vo": "a" * 64,
                   "target/theories/Next.vo": "b" * 64}
        verify_target_dependency_origins(ledger, edges, origins)
        with self.assertRaisesRegex(ReconstructionError, "TARGET_DEPENDENCY_ORIGIN"):
            verify_target_dependency_origins(ledger, edges,
                {**origins, "target/theories/Base.vo": "c" * 64})
        with self.assertRaisesRegex(ReconstructionError, "TARGET_DEPENDENCY_ORIGIN"):
            verify_target_dependency_origins(ledger, edges,
                {"source/theories/Base.vo": "a" * 64,
                 "target/theories/Next.vo": "b" * 64})
        with self.assertRaisesRegex(ReconstructionError, "TARGET_DEPENDENCY_EDGE"):
            verify_target_dependency_origins(ledger, edges, origins,
                expected_edges=[])
        with self.assertRaisesRegex(ReconstructionError, "TARGET_DEPENDENCY_EDGE"):
            verify_target_dependency_origins(ledger, [], origins)

    def test_actual_declaration_requires_full_v2_identity(self):
        original = declaration("A.base", ("prop",))
        verify_actual_declaration(original, original)
        altered = NativeDeclaration(original.user, original.canonical, original.public_type,
                                    term(("set",)), original.body, original.constraints)
        with self.assertRaises(ReconstructionError):
            verify_actual_declaration(altered, original)
        altered = NativeDeclaration(original.user, original.canonical, original.public_type,
                                    original.body_type, original.body, (("u", "v"),))
        with self.assertRaises(ReconstructionError):
            verify_actual_declaration(altered, original)
        legacy_body = NativeTerm(original.body.tree, frozenset(), "I", "native-term-v1")
        altered = NativeDeclaration(original.user, original.canonical, original.public_type,
                                    original.body_type, legacy_body, original.constraints)
        with self.assertRaises(ReconstructionError):
            verify_actual_declaration(altered, original)

    def test_classical_argument_keeps_helper_role_context_and_motive(self):
        classic = ("app", ("const", "classic", "Stdlib.Logic.Classical_Prop.classic", ((), (), "")),
                   (("app", ("const", "eq", "eq", ((), (), "")), (("rel", 1), ("rel", 1))),))
        body = ("lambda", 1, ("type", ((('set',), 0),), "Type@{Set}"),
                ("case", "or", "or", 0, 0, (), (1,), 1, ("prop",),
                 ("app", ("const", "helper", "A.helper", ((), (), "")),
                  (("lambda", 1, ("prop",), classic),)), (), (), ((), (), "")))
        uses = classical_uses(declaration("A.root", body))
        self.assertEqual(len(uses), 1)
        self.assertEqual(uses[0]["helper"], "A.helper")
        self.assertEqual(uses[0]["argument_index"], 0)
        self.assertEqual(len(uses[0]["binder_context"]), 2)
        self.assertIsNotNone(uses[0]["case_motive_sha256"])
        self.assertEqual(uses[0]["position"], "case_scrutinee")
        self.assertEqual(uses[0]["traversal_barriers"], [])
        cast_uses = classical_uses(declaration("A.cast", ("cast", "vm", body, ("prop",))))
        self.assertIn("cast", cast_uses[0]["traversal_barriers"])

    def test_attempt_refusal_is_unknown_and_uses_current_tree(self):
        body = ("app", ("const", "classic", "Stdlib.Logic.Classical_Prop.classic", ((), (), "")),
                (("prop",),))
        row = {"version": "9.2.0", "declaration": "A.root", "readback": True,
               "candidate": False,
               "candidate_reason": 'File "/private/tmp/probe.v": Error REGISTERED_NO_SOURCE_SITE'}
        result = classify_attempt(row, declaration("A.root", body),
                                  {"graph_complete": False, "obligations": []},
                                  {"typed_search_nodes": 18000})
        self.assertEqual(result["derivability"], "UNKNOWN")
        self.assertEqual(result["structure"], "DIRECT_CLASSICAL_USE")
        self.assertEqual(result["raw_reason"], "REGISTERED_NO_SOURCE_SITE")
        self.assertFalse(result["dependency_graph_complete"])
        self.assertEqual(result["search_budget"]["typed_search_nodes"], 18000)

    def test_classical_let_value_flows_to_case_scrutinee(self):
        classic = ("app", ("const", "classic", "Stdlib.Logic.Classical_Prop.classic", ((), (), "")),
                   (("prop",),))
        body = ("let", 1, classic, ("prop",),
                ("case", "or", "or", 0, 0, (), (1,), 1, ("prop",),
                 ("rel", 1), (), (), ((), (), "")))
        uses = classical_uses(declaration("A.root", body))
        self.assertEqual(uses[0]["position"], "let_case_scrutinee")
        self.assertIsNotNone(uses[0]["case_motive_sha256"])

    def test_unapplied_classic_passed_to_helper_is_recorded(self):
        body = ("app", ("const", "helper", "A.helper", ((), (), "")),
                (("const", "classic", "Stdlib.Logic.Classical_Prop.classic", ((), (), "")),))
        uses = classical_uses(declaration("A.root", body))
        self.assertEqual(len(uses), 1)
        self.assertEqual(uses[0]["helper"], "A.helper")
        self.assertIsNone(uses[0]["proposition_sha256"])

    def test_classical_dependency_site_joins_opaque_path_and_local_context(self):
        helper = ("const", "helper", "A.helper", ((), (), ""))
        body = ("lambda", 1, ("prop",),
                ("app", helper, (("rel", 1),)))
        d = declaration("A.root", body)
        graph = {"root": "A.root", "budget_complete": True,
                 "nodes": {"A.root": "opaque", "A.helper": "opaque",
                           "Stdlib.Logic.Classical_Prop.classic": "assumption"},
                 "edges": [("body_term", "A.root", "A.helper"),
                           ("body_term", "A.helper", "Stdlib.Logic.Classical_Prop.classic")],
                 "classical_paths": [[("body_term", "A.root", "A.helper"),
                                      ("body_term", "A.helper", "Stdlib.Logic.Classical_Prop.classic")]]}
        result = classical_dependency_sites(d, graph)
        self.assertEqual(len(result["sites"]), 1)
        site = result["sites"][0]
        self.assertEqual(site["reference"], "A.helper")
        self.assertEqual(site["route"], "DEPENDENCY_RECONSTRUCTION")
        self.assertEqual(len(site["binder_context"]), 1)
        self.assertEqual(site["argument_index"], None)
        self.assertFalse(result["unmatched_body_paths"])
        graph["budget_complete"] = False
        with self.assertRaisesRegex(ReconstructionError, "INCOMPLETE_DEPENDENCY_GRAPH"):
            classical_dependency_sites(d, graph)

    def test_classical_dependency_site_rejects_forged_and_ambiguous_names(self):
        name = "A.Module.helper"
        d = declaration("A.root", ("app", ("const", "helper", name, ((), (), "")),
                                   (("prop",),)))
        classic = "Stdlib.Logic.Classical_Prop.classic"
        graph = {"root": "A.root", "budget_complete": True,
                 "nodes": {"A.root": "opaque", name: "opaque", classic: "assumption"},
                 "edges": [("body_term", "A.root", name),
                           ("body_term", name, classic)]}
        graph["classical_paths"] = [[("body_term", "A.root", name),
                                     ("body_term", name, classic)]]
        self.assertEqual(classical_dependency_sites(d, graph)["sites"][0]["reference"], name)
        graph["classical_paths"] = []
        with self.assertRaisesRegex(ReconstructionError, "NATIVE_CLASSICAL_PATH_MISMATCH"):
            classical_dependency_sites(d, graph)
        graph["classical_paths"] = [[("body_term", "A.root", name),
                                     ("body_term", name, classic)]]
        graph["nodes"][name] = "unavailable"
        with self.assertRaisesRegex(ReconstructionError, "INCOMPLETE_DEPENDENCY_GRAPH"):
            classical_dependency_sites(d, graph)

    def test_reference_in_binder_annotation_is_not_a_proof_use(self):
        classic = "Stdlib.Logic.Classical_Prop.classic"
        annotation = ("app", ("const", "classic", classic, ((), (), "")),
                      (("prop",),))
        d = declaration("A.root", ("lambda", 1, annotation, ("rel", 1)))
        graph = {"root": "A.root", "budget_complete": True,
                 "nodes": {"A.root": "opaque", classic: "assumption"},
                 "edges": [("body_term", "A.root", classic),
                           ("public_type", "A.root", classic)]}
        graph["classical_paths"] = [[("body_term", "A.root", classic)],
                                     [("public_type", "A.root", classic)]]
        site = classical_dependency_sites(d, graph)["sites"][0]
        self.assertEqual(site["term_role"], "type_annotation")
        self.assertEqual(site["route"], "PUBLIC_TYPE_DEPENDENCY")

    def test_dependency_order_requires_complete_acyclic_body_graph(self):
        graph = {"root": "A.root", "budget_complete": True,
                 "nodes": {"A.root": "opaque", "A.helper": "opaque"},
                 "edges": [("body_term", "A.root", "A.helper")]}
        self.assertEqual(dependency_order(graph, {"A.root", "A.helper"}),
                         ("A.helper", "A.root"))
        graph["budget_complete"] = False
        with self.assertRaisesRegex(ReconstructionError, "INCOMPLETE_DEPENDENCY_GRAPH"):
            dependency_order(graph, {"A.root", "A.helper"})
        graph["budget_complete"] = True
        graph["edges"].append(("body_term", "A.helper", "A.root"))
        with self.assertRaisesRegex(ReconstructionError, "CYCLIC_DEPENDENCY"):
            dependency_order(graph, {"A.root", "A.helper"})

    def test_routes_distinguish_rebuild_and_constructive_helper_without_accepting(self):
        frontier = {"root": "A.root", "graph_complete": False,
                    "obligations": [{"declaration": "A.helper", "kind": "OPAQUE_DEPENDENCY",
                                     "verified_source": None}]}
        frontier["typed_sites"] = [{"reference": "A.helper",
                                    "typed_obligation_status": "KERNEL_CHECKED_DISCOVERY",
                                    "kernel_reference_type": "forall P, P"}]
        plan = reconstruction_routes(frontier, {})
        self.assertEqual(plan["status"], "INCOMPLETE_DEPENDENCY_GRAPH")
        self.assertEqual(plan["obligations"][0]["routes"],
                         ["SAME_STATEMENT_DEPENDENCY", "CONSTRUCTIVE_HELPER_CALLER"])
        self.assertEqual(plan["obligations"][0]["status"], "SOURCE_NOT_VERIFIED")
        self.assertEqual(plan["obligations"][0]["typed_site_status"],
                         "KERNEL_CHECKED_DISCOVERY")
        frontier["graph_complete"] = True
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "helper.v"
            source.write_text("Lemma helper : True. Proof. exact I. Qed.\n")
            frontier["obligations"][0]["verified_source"] = {
                "path": str(source), "sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
            plan = reconstruction_routes(frontier, {})
            self.assertEqual(plan["status"], "CANDIDATE_SEARCH_OPEN")
            self.assertEqual(plan["obligations"][0]["status"], "NO_CANDIDATE")
            offered = reconstruction_routes(frontier, {"A.helper": object()})
            self.assertEqual(offered["status"], "KERNEL_CERTIFICATION_REQUIRED")
            self.assertEqual(offered["derivability"], "UNKNOWN")
        clear = reconstruction_routes({"root": "A.root", "graph_complete": True,
                                       "obligations": []}, {})
        self.assertEqual(clear["status"], "NO_CLASSICAL_OBLIGATION")
        inconsistent = reconstruction_routes({"root": "A.root", "graph_complete": True,
                                              "obligations": [],
                                              "observed_classical_paths": [["body_term", "A.root", "classic"]]}, {})
        self.assertEqual(inconsistent["status"], "FRONTIER_INCOMPLETE")

    def test_generated_copy_checks_all_sources_before_writing(self):
        source = b"Lemma a : True. Proof. exact I. Qed.\n"
        proof = b"exact I. "
        start = source.index(proof)
        span = ProofSpan("a", hashlib.sha256(source).hexdigest(),
                         hashlib.sha256(source[:start]).hexdigest(),
                         hashlib.sha256(proof).hexdigest(), 0, start, start, start + len(proof))
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            origin = root / "origin.v"
            origin.write_bytes(source)
            output = root / "overlay"
            original = declaration("A.a", ("const", "old", "A.old", ((), (), "")))
            candidate = declaration("A.a", ("ctor", "I", "I", 0, 0, ((), (), "")))
            graph = {"root": "A.a", "budget_complete": True,
                     "nodes": {"A.a": "opaque"}, "edges": []}
            records = {"A.a": {"source": origin, "relative": Path("A/Origin.v"),
                               "sha256": hashlib.sha256(source).hexdigest(),
                               "span": span, "original": original,
                               "candidate": candidate}}
            prepare_generated_copy(records, output, graph)
            self.assertEqual(origin.read_bytes(), source)
            self.assertIn(b"exact (I).", (output / "A/Origin.v").read_bytes())
            records["A.a"]["sha256"] = "0" * 64
            with self.assertRaisesRegex(ReconstructionError, "SOURCE_HASH_DRIFT"):
                prepare_generated_copy(records, root / "bad", graph)
            self.assertFalse((root / "bad").exists())
            records["A.a"]["sha256"] = hashlib.sha256(source).hexdigest()
            records["A.a"]["candidate"] = declaration("A.a", candidate.body.tree, ("set",))
            with self.assertRaisesRegex(ReconstructionError, "PUBLIC_TYPE_DRIFT"):
                prepare_generated_copy(records, root / "bad", graph)
            records["A.a"]["candidate"] = NativeDeclaration(
                candidate.user, candidate.canonical, candidate.public_type,
                candidate.body_type, candidate.body, ((('set',), 'lt', ('set',)),))
            with self.assertRaisesRegex(ReconstructionError, "PUBLIC_TYPE_DRIFT"):
                prepare_generated_copy(records, root / "bad", graph)
            records["A.a"]["candidate"] = candidate
            records["A.a"]["span"] = ProofSpan(
                "b", span.source_sha256, span.header_sha256, span.proof_sha256,
                span.header_start, span.header_end, span.start, span.end)
            with self.assertRaisesRegex(ReconstructionError, "GENERATED_COPY_SPAN_IDENTITY"):
                prepare_generated_copy(records, root / "bad", graph)

    def test_generated_copy_replaces_two_dependent_proofs_in_one_file(self):
        source = b"Lemma a : True. Proof. exact I. Qed.\nLemma b : True. Proof. exact a. Qed.\n"
        def span(name, proof):
            start = source.index(proof)
            header_start = 0 if name == "a" else source.index(b"Lemma b")
            return ProofSpan(name, hashlib.sha256(source).hexdigest(),
                             hashlib.sha256(source[header_start:start]).hexdigest(),
                             hashlib.sha256(proof).hexdigest(), header_start, start,
                             start, start + len(proof))
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            origin = root / "origin.v"
            origin.write_bytes(source)
            records = {}
            for name, proof in (("a", b"exact I. "), ("b", b"exact a. ")):
                records[f"A.{name}"] = {
                    "source": origin, "relative": "A/Origin.v",
                    "sha256": hashlib.sha256(source).hexdigest(),
                    "span": span(name, proof),
                    "original": declaration(f"A.{name}", ("const", "old", "A.old", ((), (), ""))),
                    "candidate": declaration(f"A.{name}", ("ctor", "I", "I", 0, 0, ((), (), "")))}
            graph = {"root": "A.b", "budget_complete": True,
                     "nodes": {"A.a": "opaque", "A.b": "opaque"},
                     "edges": [("body_term", "A.b", "A.a")]}
            files = prepare_generated_copy(records, root / "overlay", graph)
            self.assertEqual(len(files), 1)
            self.assertEqual(files[0].read_bytes().count(b"exact (I)."), 2)
            self.assertEqual(origin.read_bytes(), source)

    def test_generated_copy_rejects_source_symlink(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = root / "real.v"
            original.write_bytes(b"Lemma a : True. Proof. exact I. Qed.\n")
            link = root / "link.v"
            link.symlink_to(original)
            d = declaration("A.a", ("prop",))
            graph = {"root": "A.a", "budget_complete": True,
                     "nodes": {"A.a": "opaque"}, "edges": []}
            records = {"A.a": {"source": link, "relative": "A/Origin.v",
                               "sha256": hashlib.sha256(original.read_bytes()).hexdigest(),
                               "span": None, "original": d, "candidate": d}}
            with self.assertRaisesRegex(ReconstructionError, "GENERATED_COPY_SOURCE_PATH"):
                prepare_generated_copy(records, root / "overlay", graph)


if __name__ == "__main__":
    unittest.main()
