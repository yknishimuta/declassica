from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from declassica.inventory import inventory_source
from declassica.native_materialize import (MaterializationError, decode_term,
                                            match_source_inventory, proof_spans,
                                            source_declarations, read_declaration, replace_proofs,
                                            SectionBinder, SectionLocalReference,
                                            SourceDeclaration, ProofSpan, NativeDeclaration,
                                            render_section_body, specialization_paths)


def ref(name):
    encoded = name.encode().hex()
    return ["const", encoded, encoded]


class MaterializationTest(unittest.TestCase):
    def test_named_goal_variables_require_captured_scope(self):
        first = ["var", "4827"]
        second = ["var", "482730"]
        term = decode_term(["app", ["lambda", 1, ["prop"], first], [second]],
                           codec="native-term-v2", named_scope=("H'", "H'0"))
        self.assertIn("H'0", term.gallina)
        self.assertIn("H'", term.gallina)
        for scope in ((), ("H'",), ("H'", "H'"), ("H'", "outside.name")):
            with self.subTest(scope=scope), self.assertRaises(MaterializationError):
                decode_term(second, codec="native-term-v2", named_scope=scope)
        collision = decode_term(["lambda", 1, ["prop"], ["var", "6430"]],
                                codec="native-term-v2", named_scope=("d0",))
        self.assertIn("fun (d1 : Prop) => d0", collision.gallina)

    def test_v2_cast_kind_type_universe_and_binder_are_preserved(self):
        level = ["global", "436f72656c6962", "74657374", 2]
        sort = ["type", [[level, 0]], "54797065407b436f72656c69622e757d"]
        tree = ["lambda", 1, sort, ["cast", "vm", ["rel", 1], sort]]
        term = decode_term(tree, codec="native-term-v2")
        self.assertIn("<:", term.gallina)
        self.assertIn("Type@{Corelib.u}", term.gallina)
        self.assertEqual(term.tree[3][1], "vm")
        changed_cast = ["lambda", 1, sort, ["cast", "default", ["rel", 1], sort]]
        changed_level = ["lambda", 1, ["type", [[["global", "436f72656c6962", "74657374", 3], 0]],
                                          "54797065407b436f72656c69622e757d"],
                         ["cast", "vm", ["rel", 1], sort]]
        self.assertNotEqual(term.sha256, decode_term(changed_cast, codec="native-term-v2").sha256)
        self.assertNotEqual(term.sha256, decode_term(changed_level, codec="native-term-v2").sha256)

    def test_v2_reference_instance_and_version_mismatch(self):
        level = ["global", "436f72656c6962", "74657374", 2]
        tree = ["const", "546573742e66", "546573742e66", [[], [level], "407b752e76317d"]]
        term = decode_term(tree, codec="native-term-v2")
        self.assertIn("@{u.v1}", term.gallina)
        self.assertEqual(term.tree[-1][1][0][1], "Corelib")
        with self.assertRaisesRegex(MaterializationError, "NATIVE_TERM_SHAPE"):
            decode_term(tree, codec="native-term-v1")
        self.assertNotEqual(decode_term(["prop"]).sha256,
                            decode_term(["prop"], codec="native-term-v2").sha256)
        record = ["native-term-v1", "546573742e66", "546573742e66", ["prop"], ["prop"], ["prop"]]
        with self.assertRaisesRegex(MaterializationError, "NATIVE_TERM_SCHEMA"):
            read_declaration("DECLASSICA_NATIVE_TERM actual " + __import__("json").dumps(record), "actual")

    def test_v2_rejects_missing_or_malformed_universe_data(self):
        for tree in (["type", [], "54797065"],
                     ["type", [[["var", 0], 0]], "54797065"],
                     ["cast", "vm", ["prop"]],
                     ["cast", "unrecognized", ["prop"], ["prop"]],
                     ["const", "546573742e66", "546573742e66", [[], [], "407b787d"]]):
            with self.subTest(tree=tree), self.assertRaises(MaterializationError):
                decode_term(tree, codec="native-term-v2")

    def test_specialization_cannot_change_bound_evidence(self):
        head = ("const", "List.In", "List.In")
        nat = ("const", "Datatypes.nat", "Datatypes.nat")
        specialization = ("fix", 1, 1, ("prop",), ("prop",))
        original = ("app", head, (nat, ("rel", 2), ("rel", 1)))
        partial = ("app", head, (nat,))
        exact = ("app", specialization, (("rel", 2), ("rel", 1)))
        self.assertEqual(specialization_paths(original, exact, partial, specialization), [()])
        swapped = ("app", specialization, (("rel", 1), ("rel", 2)))
        with self.assertRaisesRegex(MaterializationError, "NATIVE_SPECIALIZATION_DRIFT"):
            specialization_paths(original, swapped, partial, specialization)

    def test_fixpoint_body_binds_recursive_name_after_outer_context(self):
        nat = ref("Corelib.Init.Datatypes.nat")
        tree = ["lambda", 1, nat,
                ["fix", 0, 1, ["prod", 1, nat, nat],
                 ["lambda", 1, nat, ["app", ["rel", 2], [["rel", 3]]]]]]
        self.assertIn(
            "(fix f1 (d2 : (@Corelib.Init.Datatypes.nat)) {struct d2} "
            ": (@Corelib.Init.Datatypes.nat) := (f1 d0))",
            decode_term(tree).gallina,
        )
        tree[3][1] = 1
        with self.assertRaisesRegex(MaterializationError, "NATIVE_FIX_TELESCOPE"):
            decode_term(tree)

    def test_same_type_evidence_swap_changes_native_body(self):
        proof_type = ref("Corelib.Init.Logic.True")
        first = ["lambda", 1, proof_type, ["lambda", 1, proof_type, ["rel", 2]]]
        second = ["lambda", 1, proof_type, ["lambda", 1, proof_type, ["rel", 1]]]
        self.assertNotEqual(decode_term(first).sha256, decode_term(second).sha256)
        proof_type_v2 = [*proof_type, [[], [], ""]]
        first_v2 = ["lambda", 1, proof_type_v2,
                    ["lambda", 1, proof_type_v2, ["rel", 2]]]
        second_v2 = ["lambda", 1, proof_type_v2,
                     ["lambda", 1, proof_type_v2, ["rel", 1]]]
        self.assertNotEqual(decode_term(first_v2, codec="native-term-v2").sha256,
                            decode_term(second_v2, codec="native-term-v2").sha256)

    def test_index_binder_precedes_scrutinee_alias_in_return_clause(self):
        equality = "Corelib.Init.Logic.eq".encode().hex()
        reflexivity = "Corelib.Init.Logic.eq_refl".encode().hex()
        nat = ref("Corelib.Init.Datatypes.nat")
        zero = ref("Corelib.Init.Datatypes.O")
        tree = ["case", equality, equality, 0, 2, [nat, zero], [1, 1], 1,
                ["app", ["ind", equality, equality, 0], [nat, ["rel", 2], ["rel", 2]]],
                ref("Test.proof"), [[reflexivity, [], ref("Test.refl")]], [0]]
        self.assertIn(
            "as d1 in @Corelib.Init.Logic.eq _ _ d0 return "
            "(@Corelib.Init.Logic.eq (@Corelib.Init.Datatypes.nat) d0 d0)",
            decode_term(tree).gallina,
        )

    def test_vernacular_cannot_be_rendered_as_a_reference(self):
        with self.assertRaisesRegex(MaterializationError, "NATIVE_IDENTIFIER"):
            decode_term(ref("Corelib.x). Axiom injected : False."))
        with self.assertRaisesRegex(MaterializationError, "NATIVE_OPEN_TERM"):
            decode_term(["rel", 1])

    def test_proof_replacement_preserves_header_settings_and_qed(self):
        header = "(* 前置き *)\nLemma foo : True.".encode()
        source = header + b"\nProof. exact I. Qed.\n"
        start = source.index(b"Lemma")
        proof = source.index(b"Proof.")
        end = source.index(b"Qed.")
        log = "\n".join([
            f"DECLASSICA_NATIVE_SPAN start 666f6f {start} {len(header)}",
            f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
            f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {end-1}",
            f"DECLASSICA_NATIVE_SPAN qed - {end} {end+4}",
        ])
        span = proof_spans(source, log)["foo"]
        term = decode_term(ref("Corelib.Init.Logic.I"))
        output = replace_proofs(source, [(span, term)])
        self.assertEqual(output[:span.start], source[:span.start])
        self.assertTrue(output.endswith(source[span.end:]))
        with self.assertRaisesRegex(MaterializationError, "NATIVE_STALE_SPAN"):
            replace_proofs(source.replace(b"exact", b"apply"), [(span, term)])

    def test_definition_qed_is_an_opaque_ast_bound_proof(self):
        source = (b"Definition opaque_def : True.\nProof. exact I. Qed.\n"
                  b"Definition nested_def : ltac:(let T := type of I in exact T).\n"
                  b"Proof. exact I. Qed.\n"
                  b"Definition inline_def : True := I.\n"
                  b"Lemma lemma_def : True.\nProof. exact I. Qed.\n"
                  b"Theorem theorem_def : True.\nProof. exact I. Qed.\n")
        rows = []
        for kind, name in (("Definition", "opaque_def"), ("Definition", "nested_def"),
                           ("Lemma", "lemma_def"),
                           ("Theorem", "theorem_def")):
            start = source.index(f"{kind} {name}".encode())
            proof = source.index(b"Proof.", start)
            qed = source.index(b"Qed.", proof)
            rows.extend((
                f"DECLASSICA_NATIVE_SPAN start {name.encode().hex()} {start} {proof-1}",
                f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
                f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {qed-1}",
                f"DECLASSICA_NATIVE_SPAN qed - {qed} {qed+4}",
            ))
            if name == "nested_def":
                inline = source.index(b"Definition inline_def")
                end = source.index(b"\n", inline)
                rows.append(f"DECLASSICA_NATIVE_SPAN definition {b'inline_def'.hex()} {inline} {end}")
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.v"
            path.write_bytes(source)
            inventory = inventory_source(path, "Sample")
            parsed = source_declarations(source, "\n".join(rows))
            matched = match_source_inventory(source, inventory, parsed)
            self.assertEqual(inventory.declarations[0].opacity, "opaque")
            self.assertEqual(inventory.declarations[1].opacity, "opaque")
            self.assertEqual(inventory.declarations[2].opacity, "transparent")
            self.assertIsNotNone(matched["opaque_def"])
            self.assertIsNotNone(matched["nested_def"])
            self.assertIsNone(matched["inline_def"])
            self.assertIsNotNone(matched["lemma_def"])
            self.assertIsNotNone(matched["theorem_def"])
            changed = dict(parsed, opaque_def=replace(parsed["opaque_def"], end=source.index(b"Qed.")))
            with self.assertRaisesRegex(MaterializationError, "NATIVE_AST_PROOF_BOUNDARY"):
                match_source_inventory(source, inventory, changed)

    def test_definition_defined_remains_transparent_and_ast_refused(self):
        source = b"Definition transparent_def : True.\nProof. exact I. Defined.\n"
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.v"
            path.write_bytes(source)
            declaration = inventory_source(path, "Sample").declarations[0]
            self.assertEqual(declaration.opacity, "transparent")
            self.assertEqual(declaration.span.end, source.index(b"Defined.") + len(b"Defined."))
        with self.assertRaisesRegex(MaterializationError, "NATIVE_UNSUPPORTED_VERNACULAR"):
            source_declarations(source, "DECLASSICA_NATIVE_SPAN unsupported - 0 10")

    def test_unknown_ast_scope_blocks_replacement(self):
        with self.assertRaisesRegex(MaterializationError, "NATIVE_COMPLEX_SOURCE_SCOPE"):
            proof_spans(b"Section S.", "DECLASSICA_NATIVE_SPAN scope - 0 10")

    def test_section_context_keeps_proof_span_and_rejects_unbalanced_scope(self):
        source = b"Section S.\nVariable U : Type.\nLemma foo : True.\nProof. exact I. Qed.\nEnd S.\n"
        start = source.index(b"Lemma")
        proof = source.index(b"Proof.")
        qed = source.index(b"Qed.")
        ending = source.index(b"End S.")
        rows = [
            "DECLASSICA_NATIVE_SPAN section_start 53 0 10",
            "DECLASSICA_NATIVE_SPAN context - 11 29",
            f"DECLASSICA_NATIVE_SPAN start 666f6f {start} {proof-1}",
            f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
            f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {qed-1}",
            f"DECLASSICA_NATIVE_SPAN qed - {qed} {qed+4}",
            f"DECLASSICA_NATIVE_SPAN section_end 53 {ending} {ending+6}",
        ]
        self.assertEqual(set(proof_spans(source, "\n".join(rows))), {"foo"})
        with self.assertRaisesRegex(MaterializationError, "NATIVE_SECTION_BALANCE"):
            proof_spans(source, "\n".join(rows[:-1]))
        rows[-1] = rows[-1].replace("section_end 53", "section_end 54")
        with self.assertRaisesRegex(MaterializationError, "NATIVE_SECTION_BALANCE"):
            proof_spans(source, "\n".join(rows))

    def test_section_replay_uses_ast_origin_and_typed_binder_telescope(self):
        source = b"Section S.\nVariable p q : Prop.\nLemma foo : Prop.\nProof. exact p. Qed.\nEnd S.\n"
        header = source.index(b"Lemma foo")
        proof = source.index(b"Proof.")
        qed = source.index(b"Qed.")
        ending = source.index(b"End S.")
        rows = [
            "DECLASSICA_NATIVE_SPAN section_start 53 0 10",
            "DECLASSICA_NATIVE_SPAN context 70,71 11 31",
            f"DECLASSICA_NATIVE_SPAN start 666f6f {header} {proof-1}",
            f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
            f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {qed-1}",
            f"DECLASSICA_NATIVE_SPAN qed - {qed} {qed+4}",
            f"DECLASSICA_NATIVE_SPAN segment_end 53 {ending} {ending+6}",
        ]
        span = proof_spans(source, "\n".join(rows))["foo"]
        self.assertEqual([item.name for item in span.section_binders], ["p", "q"])
        body = decode_term(["lambda", 1, ["prop"], ["lambda", 1, ["prop"], ["rel", 2]]],
                           codec="native-term-v2")
        typ = decode_term(["prod", 1, ["prop"], ["prod", 1, ["prop"], ["prop"]]],
                          codec="native-term-v2")
        self.assertEqual(render_section_body(body, typ, span.section_binders), "p")
        generated = replace_proofs(source, [(span, body, typ)])
        self.assertIn(b"exact (p).", generated)
        wrong_type = decode_term(["prod", 1, ["set"], ["prod", 1, ["prop"], ["prop"]]],
                                 codec="native-term-v2")
        with self.assertRaisesRegex(MaterializationError, "NATIVE_SECTION_BINDER_TYPE"):
            render_section_body(body, wrong_type, span.section_binders)
        with self.assertRaisesRegex(MaterializationError, "NATIVE_STALE_SPAN"):
            replace_proofs(source.replace(b"p q", b"x y"), [(span, body, typ)])

    def test_section_local_definition_is_preserved_outside_replaced_proof(self):
        source = (b"Section S.\nVariable P : Prop.\nLet Q := P.\n"
                  b"Lemma lemma : Q -> P.\nProof. intro h; exact h. Qed.\nEnd S.\n")
        start = source.index(b"Lemma lemma")
        proof = source.index(b"Proof.")
        qed = source.index(b"Qed.")
        ending = source.index(b"End S.")
        log = "\n".join((
            "DECLASSICA_NATIVE_SPAN section_start 53 0 10",
            "DECLASSICA_NATIVE_SPAN context 50 11 29",
            "DECLASSICA_NATIVE_SPAN local_definition 51 30 41",
            f"DECLASSICA_NATIVE_SPAN start 6c656d6d61 {start} {proof-1}",
            f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
            f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {qed-1}",
            f"DECLASSICA_NATIVE_SPAN qed - {qed} {qed+4}",
            f"DECLASSICA_NATIVE_SPAN segment_end 53 {ending} {ending+6}",
        ))
        span = proof_spans(source, log)["lemma"]
        self.assertEqual([(item.name, item.kind) for item in span.section_binders],
                         [("P", "assumption"), ("Q", "definition")])
        body = decode_term(["lambda", 1, ["prop"],
                            ["let", 1, ["rel", 1], ["prop"],
                             ["lambda", 1, ["rel", 1], ["rel", 1]]]],
                           codec="native-term-v2")
        typ = decode_term(["prod", 1, ["prop"], ["prod", 1, ["rel", 1], ["rel", 2]]],
                          codec="native-term-v2")
        generated = replace_proofs(source, [(span, body, typ, body)])
        self.assertEqual(generated[:span.start], source[:span.start])
        self.assertIn(b"Let Q := P.", generated)
        self.assertNotIn(b"let d1", generated)
        wrong_definition = decode_term(["lambda", 1, ["prop"],
                                        ["let", 1, ["prop"], ["prop"],
                                         ["lambda", 1, ["rel", 1], ["rel", 1]]]],
                                       codec="native-term-v2")
        with self.assertRaisesRegex(MaterializationError, "NATIVE_SECTION_DEFINITION"):
            render_section_body(body, typ, span.section_binders, wrong_definition)

    def test_interleaved_section_definition_preserves_binder_order(self):
        binders = (SectionBinder("P", 0, 1, "p"),
                   SectionBinder("Q", 1, 2, "q", "definition"),
                   SectionBinder("R", 2, 3, "r"))
        body = decode_term(["lambda", 1, ["prop"],
                            ["let", 1, ["rel", 1], ["prop"],
                             ["lambda", 1, ["prop"], ["rel", 2]]]],
                           codec="native-term-v2")
        typ = decode_term(["prod", 1, ["prop"],
                           ["prod", 1, ["prop"], ["prop"]]],
                          codec="native-term-v2")
        self.assertEqual(render_section_body(body, typ, binders, body), "Q")
        with self.assertRaisesRegex(MaterializationError, "NATIVE_SECTION_DEFINITION"):
            render_section_body(body, typ, (binders[1], binders[0], binders[2]), body)

    def test_section_reference_uses_typed_prefix_and_source_origin(self):
        binders = (SectionBinder("P", 0, 1, "p"),
                   SectionBinder("h", 2, 3, "h"))
        target_span = ProofSpan("target", "source", "header", "proof",
                                100, 110, 111, 120, binders)
        helper_span = ProofSpan("helper", "source", "hheader", "hproof",
                                10, 20, 21, 30, binders)
        helper_source = SourceDeclaration("helper", "proof", 10, 30, helper_span)
        name = "Pkg.Mod.helper"
        constant = ["const", name.encode().hex(), name.encode().hex(), [[], [], ""]]
        typ = decode_term(["prod", 1, ["prop"], ["prod", 1, ["rel", 1], ["prop"]]],
                          codec="native-term-v2")
        external_type = decode_term(["prod", 1, ["prop"],
            ["prod", 1, ["rel", 1], ["prod", 1, ["prop"], ["prop"]]]],
            codec="native-term-v2")
        external = NativeDeclaration(name, name, external_type, external_type, external_type)
        reference = SectionLocalReference(helper_source, external)
        term = decode_term(["lambda", 1, ["prop"], ["lambda", 1, ["rel", 1],
                            ["app", constant, [["rel", 2], ["rel", 1], ["rel", 1]]]]],
                           codec="native-term-v2")
        rendered = render_section_body(term, typ, binders, term,
            local_references=(reference,), target_span=target_span,
            target_canonical="Pkg.Mod.target")
        self.assertEqual(rendered, "(@helper h)")
        swapped = decode_term(["lambda", 1, ["prop"], ["lambda", 1, ["rel", 1],
                               ["app", constant, [["rel", 1], ["rel", 2], ["rel", 1]]]]],
                              codec="native-term-v2")
        with self.assertRaisesRegex(MaterializationError, "REFERENCE_BINDER"):
            render_section_body(swapped, typ, binders, swapped,
                local_references=(reference,), target_span=target_span,
                target_canonical="Pkg.Mod.target")
        with self.assertRaisesRegex(MaterializationError, "REFERENCE_ORIGIN"):
            render_section_body(term, typ, binders, term,
                local_references=(SectionLocalReference(helper_source,
                    replace(external, canonical="Other.Mod.helper")),),
                target_span=target_span, target_canonical="Pkg.Mod.target")

    def test_section_reference_definition_and_universe_fail_closed(self):
        binders = (SectionBinder("P", 0, 1, "p"),
                   SectionBinder("Q", 2, 3, "q", "definition"))
        target_span = ProofSpan("target", "source", "header", "proof",
                                100, 110, 111, 120, binders)
        helper_span = ProofSpan("helper", "source", "hheader", "hproof",
                                10, 20, 21, 30, binders)
        helper_source = SourceDeclaration("helper", "proof", 10, 30, helper_span)
        name = "Pkg.Mod.helper"
        constant = ["const", name.encode().hex(), name.encode().hex(), [[], [], ""]]
        typ = decode_term(["prod", 1, ["prop"], ["prop"]], codec="native-term-v2")
        external = NativeDeclaration(name, name, typ, typ, typ)
        reference = SectionLocalReference(helper_source, external)
        body = decode_term(["lambda", 1, ["prop"],
                            ["let", 1, ["rel", 1], ["prop"],
                             ["app", constant, [["rel", 2], ["rel", 1]]]]],
                           codec="native-term-v2")
        self.assertEqual(render_section_body(body, typ, binders, body,
            local_references=(reference,), target_span=target_span,
            target_canonical="Pkg.Mod.target"), "(@helper Q)")
        wrong_type = decode_term(["prod", 1, ["set"], ["prop"]], codec="native-term-v2")
        with self.assertRaisesRegex(MaterializationError, "REFERENCE_TYPE"):
            render_section_body(body, typ, binders, body,
                local_references=(SectionLocalReference(helper_source,
                    replace(external, public_type=wrong_type)),),
                target_span=target_span, target_canonical="Pkg.Mod.target")
        with self.assertRaisesRegex(MaterializationError, "REFERENCE_ORIGIN"):
            render_section_body(body, typ, binders, body,
                local_references=(SectionLocalReference(helper_source,
                    replace(external, constraints=(("universe",),))),),
                target_span=target_span, target_canonical="Pkg.Mod.target")

    def test_parser_recorded_definition_and_settings_preserve_proof_boundary(self):
        source = (b"Definition decidable (P:Prop) := P \\/ ~ P.\n"
                  b"Theorem foo : True.\nProof. exact I. Qed.\n"
                  b"#[local] Hint Resolve foo : core.\n")
        start = source.index(b"Theorem")
        proof = source.index(b"Proof.")
        qed = source.index(b"Qed.")
        hint = source.index(b"#[local]")
        rows = [
            "DECLASSICA_NATIVE_SPAN definition 646563696461626c65 0 42",
            f"DECLASSICA_NATIVE_SPAN start 666f6f {start} {proof-1}",
            f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
            f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {qed-1}",
            f"DECLASSICA_NATIVE_SPAN qed - {qed} {qed+4}",
            f"DECLASSICA_NATIVE_SPAN setting - {hint} {len(source)-1}",
        ]
        spans = proof_spans(source, "\n".join(rows))
        self.assertEqual(set(spans), {"decidable", "foo"})
        self.assertIsNone(spans["decidable"])
        self.assertEqual(spans["foo"].start, proof+6)
        with self.assertRaisesRegex(MaterializationError, "NATIVE_SPAN_ORDER"):
            proof_spans(source, "\n".join(rows[:1] + rows[:1]))

    def test_ast_identity_location_and_proof_end_are_checked_against_inventory(self):
        source = b"Definition base := True.\nLemma foo : True.\nProof. exact I. Qed.\n"
        start = source.index(b"Lemma")
        proof = source.index(b"Proof.")
        qed = source.index(b"Qed.")
        rows = "\n".join((
            "DECLASSICA_NATIVE_SPAN definition 62617365 0 24",
            f"DECLASSICA_NATIVE_SPAN start 666f6f {start} {proof-1}",
            f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
            f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {qed-1}",
            f"DECLASSICA_NATIVE_SPAN qed - {qed} {qed+4}",
        ))
        parsed = source_declarations(source, rows)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Sample.v"
            path.write_bytes(source)
            inventory = inventory_source(path, "Sample")
            spans = match_source_inventory(source, inventory, parsed)
            self.assertIsNone(spans["base"])
            self.assertEqual(spans["foo"].end, qed)
            wrong_start = dict(parsed, foo=replace(parsed["foo"], start=0))
            with self.assertRaisesRegex(MaterializationError, "NATIVE_AST_DECLARATION_LOCATION"):
                match_source_inventory(source, inventory, wrong_start)
            wrong_end = dict(parsed, foo=replace(parsed["foo"], end=qed+1))
            with self.assertRaisesRegex(MaterializationError, "NATIVE_AST_PROOF_BOUNDARY"):
                match_source_inventory(source, inventory, wrong_end)
            wrong_kind = dict(parsed, base=replace(parsed["base"], kind="proof"))
            with self.assertRaisesRegex(MaterializationError, "NATIVE_AST_PROOF_BOUNDARY"):
                match_source_inventory(source, inventory, wrong_kind)
            with self.assertRaisesRegex(MaterializationError, "NATIVE_AST_INVENTORY_MISMATCH"):
                match_source_inventory(source, inventory, {"base": parsed["base"]})

    def test_module_context_distinguishes_identical_local_names(self):
        source = (b"Module A.\nLemma same : True.\nProof. exact I. Qed.\nEnd A.\n"
                  b"Module B.\nLemma same : True.\nProof. exact I. Qed.\nEnd B.\n")
        rows = []
        for module in ("A", "B"):
            start = source.index(f"Module {module}.".encode())
            lemma = source.index(b"Lemma same", start)
            proof = source.index(b"Proof.", lemma)
            qed = source.index(b"Qed.", proof)
            end = source.index(f"End {module}.".encode(), qed)
            rows.extend((
                f"DECLASSICA_NATIVE_SPAN module_start {module.encode().hex()} {start} {start+9}",
                f"DECLASSICA_NATIVE_SPAN start 73616d65 {lemma} {proof-1}",
                f"DECLASSICA_NATIVE_SPAN proof - {proof} {proof+6}",
                f"DECLASSICA_NATIVE_SPAN tactic - {proof+7} {qed-1}",
                f"DECLASSICA_NATIVE_SPAN qed - {qed} {qed+4}",
                f"DECLASSICA_NATIVE_SPAN segment_end {module.encode().hex()} {end} {end+6}",
            ))
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Modules.v"
            path.write_bytes(source)
            spans = match_source_inventory(source, inventory_source(path, "Modules"),
                                           source_declarations(source, "\n".join(rows)))
            self.assertEqual(set(spans), {"A.same", "B.same"})
            with self.assertRaisesRegex(MaterializationError, "NATIVE_SCOPE_BALANCE"):
                source_declarations(source, "\n".join(rows[:-1]))
            wrong_end = rows.copy()
            wrong_end[-1] = wrong_end[-1].replace("segment_end 42", "segment_end 43")
            with self.assertRaisesRegex(MaterializationError, "NATIVE_SCOPE_BALANCE"):
                source_declarations(source, "\n".join(wrong_end))


class NativePublicationTest(unittest.TestCase):
    def test_native_replay_binds_source_named_key_to_compiled_client_bytes(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        import json

        from declassica.finalizer import (FinalizationError, GenerationManifest,
                                          _digest, _validate_native_evidence,
                                          atomic_publish, load_verified_receipt)
        from declassica.native_protocol import digest

        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "candidate"
            (root / "client").mkdir(parents=True)
            inputs = {"client/client.v": b"fixed source", "client/client.vo": b"opaque byte fixture"}
            hashes = {name: digest(value) for name, value in inputs.items()}
            origins = {"target/client/client.vo": hashes["client/client.vo"]}
            inputs["native-readback.json"] = json.dumps({"codec": "native-term-v2",
                                                        "declarations": {"A.test": {}}}).encode()
            inputs["native-closure.json"] = json.dumps({"actual_artifacts": origins}).encode()
            for name, value in inputs.items():
                (root / name).write_bytes(value)
            generated = {name: digest(value) for name, value in inputs.items()}
            gates = {name: {"status": "PASS"} for name in
                     ("G-TYPE", "G-ASSUMPTIONS", "G-COMPLETE", "G-REPLAY",
                      "G-COVERAGE", "G-CLOSURE", "G-COMPUTATION")}
            gates["G-TYPE"]["native_evidence_sha256"] = generated["native-readback.json"]
            gates["G-ASSUMPTIONS"]["native_audited_declarations"] = 1
            gates["G-COVERAGE"]["declarations"] = 1
            gates["G-REPLAY"]["client_vo_sha256"] = {"client.v": hashes["client/client.vo"]}
            gates["G-CLOSURE"].update(actual_artifacts=origins,
                                     native_evidence_sha256=generated["native-closure.json"])
            manifest = GenerationManifest.create(
                case_id="native-control", contract_sha256="contract", profile_sha256="profile",
                environment={}, dependencies={}, inputs={}, generated=generated,
                clients={"Client.client": hashes["client/client.v"]},
                checker={"native_codec": "native-term-v2", "native_gates_sha256": _digest(gates)},
            )
            evidence = {"gates": gates, "native": {"sha256": generated["native-readback.json"],
                                                   "declarations": 1}}
            old_record = json.dumps({"codec": "native-term-v1",
                                     "declarations": {"A.test": {}}}).encode()
            (root / "native-readback.json").write_bytes(old_record)
            with self.assertRaisesRegex(FinalizationError, "codec differs"):
                _validate_native_evidence(manifest, evidence, root)
            (root / "native-readback.json").write_bytes(inputs["native-readback.json"])
            published = atomic_publish(root, Path(tmp) / "publication", manifest, evidence=evidence)
            self.assertEqual(load_verified_receipt(published / "receipt.json"), manifest)

            readback_path = published / "accepted/native-readback.json"
            readback_path.write_bytes(old_record)
            with self.assertRaises(FinalizationError):
                load_verified_receipt(published / "receipt.json")

    def test_missing_or_unbound_native_gate_cannot_publish(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from declassica.finalizer import FinalizationError, GenerationManifest, atomic_publish

        with TemporaryDirectory() as tmp:
            candidate = Path(tmp) / "candidate"
            candidate.mkdir()
            publication = Path(tmp) / "publication"
            manifest = GenerationManifest.create(
                case_id="native-control", contract_sha256="contract", profile_sha256="profile",
                environment={}, dependencies={}, inputs={}, generated={}, clients={},
                checker={"native_codec": "native-term-v2"},
            )
            gates = {name: {"status": "PASS"} for name in
                     ("G-TYPE", "G-ASSUMPTIONS", "G-COMPLETE", "G-REPLAY",
                      "G-COVERAGE", "G-CLOSURE", "G-COMPUTATION")}
            missing = {key: gate for key, gate in gates.items() if key != "G-REPLAY"}
            with self.assertRaisesRegex(FinalizationError, "seven passing gates"):
                atomic_publish(candidate, publication, manifest, evidence={"gates": missing})
            with self.assertRaisesRegex(FinalizationError, "same generation"):
                atomic_publish(candidate, publication, manifest,
                               evidence={"gates": gates, "native": {"sha256": "forged"}})
            self.assertFalse(publication.exists())
