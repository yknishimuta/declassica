import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from declassica.native_local_execution import (LocalExecutionError, LocalProposal,
                                                ast_suffixes, merge_replays,
                                                solver_applicable)
from declassica.native_materialize import NativeDeclaration, ProofSpan, decode_term


class NativeLocalExecutionTest(unittest.TestCase):
    def test_ast_suffixes_are_bounded_and_derived_from_source(self):
        source = b"Proof. one. two. three. Qed."
        span = ProofSpan("p", hashlib.sha256(source).hexdigest(), "", "", 0, 0, 6, 24)
        ast = "\n".join(f"DECLASSICA_NATIVE_SPAN tactic - {a} {b}"
                        for a, b in ((7, 11), (12, 16), (17, 23)))
        self.assertEqual(ast_suffixes(source, span, ast, limit=2), (17, 12))
        with self.assertRaisesRegex(LocalExecutionError, "NATIVE_LOCAL_AST_DUPLICATE"):
            ast_suffixes(source, span, ast + "\nDECLASSICA_NATIVE_SPAN tactic - 17 23", limit=3)

    def test_only_existing_solver_type_shape_is_eligible(self):
        cardinal = ["ind", "Stdlib.Sets.Finite_sets.cardinal".encode().hex(),
                    "Stdlib.Sets.Finite_sets.cardinal".encode().hex(), 0]
        equality = ["ind", "Corelib.Init.Logic.eq".encode().hex(),
                    "Corelib.Init.Logic.eq".encode().hex(), 0]
        typ = decode_term(["prod", 1, cardinal,
                           ["prod", 1, cardinal, equality]])
        proof = decode_term(["prop"])
        decl = NativeDeclaration("A.x", "A.x", typ, typ, proof)
        self.assertTrue(solver_applicable(decl))
        self.assertFalse(solver_applicable(NativeDeclaration(
            "A.y", "A.y", proof, proof, proof)))

    def test_merge_keeps_unmodified_bytes_and_rejects_overlap(self):
        source = b"abcdeFGHIJklm"
        def local(start, end, value):
            result = source[:start] + value + source[end:]
            return LocalProposal(result, None, start, end, None, "", "", ())
        first = local(5, 10, b"new")
        self.assertEqual(merge_replays(source, [], [first]), b"abcdenewklm")
        with self.assertRaisesRegex(LocalExecutionError, "NATIVE_LOCAL_OVERLAPPING_REPLAY"):
            merge_replays(source, [], [first, local(7, 11, b"wrong")])


if __name__ == "__main__":
    unittest.main()
