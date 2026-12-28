import unittest
import json

from declassica.native_materialize import MaterializationError
from declassica.native_subproof import read_goal, read_replacement, unique_changed_subtree


class SubproofCorrespondenceTest(unittest.TestCase):
    def test_capture_rejects_goal_drift_and_unapproved_helper(self):
        captured = ["native-goal-v1", "676f616c", [["assumption", "78", ["prop"]]],
                    ["var", "78"], []]
        context = read_goal("DECLASSICA_NATIVE_GOAL " + json.dumps(captured), "goal")
        replacement = ["native-local-term-v1", "676f616c", ["var", "78"],
                       ["var", "78"], ["var", "78"], []]
        row = "DECLASSICA_NATIVE_LOCAL_TERM " + json.dumps(replacement)
        self.assertEqual(read_replacement(row, "goal", context).transported.gallina, "x")
        replacement[2] = ["prop"]
        with self.assertRaisesRegex(MaterializationError, "NATIVE_LOCAL_GOAL_DRIFT"):
            read_replacement("DECLASSICA_NATIVE_LOCAL_TERM " + json.dumps(replacement),
                             "goal", context)
        replacement[2] = ["var", "78"]
        name = "B75.Helper".encode().hex()
        replacement[4] = ["const", name, name, [[], [], ""]]
        with self.assertRaisesRegex(MaterializationError, "NATIVE_LOCAL_RESEARCH_DEPENDENCY"):
            read_replacement("DECLASSICA_NATIVE_LOCAL_TERM " + json.dumps(replacement),
                             "goal", context)

    def test_new_constraints_require_explicit_growth_and_keep_old_constraints(self):
        captured = ["native-goal-v1", "676f616c", [["assumption", "78", ["prop"]]],
                    ["var", "78"], [["u", "le", "v"]]]
        context = read_goal("DECLASSICA_NATIVE_GOAL " + json.dumps(captured), "goal")
        replacement = ["native-local-term-v1", "676f616c", ["var", "78"],
                       ["var", "78"], ["var", "78"], [["u", "le", "v"], ["v", "le", "w"]]]
        row = "DECLASSICA_NATIVE_LOCAL_TERM " + json.dumps(replacement)
        with self.assertRaisesRegex(MaterializationError, "NATIVE_LOCAL_GOAL_DRIFT"):
            read_replacement(row, "goal", context)
        self.assertEqual(read_replacement(row, "goal", context,
                                          allow_constraint_growth=True).goal.tree,
                         context.goal.tree)
        replacement[5] = [["v", "le", "w"]]
        with self.assertRaisesRegex(MaterializationError, "NATIVE_LOCAL_GOAL_DRIFT"):
            read_replacement("DECLASSICA_NATIVE_LOCAL_TERM " + json.dumps(replacement),
                             "goal", context, allow_constraint_growth=True)

    def test_one_changed_branch_preserves_siblings(self):
        original = ("case", ("base", 1), ("empty", 2), ("add", 3))
        generated = ("case", ("base", 1), ("empty", 2), ("add", 4))
        self.assertEqual(unique_changed_subtree(original, generated), (3, 1))

    def test_multiple_changes_are_rejected(self):
        with self.assertRaisesRegex(MaterializationError, "NATIVE_LOCAL_MULTIPLE_CHANGES"):
            unique_changed_subtree(("case", ("base", 1), ("add", 2)),
                                   ("case", ("base", 3), ("add", 4)))

    def test_unchanged_body_is_not_a_reinsertion(self):
        with self.assertRaisesRegex(MaterializationError, "NATIVE_LOCAL_NO_CHANGE"):
            unique_changed_subtree(("proof", 1), ("proof", 1))
