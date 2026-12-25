import unittest

from declassica.b39_obligations import Evidence, Obligation, PlanningStop, plan


def evidence(term="a", goal="g", context="c", universe="u"):
    return Evidence(term, goal, context, universe, ())


def obligation(site="s", *, goal="g", context="c", universe="u",
               dependencies=(), candidates=(), source_position=0):
    return Obligation(site, goal, context, universe, dependencies, candidates,
                      source_position)


class B39ObligationTest(unittest.TestCase):
    def test_orders_and_reuses_only_identical_typed_context(self):
        rows = [obligation("first", candidates=(evidence(),)),
                obligation("second", dependencies=("first",), source_position=1)]
        result = plan(rows, budget=8)
        self.assertEqual(result.order, ("first", "second"))
        self.assertEqual(result.selected, (("first", "a"), ("second", "a")))

    def test_duplicate_site_refused(self):
        with self.assertRaisesRegex(PlanningStop, "DUPLICATE_SITE"):
            plan([obligation(), obligation()], budget=8)

    def test_cycle_refused(self):
        with self.assertRaisesRegex(PlanningStop, "CYCLE"):
            plan([obligation("a", dependencies=("b",), candidates=(evidence(),)),
                  obligation("b", dependencies=("a",), candidates=(evidence(),), source_position=1)],
                 budget=8)

    def test_ambiguous_terms_refused(self):
        with self.assertRaisesRegex(PlanningStop, "AMBIGUOUS"):
            plan([obligation(candidates=(evidence("a"), evidence("b")))], budget=8)
        with self.assertRaisesRegex(PlanningStop, "AMBIGUOUS"):
            plan([obligation("first", candidates=(evidence("a"),)),
                  obligation("second", candidates=(evidence("b"),), source_position=1)], budget=8)

    def test_source_position_precedes_reuse(self):
        rows = [obligation("later", candidates=(evidence(),), source_position=1),
                obligation("earlier", source_position=0)]
        with self.assertRaisesRegex(PlanningStop, "NO_CANDIDATE"):
            plan(rows, budget=8)

    def test_duplicate_source_position_refused(self):
        rows = [obligation("first", candidates=(evidence(),)),
                obligation("second", candidates=(evidence(),))]
        with self.assertRaisesRegex(PlanningStop, "DUPLICATE_SOURCE_POSITION"):
            plan(rows, budget=8)

    def test_context_and_universe_drift_refused(self):
        for changed in (evidence(context="other"), evidence(universe="other")):
            with self.subTest(changed=changed):
                with self.assertRaisesRegex(PlanningStop, "TYPE_CONTEXT_DRIFT"):
                    plan([obligation(candidates=(changed,))], budget=8)

    def test_budget_and_missing_candidate_distinct(self):
        with self.assertRaisesRegex(PlanningStop, "BUDGET"):
            plan([obligation(candidates=(evidence(),))], budget=0)
        with self.assertRaisesRegex(PlanningStop, "NO_CANDIDATE"):
            plan([obligation()], budget=8)

    def test_global_assumption_refused(self):
        bad = Evidence("a", "g", "c", "u", ("classic",))
        with self.assertRaisesRegex(PlanningStop, "GLOBAL_ASSUMPTION"):
            plan([obligation(candidates=(bad,))], budget=8)


if __name__ == "__main__":
    unittest.main()
