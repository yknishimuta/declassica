"""R9 report controls must reject a candidate hidden in a failed row."""

from pathlib import Path
import sys
import unittest


REPORTS = Path(__file__).resolve().parents[2] / "reports/b37-native-v2-development"
sys.path.insert(0, str(REPORTS))
from r9_summarize import validate_external_row  # noqa: E402


class R9ReportingTest(unittest.TestCase):
    def test_candidate_and_unreached_stages_are_checked(self):
        row = {"readback": True, "candidate": False,
               "kernel_type": "NOT_REACHED", "assumptions": "NOT_REACHED",
               "regeneration": "NOT_REACHED", "seven_gates": "NOT_REACHED",
               "candidate_reason": "EVIDENCE_SEARCH_NO_WITNESS"}
        validate_external_row(row)
        for field, replacement in (("candidate", True), ("kernel_type", "PASS"),
                                   ("assumptions", "PASS"), ("readback", False)):
            changed = dict(row, **{field: replacement})
            with self.subTest(field=field), self.assertRaises(AssertionError):
                validate_external_row(changed)


if __name__ == "__main__":
    unittest.main()
