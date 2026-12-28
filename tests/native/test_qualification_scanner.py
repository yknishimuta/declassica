import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "reports/b70"))
from qualification_scanner import pinned_source_module


class QualificationScannerTest(unittest.TestCase):
    def test_nested_declaration_uses_pinned_source_file(self):
        modules = {"Stdlib.Arith.PeanoNat": {}, "Stdlib.Arith": {}}
        self.assertEqual(pinned_source_module(
            "Stdlib.Arith.PeanoNat.Nat.strong_induction_le", modules),
            "Stdlib.Arith.PeanoNat")
        self.assertIsNone(pinned_source_module("Other.Arith.PeanoNat.Nat.x", modules))


if __name__ == "__main__":
    unittest.main()
