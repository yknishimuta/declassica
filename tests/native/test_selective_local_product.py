"""Local opt-in and external-anchor rejection controls."""

import json
import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from contextlib import redirect_stdout

from declassica.cli import main, parser
from declassica.selective_local_product import (
    CHECKER_ANCHOR, CHECKER_ANCHOR_SHA256, safe_output,
)
from declassica.selective_local_receipt import anchored, verify_receipt
from declassica.selective_verification_core import Rejected


class SelectiveLocalProductTest(unittest.TestCase):
    def test_opt_in_requires_fixed_profile(self):
        command = parser()
        with self.assertRaises(SystemExit):
            command.parse_args(["selective-local", "--output", "/private/tmp/example"])
        args = command.parse_args(["selective-local", "--profile", "fixed-sets92-two",
                                   "--output", "/private/tmp/example"])
        self.assertEqual(args.command, "selective-local")

    def test_anchor_and_output_scope(self):
        self.assertEqual(anchored(CHECKER_ANCHOR, CHECKER_ANCHOR_SHA256)["id"],
                         "p06-r2-sets92-local-checker-v2")
        with TemporaryDirectory(dir="/private/tmp") as temporary:
            with self.assertRaisesRegex(ValueError, "UNSAFE_OR_EXISTING_OUTPUT"):
                safe_output(Path(temporary))
            with self.assertRaisesRegex(ValueError, "UNSAFE_OR_EXISTING_OUTPUT"):
                safe_output(Path(temporary) / ".." / "out")
            self.assertEqual(safe_output(Path(temporary) / "out"), Path(temporary) / "out")

    def test_bad_receipt_digest_never_creates_success_result(self):
        with TemporaryDirectory(dir="/private/tmp") as temporary:
            root = Path(temporary)
            receipt = root / "receipt.json"
            receipt.write_text(json.dumps({"payload": {"schema": "declassica.selective-local-receipt.v1"},
                                           "payload_sha256": "0" * 64},
                                          sort_keys=True, separators=(",", ":")) + "\n")
            with self.assertRaisesRegex(Rejected, "RECEIPT_FORMAT"):
                verify_receipt(receipt, root / "unused-input.json", CHECKER_ANCHOR,
                               CHECKER_ANCHOR_SHA256, root / "check")
            self.assertFalse((root / "check/result.json").exists())

    def test_rejected_receipt_has_machine_readable_diagnostic(self):
        output = io.StringIO()
        with patch("declassica.selective_local_receipt.verify_receipt",
                   side_effect=Rejected("RECEIPT_INDEPENDENT_MISMATCH")):
            with redirect_stdout(output):
                code = main(["selective-receipt", "--receipt", "/private/tmp/receipt.json",
                             "--input", "/private/tmp/input.json",
                             "--output", "/private/tmp/check"])
        self.assertEqual(code, 2)
        self.assertEqual(json.loads(output.getvalue()),
                         {"status": "REJECTED", "reason": "RECEIPT_INDEPENDENT_MISMATCH"})


if __name__ == "__main__":
    unittest.main()
