"""Current Sets receipt controls; P04 controls remain at commit 312985f."""

from __future__ import annotations

import copy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from declassica.native_protocol import canonical, strict_json
from declassica.selective_local_product import CHECKER_ANCHOR, CHECKER_ANCHOR_SHA256
from declassica.selective_local_receipt import anchored, sha_bytes, verify_receipt
from declassica.selective_receipt import trust_anchor
from declassica.selective_verification_core import Rejected


REPO = Path(__file__).resolve().parents[2]
OLD_ANCHOR = REPO / "reports/p04/trust-anchor-r4-canonical.json"
OLD_ANCHOR_SHA256 = "554b51ca03208a6cca4b8e5f9f5e6ac418ddb2a55db91f409a02f6362638a061"
RECEIPT = REPO / "reports/p06-r2/evidence-final/receipt.json"
INPUT = REPO / "reports/p06-r2/evidence-final/generation/p02-input.json"


def encoded(payload: dict) -> bytes:
    return canonical({"payload": payload,
                      "payload_sha256": sha_bytes(canonical(payload))}) + b"\n"


class SelectiveReceiptTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = RECEIPT.read_bytes()
        cls.payload = strict_json(cls.raw)["payload"]

    def test_old_anchor_rejects_current_checker_and_new_anchor_is_fixed(self):
        with self.assertRaisesRegex(Rejected, "EXTERNAL_CHECKER_PIN_MISMATCH"):
            trust_anchor(OLD_ANCHOR, OLD_ANCHOR_SHA256)
        self.assertEqual(anchored(CHECKER_ANCHOR, CHECKER_ANCHOR_SHA256)["id"],
                         "p06-r2-sets92-local-checker-v2")
        with self.assertRaisesRegex(Rejected, "EXTERNAL_ANCHOR_PIN"):
            anchored(CHECKER_ANCHOR, "0" * 64)

    def test_current_receipt_has_deterministic_encoding(self):
        self.assertEqual(self.raw, encoded(self.payload))
        reordered = dict(reversed(list(self.payload.items())))
        self.assertEqual(self.raw, encoded(reordered))

    def test_duplicate_key_and_unsupported_schema_are_rejected(self):
        duplicate = b'{"payload":{},"payload":{},"payload_sha256":"' + b"0" * 64 + b'"}\n'
        with self.assertRaisesRegex(ValueError, "DUPLICATE_KEY"):
            strict_json(duplicate)
        changed = copy.deepcopy(self.payload)
        changed["schema"] = "declassica.unknown.v9"
        self._reject(changed, "RECEIPT_FORMAT")

    def _reject(self, payload: dict, reason: str = "RECEIPT_INDEPENDENT_MISMATCH") -> None:
        with TemporaryDirectory(dir="/private/tmp") as temporary:
            root = Path(temporary)
            receipt = root / "receipt.json"
            receipt.write_bytes(encoded(payload))
            output = root / "check"
            with patch("declassica.selective_local_receipt.check", return_value={}), \
                 patch("declassica.selective_local_receipt.observed",
                       return_value=self.payload):
                with self.assertRaisesRegex(Rejected, reason):
                    verify_receipt(receipt, INPUT, CHECKER_ANCHOR,
                                   CHECKER_ANCHOR_SHA256, output)
            self.assertFalse((output / "result.json").exists())

    def test_self_consistent_receipt_mutations_are_rejected(self):
        cases = (
            ("success_status", lambda p: p["decision"].update(status="VERIFIED")),
            ("original_identity", lambda p: p["post_generation"]["declarations"][0].update(
                original="A.Forged")),
            ("public_type", lambda p: p["post_generation"]["declarations"][0].update(
                generated_type=["forged"])),
            ("universe", lambda p: p["post_generation"]["declarations"][0].update(
                universe_constraints=[["fake", "eq", "fake"]])),
            ("expected_body", lambda p: p["post_generation"]["declarations"][0].update(
                candidate_body=["forged"])),
            ("dependency_edge", lambda p: p["post_generation"]["declarations"][0]
             ["closure_edges"].pop()),
            ("hidden_axiom", lambda p: p["post_generation"]["declarations"][0]
             ["axioms"].append("Classical_Prop.classic")),
            ("artifact_hash", lambda p: p["post_generation"]["loaded_artifacts"][0].update(
                sha256="0" * 64)),
            ("generation", lambda p: p["post_generation"].update(generation_id="0" * 64)),
            ("client_result", lambda p: p["post_generation"]["clients"][0]
             ["declarations"][0].update(body_sha256="0" * 64)),
            ("client_dependency", lambda p: p["post_generation"]["clients"][0]
             ["declarations"][0]["direct_dependencies"].append("A.Forged")),
            ("required_field", lambda p: p["post_generation"].pop("kernel")),
        )
        for label, change in cases:
            with self.subTest(label=label):
                payload = copy.deepcopy(self.payload)
                change(payload)
                self._reject(payload)

    def test_abnormal_recheck_does_not_leave_success_result(self):
        with TemporaryDirectory(dir="/private/tmp") as temporary:
            output = Path(temporary) / "check"
            with patch("declassica.selective_local_receipt.check",
                       side_effect=TimeoutError("kernel timeout")):
                with self.assertRaisesRegex(TimeoutError, "kernel timeout"):
                    verify_receipt(RECEIPT, INPUT, CHECKER_ANCHOR,
                                   CHECKER_ANCHOR_SHA256, output)
            self.assertFalse((output / "result.json").exists())


if __name__ == "__main__":
    unittest.main()
