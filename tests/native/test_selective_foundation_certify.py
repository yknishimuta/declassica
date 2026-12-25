"""The fixed basis source must be reconstructed from reviewed inputs."""

import hashlib
import json
import unittest

from declassica.selective_foundation_certify import (
    CertificationError, DATA, MODULES, source_from_producer,
)


class SelectiveFoundationSourceTest(unittest.TestCase):
    def test_all_fixed_source_producers_match_pins(self):
        spec = json.loads((DATA / "selection.json").read_text())
        self.assertEqual(set(MODULES), set(spec["components"]))
        for logical in MODULES:
            with self.subTest(logical=logical):
                item = spec["components"][logical]
                self.assertEqual(hashlib.sha256(source_from_producer(item)).hexdigest(),
                                 item["sha256"])

    def test_ambiguous_rewrite_is_rejected(self):
        spec = json.loads((DATA / "selection.json").read_text())
        item = json.loads(json.dumps(spec["components"]["Stdlib.Sets.Ensembles"]))
        item["producer"]["changes"][0]["before"] = "missing source token"
        with self.assertRaisesRegex(CertificationError, "AMBIGUOUS_SOURCE_REWRITE"):
            source_from_producer(item)


if __name__ == "__main__":
    unittest.main()
