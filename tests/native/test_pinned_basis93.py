"""Small refusal controls for the opt-in fixed 9.3 profile."""

import hashlib
import contextlib
import io
from pathlib import Path
import tempfile
import unittest

from declassica.cli import main, parser
from declassica.pinned_basis93 import _anchor


REPO = Path(__file__).resolve().parents[2]
ANCHOR = REPO / "src/declassica/data/pinned_basis93/anchor-v6.json"
ANCHOR_SHA256 = "3567e08983c81a3f52bf19d69fa5914c831349c8281dbbe40621bd3020781a2e"


class PinnedBasis93Test(unittest.TestCase):
    def test_anchor_is_externally_pinned(self):
        self.assertEqual(hashlib.sha256(ANCHOR.read_bytes()).hexdigest(), ANCHOR_SHA256)
        with self.assertRaisesRegex(ValueError, "EXTERNAL_ANCHOR_DRIFT"):
            _anchor(REPO, ANCHOR, "0" * 64)

    def test_profile_selection_is_explicit(self):
        args = parser().parse_args(["basis93", "--profile", "pinned-basis93-v4",
                                    "--anchor", str(ANCHOR), "--anchor-sha256", ANCHOR_SHA256,
                                    "--output", "/private/tmp/b38-act-test"])
        self.assertEqual(args.profile, "pinned-basis93-v4")

    def test_existing_output_is_refused_before_verification(self):
        with tempfile.TemporaryDirectory() as root:
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                status = main(["basis93", "--profile", "pinned-basis93-v4",
                               "--anchor", str(ANCHOR), "--anchor-sha256", ANCHOR_SHA256,
                               "--output", root])
            self.assertEqual(status, 2)
            self.assertIn('"reason": "OUTPUT_EXISTS"', output.getvalue())


if __name__ == "__main__":
    unittest.main()
