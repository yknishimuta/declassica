"""Opt-in standard-local product path for the fixed Rocq 9.2 Sets profile."""

from __future__ import annotations

import json
import os
from pathlib import Path

from .selective_builder import run_pipeline
from .selective_local_freeze import freeze
from .selective_local_receipt import anchored, issue, verify_receipt
from .selective_product_checker import check
from .selective_verification_core import digest


DATA = Path(__file__).resolve().parent / "data/selective_sets92"
SELECTION = DATA / "selection.json"
FOUNDATION_ANCHOR = DATA / "foundation-anchor-r2.json"
CHECKER_ANCHOR = DATA / "checker-anchor-r2-v2.json"
FOUNDATION_ANCHOR_SHA256 = "3957df34ed217cb06efe8cdbe09cc2af33df9074420de3d95372fe1c4051a570"
CHECKER_ANCHOR_SHA256 = "59c66e574161fe9e6dbfbe98ea47418017838179ce9e8c80f547f76ececef44a"
SELECTION_SHA256 = "08f9a55f1087b2f4652d65d02afd86b502a15354f0992daf951f6f38691e5bf6"


def safe_output(path: Path) -> Path:
    if (not path.is_absolute() or ".." in path.parts or
            Path("/private/tmp") not in path.parents or path.exists() or
            (Path("/private/tmp") not in path.parent.resolve().parents
             and path.parent.resolve() != Path("/private/tmp"))):
        raise ValueError("UNSAFE_OR_EXISTING_OUTPUT")
    return path


def configure_repository(repository: Path | None) -> Path:
    """Bind wheel code to the companion source archive or an exact checkout."""
    from . import (selective_builder, selective_foundation, selective_foundation_certify,
                   selective_foundation_verify, selective_local_freeze,
                   selective_local_receipt, selective_product_checker,
                   selective_verification_core)

    root = (repository or Path(__file__).resolve().parents[2]).resolve(strict=True)
    if (not root.is_dir() or not (root / "native/engine").is_dir()
            or not (root / "docs/baseline").is_dir()):
        raise ValueError("PRODUCT_SOURCE_ROOT_MISSING")
    selective_builder.source_revision(root)
    for relative in ("selection.json", "foundation-anchor-r2.json",
                     CHECKER_ANCHOR.name, "foundation-profile-r2.json",
                     "client-bindings-r2.json"):
        if digest(root / "src/declassica/data/selective_sets92" / relative) != digest(DATA / relative):
            raise ValueError(f"PRODUCT_SOURCE_DATA_DRIFT:{relative}")
    modules = {
        "selective_product_checker.py": selective_product_checker,
        "selective_verification_core.py": selective_verification_core,
        "selective_foundation.py": selective_foundation,
        "selective_foundation_verify.py": selective_foundation_verify,
        "selective_foundation_certify.py": selective_foundation_certify,
    }
    anchor = json.loads(CHECKER_ANCHOR.read_text())
    for name, module in modules.items():
        expected = anchor["checker_sources"]["src/declassica/" + name]
        if digest(Path(module.__file__)) != expected:
            raise ValueError(f"INSTALLED_CHECKER_CODE_DRIFT:{name}")
    if digest(Path(selective_local_receipt.__file__)) != anchor["receipt_source"]:
        raise ValueError("INSTALLED_RECEIPT_CODE_DRIFT")
    selective_builder.REPO = root
    selective_foundation.REPO = root
    selective_foundation_certify.ROOT = root
    selective_local_freeze.REPO = root
    selective_local_freeze.SELECTION = root / "src/declassica/data/selective_sets92/selection.json"
    selective_local_freeze.PROFILE = root / "src/declassica/data/selective_sets92/foundation-profile-r2.json"
    selective_local_receipt.REPO = root
    selective_product_checker.REPO = root
    selective_verification_core.REPO = root
    return root


def run(output: Path, repository: Path | None = None) -> dict:
    output = safe_output(output)
    configure_repository(repository)
    anchored(CHECKER_ANCHOR, CHECKER_ANCHOR_SHA256)
    if digest(SELECTION) != SELECTION_SHA256 or digest(FOUNDATION_ANCHOR) != FOUNDATION_ANCHOR_SHA256:
        raise ValueError("FIXED_INPUT_DRIFT")
    output.mkdir(parents=True)
    try:
        generation = output / "generation"
        selection = json.loads(SELECTION.read_text())
        run_pipeline(selection, generation, foundation_anchor=FOUNDATION_ANCHOR,
                     foundation_anchor_sha256=FOUNDATION_ANCHOR_SHA256)
        check_input = freeze(generation)
        input_path = generation / "p02-input.json"
        checker_output = output / "checker"
        checker_output.mkdir()
        checked = check(check_input, checker_output)
        checked["input_file_sha256"] = digest(input_path)
        (checker_output / "result.json").write_text(json.dumps(checked, indent=2) + "\n")
        receipt = issue(input_path, checker_output / "result.json", CHECKER_ANCHOR,
                        CHECKER_ANCHOR_SHA256, output / "receipt-issuer")
        independently_checked = verify_receipt(receipt, input_path, CHECKER_ANCHOR,
                                                CHECKER_ANCHOR_SHA256,
                                                output / "receipt-recheck")
        final_receipt = output / "receipt.json"
        os.link(receipt, final_receipt)
        result = {"status": "SELECTIVE_LOCAL_VERIFIED",
                  "scope": "fixed Rocq 9.2 Sets two theorems and three clients",
                  "generation": str(generation),
                  "generation_id": independently_checked["generation_id"],
                  "foundation_anchor_sha256": FOUNDATION_ANCHOR_SHA256,
                  "checker_anchor_sha256": CHECKER_ANCHOR_SHA256,
                  "receipt": str(final_receipt), "receipt_sha256": digest(final_receipt),
                  "unverified": independently_checked["unverified"]}
    except Exception as error:
        result = {"status": "REJECTED", "reason": f"{type(error).__name__}:{error}",
                  "scope": "fixed Rocq 9.2 Sets two theorems and three clients"}
    (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    return result
