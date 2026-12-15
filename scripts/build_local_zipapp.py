"""Build a self-contained CLI archive using only Python's standard library."""
from __future__ import annotations

import argparse
import zipfile
from pathlib import Path


def build(output: Path) -> None:
    source = Path(__file__).resolve().parents[1] / "src"
    files = {"__main__.py": b"from declassicalizer.cli import main\nraise SystemExit(main())\n"}
    for path in sorted((source / "declassicalizer").rglob("*.py")):
        files[path.relative_to(source).as_posix()] = path.read_bytes()
    with output.open("xb") as stream:
        stream.write(b"#!/usr/bin/env python3\n")
        with zipfile.ZipFile(stream, "w") as archive:
            for filename, data in files.items():
                info = zipfile.ZipInfo(filename)
                archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
    output.chmod(0o755)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    build(parser.parse_args().output)
