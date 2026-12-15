# Install and reproduce

Use Python 3.11 or later, a fresh virtual environment, and the selected snapshot
checkout. The wheel carries Python code. Case contracts and fixed-input metadata come from the companion source archive. Run from that directory or
pass `--repository` to each command.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install /path/to/declassicalizer-0.2.0a1-py3-none-any.whl
.venv/bin/declassicalizer --help
```

The native profile uses Rocq and Corelib 9.3.0, Stdlib 9.2.0, OCaml 5.2.1 and
Dune 3.24.2. Choose an existing or dedicated opam switch with those versions and
write its lock locally. The procedure observes package versions and hashes
executable, library and plugin artifacts. Shell switch selection and installed
packages remain under the user's control.

```sh
.venv/bin/python -m declassicalizer.toolchain_lock \
  --recipe toolchains/rocq93-release.recipe.json --switch /path/to/native-switch \
  --output toolchains/native-dev.lock.json --manifest native-installation.json
```

For a compatible Rocq 9.2 evaluation, select a separate switch with
`toolchains/rocq92-compat.recipe.json`. Use `--hb` when attesting its HB and Elpi
extension and use `--toolchain-lock` with commands that expose toolchain selection.
A lock describes the particular installation that was hashed. The research
repository's historical `.rocq92-switch` is quarantined.

Download the release inputs by fixed upstream commit. The Topology release
download has all twenty used members byte-identical to the original fixture.
The CLI checks the archive digest and each used Topology member.

```sh
curl -fL https://codeload.github.com/rocq-prover/stdlib/tar.gz/8dd155bc10529814202f8f4c643e5ae6c2c88fa6 -o stdlib.tar.gz
curl -fL https://codeload.github.com/rocq-community/topology/tar.gz/1e898b95f68f9ce75bf44faa8446992b03c84052 -o topology.tar.gz

.venv/bin/declassicalizer corpus --source stdlib --archive stdlib.tar.gz --prepare-decbool
.venv/bin/declassicalizer run --case stdlib-decbool-redundant-em --strategy redundant-em --output runs/decbool
.venv/bin/declassicalizer run --case auto-mixed-project --strategy auto --output runs/mixed
.venv/bin/declassicalizer topology --archive topology.tar.gz --output runs/topology
.venv/bin/declassicalizer receipt runs/topology/current/receipt.json
```

Use an unused output directory. Output placement, compiler inputs, and
pre-existing artifact paths are checked before writing. Optional macOS worker
isolation is available with `DECLASSICALIZER_WRITE_SANDBOX=darwin` on hosts
where `sandbox-exec` can run. In a container, mount the toolchain and input
archive read-only and supply a separate writable run volume. Application path
checks alone cannot constrain side effects of arbitrary Rocq plugins.
