# Declassicalizer

Declassicalizer is a research prototype for transforming Rocq proofs while preserving
their statements and public interfaces. It builds generated source in a separate run
directory and checks contracts, assumptions, clients and loaded objects. This release is `v0.2.0-alpha.1`.

| Workflow | Scope |
| --- | --- |
| Same-statement constructivization | The DecBool artificial EM mutation, the mixed-strategy fixture, and the natural Topology `Diagonalization.v` case. |
| Constructive regeneration | Held-out stdpp and the fixed MathComp boot package are preservation cases. |

Typed proof-term transformation and CLL/ILL translation are future research and development areas.

The highest obstruction evidence level currently available is `BRIDGE_CHECKED`.
Native nonderivability and production infeasibility decisions remain research work.

Install with Python 3.11 or later in a virtual environment. The Python runtime has
no third-party dependencies. Prepare the toolchain lock and fixed sources using
the installation guide, then run a case in an unused output directory.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install .
.venv/bin/declassicalizer --help
.venv/bin/declassicalizer corpus --source stdlib --archive /path/to/stdlib.tar.gz --prepare-decbool
.venv/bin/declassicalizer run --case stdlib-decbool-redundant-em --strategy redundant-em --output runs/decbool
.venv/bin/declassicalizer receipt runs/decbool/publication/current/receipt.json
```

See the [downstream proof examples](examples/) for Topology and ExtLib clients,
assumption comparisons, and reproduction from fixed upstream revisions.

First-party code and documentation are distributed under the [MIT License](LICENSE).

[Installation and reproduction](docs/release/install.md) ·
[Capabilities and limitations](docs/release/scope.md) ·
[Third-party notices](docs/release/third-party.md) ·
[Contributing](CONTRIBUTING.md)

