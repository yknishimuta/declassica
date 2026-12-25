# Third-party notices

First-party files are licensed under MIT. See [LICENSE](../../LICENSE) and the
[license ledger](../../license-ledger.csv) for distribution status and upstream
notices.

Fixed input archives, Rocq and its plugins, installed libraries, and compiled
objects are acquired separately. The companion archive includes a
reviewed copy of the LGPL-2.1-only Stdlib `Powerset_Classical_facts.v` source
and its license notice; the installed Stdlib and generated `.vo` files remain
external. The release data ledger records each bundled fixed input and hash. The source registry lists exact upstream
revisions, archive digests, and notice locations. Source regeneration works
with upstream files, including the DecBool mutation materialized from Stdlib
and the Topology target. Preserve upstream notices and follow their license
terms when distributing those sources or derivatives.

The bundled examples are first-party clients and test inputs. Library names
and import statements identify their upstream dependencies.

## Downstream example inputs

| Upstream input | Fixed revision | Notice checked in the source archive |
| --- | --- | --- |
| Topology and Zorn's Lemma | `1e898b95f68f9ce75bf44faa8446992b03c84052` | LGPL-2.1-or-later, © 2011–present Daniel Schepler |
| ExtLib | `dd32f1c56f41d699ed2ffd4193a876c87fc44926` | BSD-2-Clause, © 2013 Gregory M. Malecha |

The reproduction script verifies the upstream notice and copies it unchanged
to the local output directory. Downloaded archives, upstream Rocq sources,
generated variants, diffs containing upstream material, and compiled objects
are local outputs. Follow the respective upstream terms when sharing those
materials. The examples' clients, runner, and documentation are first-party MIT
material, copyright (c) 2026 Yuki Nishimuta. See the pinned notices in the
[license ledger](../../license-ledger.csv).
