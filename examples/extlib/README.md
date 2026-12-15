<!-- SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
     SPDX-License-Identifier: MIT -->

# ExtLib — chaining finite-number comparisons

[ConstructiveFinClient.v](ConstructiveFinClient.v) proves that two
successful Boolean comparisons of successors imply equality of the first
and last successors. It uses `RelDec_Correct_fin_eq` twice to turn Boolean
results into equalities, then uses equality transitivity.

| Client theorem | Original ExtLib | Generated ExtLib |
| --- | --- | --- |
| `successor_comparisons_chain` | `Eqdep.Eq_rect_eq.eq_rect_eq` | Closed under the global context |

Run [the reproduction command](../README.md#reproduction) with `extlib`.
It uses R6 to rebuild the equality-correctness proof in `Data/Fin.v` by
structural reasoning. It compiles the six-file ExtLib dependency closure
from source in each environment and checks both clients. This reproduction
issues a downstream comparison, with the full-package receipt kept as
historical evidence. The `Fin.v` source pair and unified diff appear in the
run's `sources/` directory.

The fixed input is ExtLib v0.13.2, revision
`dd32f1c56f41d699ed2ffd4193a876c87fc44926`. Its terms and copyright are
listed in the [third-party notices](../../docs/release/third-party.md#downstream-example-inputs).
