<!-- SPDX-FileCopyrightText: Copyright (c) 2026 Yuki Nishimuta
     SPDX-License-Identifier: MIT -->

# Topology — subsets of the positive natural numbers

[ConstructiveTopologyClient.v](ConstructiveTopologyClient.v) uses
`cantor_diag2_ens` to rule out an enumeration of every subset of the
positive natural numbers. The second theorem uses that result to rule out
a lossless encoding of those subsets by natural numbers. The third uses
`cardinals_unbounded_ens` to rule out a bijection from the subsets to the
positive natural numbers.

| Client theorem | Original Topology | Generated Topology |
| --- | --- | --- |
| `positive_subsets_not_enumerable` | `Classical_Prop.classic` | Closed under the global context |
| `no_lossless_powerset_codec` | `Classical_Prop.classic` | Closed under the global context |
| `no_bijection_from_positive_subsets` | `Classical_Prop.classic`, `Description.constructive_definite_description` | Closed under the global context |

Run [the reproduction command](../README.md#reproduction) with `topology`.
It calls the native Topology acceptance path, which applies R7 and R8,
preserves public universe constraints, and issues a receipt for the
generated target. The original-target build reuses the nineteen
source-identical dependencies from that run. The two client builds each
load their own `Diagonalization.vo`. Their source pair and unified diff are
under the run's `sources/` directory.

The fixed input is Topology revision
`1e898b95f68f9ce75bf44faa8446992b03c84052`. Its terms and copyright are
listed in the [third-party notices](../../docs/release/third-party.md#downstream-example-inputs).
