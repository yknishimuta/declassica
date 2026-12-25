# Logical foundations

The native transformation goal is to replace a classical proof with a
constructive proof of the **same Rocq proposition**. Preserving the statement
also requires its full type, parameters, universe constraints, and public
interface. A candidate is accepted only after Rocq checks its generated
proof and the transitive assumption audit meets the selected profile.

A classical theorem may be constructively provable even when its original
proof uses classical axioms. Equally, a finite search that finds no proof
does not show that the proposition is unprovable. Declassica records these
outcomes separately. Its strict native profile does not permit introducing
excluded middle, double-negation elimination, choice, or a new stability
assumption to make a candidate pass.

Negative translation and related object-logic translations can alter the
proposition being proved. They are distinct from this native
statement-preserving contract and are not evidence that the original public
theorem was regenerated under the same name and type.

Finite-set results in the research tree are relative to their hypotheses:
finite membership witnesses can support an equality disjunction, and
membership in a finite subset can be decided in `Prop` when a containing
finite set and its membership witness are supplied. Cardinality comparisons
can use inclusion or finite-list coverage. These checked local lemmas do not
give a general equality decision procedure for arbitrary types, nor do they
establish the constructivity or non-derivability of every theorem using
finite sets. A logical reduction from `Add_preserves_Finite` to general
equality decidability remains subject to a separate metatheoretic audit.

Related work includes [Cauderlier's proof-term rewriting](https://who.rocq.inria.fr/Raphael.Cauderlier/constructivization.pdf),
[Gilbert's automated constructivization](https://doi.org/10.1007/978-3-662-54458-7_28),
and [Ebner's Herbrand constructivization](https://doi.org/10.1007/978-3-030-29026-9_20).
These references describe related approaches; the supported Declassica scope
is limited to the checked cases in the [release scope](scope.md).
