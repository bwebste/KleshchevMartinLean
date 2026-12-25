/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicAction.Unfiltered
import LieLean.GroupTheory.Coxeter.Hecke.Presentation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The Iwahori–Hecke algebra of the final statement

`BrundanKleshchev.IwahoriHecke k q d` is the Iwahori–Hecke algebra `H_d(q)` of the symmetric group
`S_d`, with generators `T_1, …, T_{d-1}` and relations `(T_r - q)(T_r + 1) = 0`,
`T_r T_{r+1} T_r = T_{r+1} T_r T_{r+1}` and `T_r T_s = T_s T_r` for `|r - s| > 1`.  It is LieLean's
algebra presented by these relations for the Coxeter matrix of type `A_{d-1}` (Mathlib's
`CoxeterMatrix.A (d - 1)`, indexed by `Fin (d - 1)`; the generator `i` is `T_{i+1}`).  For `d = 0`
and `d = 1` there are no generators and the algebra is `k`.

Together with `BrundanKleshchev.Quiver` (BK's quiver and `R^{Λ₀}_d`), this is everything the final
statements add to Mathlib, LieLean and categorification-lean.
-/

namespace BrundanKleshchev

/-- The Iwahori–Hecke algebra `H_d(q)` of the symmetric group `S_d`, normalized by
`(T_r - q)(T_r + 1) = 0`: LieLean's Hecke algebra of the Coxeter matrix of type `A_{d-1}`,
presented by generators and relations. -/
abbrev IwahoriHecke (k : Type*) [CommRing k] (q : k) (d : ℕ) : Type _ :=
  (CoxeterMatrix.A (d - 1)).HeckeAlgebra q

end BrundanKleshchev
