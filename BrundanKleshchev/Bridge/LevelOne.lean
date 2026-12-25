/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Bridge.AffineA

/-!
# The level-one algebra in `KleshchevMartin`'s convention

`KleshchevMartin` states its Theorem A for the cyclotomic KLR algebra of type `A^{(1)}_{e-1}`,
`e = m + 3 ≥ 3`, with the KLR data `AffineA.Q` (edges oriented by the linear order on `Fin (m + 3)`).
`CycKLRLevelOne` is the level-one algebra `⊕_ν R^{Λ₀}(ν)` in that convention.  It is not used by the
final theorems, whose algebra is `CycKLRΛ₀` (BK's orientation, `e = m + 2 ≥ 2`); it is kept for a
later bridge to `KleshchevMartin` (`Bridge/Conventions.lean`, `Bridge/Dimension.lean`).
-/

open Categorification.KLR

namespace BrundanKleshchev

/-- The level-one cyclotomic KLR algebra `R^{Λ₀}_d = ⊕_{|ν| = d} R^{Λ₀}(ν)` of type
`A^{(1)}_{e-1}`, `e = m + 3`, as the product of the blocks `R^{Λ₀}(ν)` over the multisets `ν` of
`d` residues. -/
abbrev CycKLRLevelOne (m : ℕ) (k : Type*) [Field k] (d : ℕ) : Type _ :=
  Π ν : Sym (Fin (m + 3)) d,
    CycKLR k (AffineA.Q (m := m) k) (AffineA.a (m := m) k) (ν : Multiset (Fin (m + 3)))

end BrundanKleshchev
