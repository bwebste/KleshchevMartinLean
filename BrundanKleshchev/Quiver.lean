/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Cyclotomic

/-!
# The KLR data of Brundan–Kleshchev's quiver `Γ_e`, `e ≥ 2`, at level one

BK09 (arXiv:0808.2032v4), §1: for `e ≥ 2`, `Γ_e` is the quiver with vertex set `I = ℤ/eℤ` and an
arrow `i → i + 1` for each `i`.  For `e ≥ 3` this is an oriented `e`-cycle; for `e = 2` it has two
arrows `0 ⇄ 1`.  We write `e = m + 2` and `I = Fin (m + 2)`, whose addition is modulo `e`.

`Quiver.Q` is the KLR polynomial of `Γ_e` in BK's sign convention: in categorification-lean's
variables (`X 0` is the dot on the left strand, `X 1` the dot on the right strand),

  `Q i i = 0`,  `Q i j = (X 0 - X 1) ^ #(i → j) * (X 1 - X 0) ^ #(j → i)`  for `i ≠ j`,

where `#(i → j)` is `1` if `j = i + 1` and `0` otherwise.  So `Q i j` is `X 0 - X 1` if
`i → j` only, `X 1 - X 0` if `j → i` only, `-(X 0 - X 1) ^ 2` if `i ⇄ j` (only for `e = 2`), and
`1` if `i` and `j` are not joined.  Categorification-lean's relations
(`Categorification.KLR.KLRAlgebra.Rel`) with this `Q` become BK09's relations (1.6)–(1.15) under
`y_r = -x_r` (BK's `y_r` is the dot that categorification-lean calls `x`, with the opposite sign).

`Quiver.a` gives the cyclotomic polynomials of the fundamental weight `Λ₀`: `a 0 = X`, `a i = 1`
for `i ≠ 0`.  So `CycKLR k (Quiver.Q k) (Quiver.a k) ν` is BK's `R^{Λ₀}_α`, `α = ν`.
-/

open Categorification.KLR Polynomial

noncomputable section

namespace BrundanKleshchev.Quiver

variable {m : ℕ} (k : Type*) [CommRing k]

/-- The number of arrows `i → j` of `Γ_e` (`e = m + 2`): `1` if `j = i + 1`, else `0`. -/
def arrows (i j : Fin (m + 2)) : ℕ := if j = i + 1 then 1 else 0

/-- BK's KLR polynomials for `Γ_e`, `e = m + 2`, in categorification-lean's variables. -/
def Q (i j : Fin (m + 2)) : MvPolynomial (Fin 2) k :=
  if i = j then 0 else
    (MvPolynomial.X 0 - MvPolynomial.X 1) ^ arrows i j *
      (MvPolynomial.X 1 - MvPolynomial.X 0) ^ arrows j i

/-- The cyclotomic polynomials of `Λ₀`: `a 0 = X`, `a i = 1` for `i ≠ 0`. -/
def a (i : Fin (m + 2)) : k[X] := X ^ (if i = 0 then 1 else 0)

end BrundanKleshchev.Quiver

namespace BrundanKleshchev

/-- The level-one cyclotomic KLR algebra `R^{Λ₀}_d = ⊕_{|ν| = d} R^{Λ₀}(ν)` of BK's quiver `Γ_e`,
`e = m + 2 ≥ 2`, as the product of the blocks `R^{Λ₀}(ν)` over the multisets `ν` of `d` residues. -/
abbrev CycKLRΛ₀ (m : ℕ) (k : Type*) [Field k] (d : ℕ) : Type _ :=
  Π ν : Sym (Fin (m + 2)) d,
    CycKLR k (Quiver.Q (m := m) k) (Quiver.a (m := m) k) (ν : Multiset (Fin (m + 2)))

end BrundanKleshchev
