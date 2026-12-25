/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.NeighbourProof
import KleshchevMartin.Theorem.Presentation
import KleshchevMartin.Bubbles.NewDots

/-! # The neighbouring colour in `prop:neighbour`

We combine `cor:new-dots` with the common block presentation of extremal
divided induction to bound the original series and identify it with the
series at the neighbouring colour after induction. -/

open Categorification Categorification.KLR Polynomial

namespace KleshchevMartin
noncomputable section

open CategoryTheory Crystal KleshchevMartin.DividedPowers
open AffineA (RD wt cyc cyc_eq)
open CategoryTheory.Limits
open scoped ZeroObject

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}

variable  {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
variable [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]

/-- Paper prop:neighbour, ungraded. Apply dividedF at q to both zero-extended
maps and represent the resulting sequence in one block with simple ends.
The series at j uses the transported maps and the same identification at both ends. -/
theorem neighbour (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (i j : I) (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hi : blockSeries hQ hQlin E i ≠ 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (hj : eps RD (wt κ) j D = 0) :
    let q := phi RD (wt κ) j D
    (∀ r : ℕ, q < r → blockSeries hQ hQlin E i r = 0) ∧
    representedExtension (dividedF Q (cyc k κ) RD (wt κ) j q.toNat) f g
      (fun _ _ _ h _ _ E' => by
        letI := h
        exact blockSeries hQ hQlin E' j = blockSeries hQ hQlin E i) :=
  neighbour_of hQ hlead hdeg hQlin (fun E' j' _ => inductionPresentation_of H E' j') H E i j hz hi hadj hj
    (newDots hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg j X)

end
end KleshchevMartin
