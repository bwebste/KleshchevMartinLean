/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.Properties
import KleshchevMartin.Theorem.SelfExtension
import KleshchevMartin.Bubbles.DotSeries
import KleshchevMartin.Theorem.Splitting
import KleshchevMartin.Theorem.SplittingInputs
import KleshchevMartin.Crystal.EFMultiplicity
import KleshchevMartin.Theorem.Presentation
import KleshchevMartin.Theorem.Induction
import KleshchevMartin.Theorem.Neighbour

/-! # Splitting indices and Theorem A

We prove `prop:splitting` using `efSemisimple`, `seriesRestriction` and `dividedEExact`.
It implies uniqueness of the splitting index (`cor:unique-splitting`). Together with
`prop:neighbour` and the block presentation of divided restriction, it gives the
ungraded form of `thm:main` under the crystal properties H1–H4. -/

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
/-- Paper prop:splitting, ungraded. At an active i, splitting means a section
of the projection in a common block presentation of the sequence obtained by
applying dividedE at εᵢ D to both zero-extended maps. -/
theorem splitting (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (ns : ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id)
    (i : I) (hi : splittingIndex f g i) :
    (∀ l, l ≠ i → blockSeries hQ hQlin E l = 0) ∧
    blockSeries hQ hQlin E i ≠ 0 ∧ 0 < phi RD (wt κ) i D :=
  splitting_of hQ hlead hdeg hQlin H E ns i hi (efSemisimple Q hQ hlead hdeg hQlin)
    (seriesRestriction hQ hQlin) (dividedEExact (Q := Q))

/-- Paper cor:unique-splitting. Each candidate must be active and have a section
after dividedE at its ε in the common block presentation of the mapped sequence. -/
theorem unique_splitting (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (ns : ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id)
    (i j : I) (hi : splittingIndex f g i) (hj : splittingIndex f g j) : i = j :=
  unique_splitting_of (@splitting) H E ns i j hi hj

/-- Paper thm:main (Theorem A), ungraded. The section is a block-linear map
for the original projection, with finite dimensions taken by restriction to k. -/
theorem theoremA (hκ : ∀ i, κ i ≤ 1) (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g) :
    letI := Module.restrictScalars k (B β) D
    letI := Module.restrictScalars k (B β) X
    FiniteDimensional k D → FiniteDimensional k X →
    ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id :=
  theoremA_of hκ (@splitting) (@neighbour) (restrictionPresentation_of H) H E

end
end KleshchevMartin
