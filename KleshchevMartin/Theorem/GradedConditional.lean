/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.Conditional
import KleshchevMartin.Theorem.Graded

/-! # Graded Theorem A (`thm:main`) under H1–H4

Applying `graded_theoremA` to `theoremA` gives a degree-zero section for every shift. -/

open Categorification Categorification.KLR Categorification.Graded
open KleshchevMartin.AffineA (RD cyc)

namespace KleshchevMartin
noncomputable section

universe v

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
    {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
    {β : Multiset (Fin (n + 3))}
    {hQ : KLRSymm Q}
    {hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c}
    {hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j)}
    {hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat}

local notation "B" => CycKLR k Q (fun i => Polynomial.X ^ κ i)
local notation "𝒜" => CycKLR.grade (AffineA.gradingDatum hQlin) κ β

/-- Paper `thm:main` (Theorem A), graded form. For `Λ = ∑ κᵢ ϖᵢ` with every `κᵢ ≤ 1`, a finite-dimensional
graded simple module of `R^Λ(β)` has no nonsplit graded self-extension, for any shift. -/
theorem theoremA_graded (hκ : ∀ i, κ i ≤ 1) (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (D : GFin 𝒜) (hD : IsGradedSimple 𝒜 D.grading) :
    ∀ (d : ℤ) (Y : GFin 𝒜) (T : (D.shift d).ShortExact Y D),
      ∃ s : D.carrier →ₗ[B β] Y.carrier, PreservesGrading D.grading Y.grading s ∧
        T.g.comp s = LinearMap.id :=
  graded_theoremA (@theoremA) hκ H D hD

end
end KleshchevMartin
