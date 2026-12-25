/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.Conditional
import KleshchevMartin.Theorem.GradedConditional
import KleshchevMartin.Crystal.H1
import KleshchevMartin.Crystal.H2
import KleshchevMartin.Crystal.Heads
import KleshchevMartin.Crystal.H4

/-! # Theorem A (`thm:main`) for cyclotomic KLR algebras

`crystalProperties` proves the crystal properties H1–H4 (`h1_of`, `h2_of`, `h3_of`, `h4_of`) for every `Q`
satisfying the standing conditions. Applying it to `theoremA` and `theoremA_graded` gives the paper's
Theorem A (`thm:main`), ungraded and graded, with no assumption beyond those conditions. -/

open Categorification Categorification.KLR Categorification.Graded Polynomial

namespace KleshchevMartin
noncomputable section

open AffineA (RD wt cyc)

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

/-- The crystal properties at `Λ = ∑ κᵢ ϖᵢ` used in `thm:crystal`, `prop:splitting` and `eq:stembridge`.
H1–H3 correspond to Brundan–Davidson (arXiv:1603.08938v2, Theorem 4.31).
H4 is the adjacent-colour bound from Stembridge (Trans. AMS 2003, (P3)–(P4)). -/
theorem crystalProperties : CrystalProperties κ Q hQ hlead hdeg hQlin where
  h1 := h1_of (Q := Q) (hQ := hQ) (hlead := hlead) (hdeg := hdeg) (hQlin := hQlin)
  h2 := h2_of hQ hlead hdeg hQlin
  h3 := h3_of (hQ := hQ) (hlead := hlead) (hQlin := hQlin)
  h4 := h4_of hQ hlead hdeg hQlin

local notation "B" => CycKLR k Q (cyc k κ)

include hQ hlead hdeg hQlin in
/-- Paper `thm:main` (Theorem A), ungraded.  Let `Λ = ∑ κᵢ ϖᵢ` with every `κᵢ ≤ 1`.  Then a
finite-dimensional simple `R^Λ(β)`-module has no nonsplit finite-dimensional self-extension. -/
theorem theoremA_multiplicityFree (hκ : ∀ i, κ i ≤ 1) {β : Multiset I}
    {D X : ModuleCat.{v} (B β)} {f : D →ₗ[B β] X} {g : X →ₗ[B β] D} [IsSimpleModule (B β) D]
    (E : SelfExtension f g) :
    letI := Module.restrictScalars k (B β) D
    letI := Module.restrictScalars k (B β) X
    FiniteDimensional k D → FiniteDimensional k X →
    ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id :=
  theoremA hQ hlead hdeg hQlin hκ (crystalProperties hQ hlead hdeg hQlin) E

include hQ hlead hdeg hQlin in
/-- Paper `thm:main` (Theorem A), graded.  Let `Λ = ∑ κᵢ ϖᵢ` with every `κᵢ ≤ 1`.  Then a
finite-dimensional graded simple `R^Λ(β)`-module has no nonsplit graded self-extension, for any
shift. -/
theorem theoremA_graded_multiplicityFree (hκ : ∀ i, κ i ≤ 1) {β : Multiset I}
    (D : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) κ β))
    (hD : IsGradedSimple (CycKLR.grade (AffineA.gradingDatum hQlin) κ β) D.grading) :
    ∀ (d : ℤ) (Y : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) κ β))
      (T : (D.shift d).ShortExact Y D),
      ∃ s : D.carrier →ₗ[CycKLR k Q (fun i => Polynomial.X ^ κ i) β] Y.carrier,
        PreservesGrading D.grading Y.grading s ∧ T.g.comp s = LinearMap.id :=
  theoremA_graded hκ (crystalProperties hQ hlead hdeg hQlin) D hD

/-- The weight `ϖ₀` has multiplicities at most one. -/
private lemma n_le_one (i : I) : AffineA.n i ≤ 1 := by
  unfold AffineA.n
  split <;> omega

local notation "B₀" => CycKLR k Q (AffineA.a k)

include hQ hlead hdeg hQlin in
/-- Paper thm:main (Theorem A) for `Λ = ϖ₀`, ungraded: a finite-dimensional simple
`R^{Λ₀}(β)`-module has no nonsplit finite-dimensional self-extension. -/
theorem theoremA_unconditional {β : Multiset I} {D X : ModuleCat.{v} (B₀ β)}
    {f : D →ₗ[B₀ β] X} {g : X →ₗ[B₀ β] D} [IsSimpleModule (B₀ β) D]
    (E : SelfExtension f g) :
    letI := Module.restrictScalars k (B₀ β) D
    letI := Module.restrictScalars k (B₀ β) X
    FiniteDimensional k D → FiniteDimensional k X →
    ∃ s : D →ₗ[B₀ β] X, g.comp s = LinearMap.id :=
  @theoremA_multiplicityFree n k _ AffineA.n Q hQ hlead hdeg hQlin n_le_one β D X f g
    (inferInstanceAs (IsSimpleModule (B₀ β) D)) E

include hQ hlead hdeg hQlin in
/-- Paper thm:main (Theorem A) for `Λ = ϖ₀`, graded: a finite-dimensional graded simple
`R^{Λ₀}(β)`-module has no nonsplit graded self-extension, for any shift. -/
theorem theoremA_graded_unconditional {β : Multiset I}
    (D : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) AffineA.n β))
    (hD : IsGradedSimple (CycKLR.grade (AffineA.gradingDatum hQlin) AffineA.n β) D.grading) :
    ∀ (d : ℤ) (Y : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) AffineA.n β))
      (T : (D.shift d).ShortExact Y D),
      ∃ s : D.carrier →ₗ[CycKLR k Q (fun i => Polynomial.X ^ AffineA.n i) β] Y.carrier,
        PreservesGrading D.grading Y.grading s ∧ T.g.comp s = LinearMap.id :=
  theoremA_graded_multiplicityFree hQ hlead hdeg hQlin n_le_one D hD

end
end KleshchevMartin
