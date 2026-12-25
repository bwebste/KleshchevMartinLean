/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.GradedComparison
import KleshchevMartin.Crystal.Properties
import KleshchevMartin.Theorem.SelfExtension
import Categorification.Algebra.Graded.Simple
import Categorification.KLR.CyclotomicGrading
import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Graded Theorem A (`thm:main`) from the ungraded splitting theorem -/

open Categorification Categorification.KLR Categorification.Graded
open KleshchevMartin.AffineA (RD cyc)

namespace KleshchevMartin
noncomputable section

universe v

/-- Paper thm:main (Theorem A), ungraded, universally quantified. -/
def TheoremAStmt : Prop :=
  ∀ {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
    {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
    {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
    {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
    (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
    [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]
    (_hκ : ∀ i, κ i ≤ 1) (_H : CrystalProperties κ Q hQ hlead hdeg hQlin) (_E : SelfExtension f g),
    letI := Module.restrictScalars k (CycKLR k Q (cyc k κ) β) D
    letI := Module.restrictScalars k (CycKLR k Q (cyc k κ) β) X
    FiniteDimensional k D → FiniteDimensional k X →
    ∃ s : D →ₗ[CycKLR k Q (cyc k κ) β] X, g.comp s = LinearMap.id

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
    {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
    {β : Multiset (Fin (n + 3))}
    {hQ : KLRSymm Q}
    {hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c}
    {hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j)}
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

open MvPolynomial in
/-- Standard grading for thm:main (KL I, arXiv:0803.4121v2, §2.1).
The unit factors in the difference powers have degree zero. -/
def AffineA.gradingDatum : GradingDatum Q where
  degX _ := 2
  degΨ i j := -cartan (SimpleGraph.cycleGraph (n + 3)) i j
  degΨ_self i := by rw [cartan_self]
  isWeightedHomogeneous i j hij := by
    obtain ⟨c, _, hc⟩ := hQlin i j hij
    rw [hc, cartan_symm _ j i]
    have hx : (X 0 - X 1 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous ![(2 : ℤ), 2] 2 :=
      (isWeightedHomogeneous_X k ![(2 : ℤ), 2] 0).sub (isWeightedHomogeneous_X k _ 1)
    have hn := (QuantumGroup.CartanDatum.ofGraph (SimpleGraph.cycleGraph (n + 3))).dot_nonpos i j hij
    change cartan (SimpleGraph.cycleGraph (n + 3)) i j ≤ 0 at hn
    have hp := (isWeightedHomogeneous_C ![(2 : ℤ), 2] c).mul
      (hx.pow (-cartan (SimpleGraph.cycleGraph (n + 3)) i j).toNat)
    rw [zero_add, nsmul_eq_mul, Int.toNat_of_nonneg (neg_nonneg.mpr hn), mul_two] at hp
    exact hp

variable {hQlin}

local notation "B" => CycKLR k Q (fun i => Polynomial.X ^ κ i)
local notation "𝒜" => CycKLR.grade (AffineA.gradingDatum hQlin) κ β

/-- Paper thm:main (Theorem A). Every graded self-extension by a shift splits
in degree zero. We use the finite-dimensional form of Khovanov–Lauda I
(arXiv:0803.4121v2, Proposition 2.12) on the cyclotomic quotient. -/
theorem graded_theoremA (hA : TheoremAStmt.{v}) (hκ : ∀ i, κ i ≤ 1) (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (D : GFin 𝒜) (hD : IsGradedSimple 𝒜 D.grading) :
    ∀ (d : ℤ) (Y : GFin 𝒜) (T : (D.shift d).ShortExact Y D),
      ∃ s : D.carrier →ₗ[B β] Y.carrier, PreservesGrading D.grading Y.grading s ∧
        T.g.comp s = LinearMap.id := by
  have : Module.Finite k (B β) := CycKLR.module_finite (by
    intro i j hij
    obtain ⟨c, hc, he⟩ := hlead i j hij
    rw [he]
    exact hc.map Polynomial.C) (AffineA.cyc_monic k κ)
  apply (split_iff_graded D D).mp
  intro X _ _ f g hf hg he
  have hs : IsSimpleModule (B β) D.carrier := hD.isSimpleModule
  have : Module.Finite (B β) D.carrier := Module.Finite.of_restrictScalars_finite k _ _
  have : Module.Finite (B β) X := Module.Finite.of_exact he hg
  have E : SelfExtension f g := ⟨hf, hg, (LinearMap.exact_iff.mp he).symm⟩
  have fd (M : Type v) [AddCommGroup M] [Module (B β) M] [Module.Finite (B β) M] :
      letI := Module.restrictScalars k (B β) M
      FiniteDimensional k M := by
    let := Module.restrictScalars k (B β) M
    let := IsScalarTower.restrictScalars k (B β) M
    exact Module.Finite.trans (B β) M
  exact @hA n k _ κ Q β (ModuleCat.of (B β) D.carrier) (ModuleCat.of (B β) X)
    f g hQ hlead hdeg hQlin hs hκ H E (fd D.carrier) (fd X)

end
end KleshchevMartin
