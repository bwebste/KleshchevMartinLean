/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.BubbleAction
import KleshchevMartin.Bubbles.SlideAction

/-!
# Bubble slides for the cyclotomic Rouquier family

Specialization of `SlideAction` to the cyclotomic family, in the setting of `lem:bubble`
(`bubble`): `Q_{jl} = c (u - v)^{-a_{jl}}` with `c` a unit, a simply laced Cartan
datum, and `a_i = y^{n_i}`.

* `hhom_of_lin`: weighted homogeneity of `Q_{ij}` (the hypothesis `hhom` of
  `cyclotomicPresCL`), from `hsl` and `hQlin`.
* `cyc_hrel`: the relations of the normalized Cautis–Lauda presentation `CLQ.pres` act on the
  cyclotomic family (Ellis's `RouqFamily.presCL_rel`; Brundan, arXiv:1501.00350v1, Main Theorem).
* `cycBubAt` evaluates `cycBubble` at an object of the cyclotomic family.
* `tau_cyc_zero`, `tau_cyc_one`: the coefficients `τ_a` (`tauAt`) of `SlideAction.slide_cw_ne_app`;
  `τ_0 = 1`, `τ_1 = -x` if `a_{ij} = -1`, and all other `τ_a = 0`.
* `cyc_slide_cw_same`, `cyc_slide_cw_ne_zero`, `cyc_slide_cw_ne_one_zero`,
  `cyc_slide_cw_ne_one_succ`: both slides for `cycBubble`, in coefficient form.  In generating
  series with `c(t) = Σ b_d t^d`: `E_i(c(t)) = c'(t)(1 - x t)^2` for `i = j`, and
  `c'(t) = (1 - x t)^{-a_{ij}} E_j(c(t))` for `i ≠ j` (Khovanov–Lauda III, arXiv:0807.3250v1,
  Props. 3.3–3.4, as `CLQ.prop34_cw_same_all`, `CLQ.slidesQ`).
-/

open Categorification Categorification.KLR Categorification.KLR.CyclotomicAction CategoryTheory
open Categorification.KL3.Diagram QuantumGroup UDot StringDiagrams Bicategory
open Categorification.TwoRep Categorification.Diagrams.BicatInterp

namespace KleshchevMartin

universe u v w u₁

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

section Hom

variable
  (hsl : ∀ j l, j ≠ l → RD.pair (RD.iY j) (RD.iX l) = 0 ∨ RD.pair (RD.iY j) (RD.iX l) = -1)
  (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
    Q j l = MvPolynomial.C c *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

omit [DecidableEq I] in
include hsl hQlin in
/-- **Weighted homogeneity of `Q_{ij}`** (the hypothesis `hhom` of `cyclotomicPresCL`): `Q_{ij}` is
homogeneous of degree `-2 (i · j)` for the weights `i · i`, `j · j`, when `Q_{ij} = c (u - v)^{-a_{ij}}`
and `a_{ij} ∈ {0, -1}`. -/
theorem hhom_of_lin : ∀ i j, i ≠ j →
    (Q i j).IsWeightedHomogeneous ![C.dot i i, C.dot j j] (-2 * C.dot i j) := by
  intro i j hij
  obtain ⟨c, -, hc⟩ := hQlin i j hij
  have hp := neg_pair_eq_dij C RD hij
  have hp' := neg_pair_eq_dij C RD hij.symm
  rcases hsl i j hij with h0 | h1
  · have hd : C.dij i j = 0 := by omega
    have hz : C.dot i j = 0 := (C.dij_eq_zero_iff hij).1 hd
    rw [hc, h0, hz]
    simpa using MvPolynomial.isWeightedHomogeneous_C _ c
  · have hd : C.dij i j = 1 := by omega
    have hnz : C.dot i j ≠ 0 := fun hz => by
      have := (C.dij_eq_zero_iff hij).2 hz
      omega
    have hd' : C.dij j i = 1 := by
      rcases hsl j i hij.symm with h0 | h1
      · exfalso
        have : C.dij j i = 0 := by omega
        exact hnz (by rw [C.symm]; exact (C.dij_eq_zero_iff hij.symm).1 this)
      · omega
    have e1 := C.dij_mul hij
    rw [hd] at e1
    have hx : (-2 * C.dot i j : ℤ) = C.dot i i := by simpa using e1.symm
    have hy : (-2 * C.dot i j : ℤ) = C.dot j j := by
      have : (C.dij j i : ℤ) * C.dot j j = -2 * C.dot j i := C.dij_mul hij.symm
      rw [hd', C.symm j i] at this
      simpa using this.symm
    rw [hc, h1]
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous
        ![C.dot i i, C.dot j j] (-2 * C.dot i j) := by
      simpa [hx] using MvPolynomial.isWeightedHomogeneous_X k ![C.dot i i, C.dot j j] 0
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous
        ![C.dot i i, C.dot j j] (-2 * C.dot i j) := by
      simpa [hy] using MvPolynomial.isWeightedHomogeneous_X k ![C.dot i i, C.dot j j] 1
    have := (MvPolynomial.isWeightedHomogeneous_C
      (![C.dot i i, C.dot j j] : Fin 2 → ℤ) c).mul (hX0.sub hX1)
    simpa using this

end Hom

section TauSums

variable {M : Type*} [AddCommGroup M] [Module k M] (g : ℕ → M) (c : kˣ) (a : ℕ)

omit [DecidableEq I] in
/-- The sum defining `τ_a` when `Q_{ij}` is the constant `c`. -/
theorem tau_sum_const [Nontrivial k] :
    ((c⁻¹ : kˣ) : k) • ∑ s ∈ (MvPolynomial.C (c : k) : MvPolynomial (Fin 2) k).support.filter
        (fun s => s 0 + a = 0), (MvPolynomial.C (c : k) : MvPolynomial (Fin 2) k).coeff s • g (s 1) =
      if a = 0 then g 0 else 0 := by
  classical
  have hs : (MvPolynomial.C (c : k) : MvPolynomial (Fin 2) k).support = {0} := by
    ext s
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, eq_comm]
  rw [hs]
  by_cases h : a = 0
  · simp [h, smul_smul, ← Units.val_mul]
  · simp [h]

omit [DecidableEq I] in
/-- The sum defining `τ_a` when `Q_{ij} = c (u - v)`. -/
theorem tau_sum_sub :
    ((c⁻¹ : kˣ) : k) • ∑ s ∈ (MvPolynomial.C (c : k) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) : MvPolynomial (Fin 2) k).support.filter
        (fun s => s 0 + a = 1),
      (MvPolynomial.C (c : k) * (MvPolynomial.X 0 - MvPolynomial.X 1) :
        MvPolynomial (Fin 2) k).coeff s • g (s 1) =
      if a = 0 then g 0 else if a = 1 then -g 1 else 0 := by
  classical
  set P : MvPolynomial (Fin 2) k :=
    MvPolynomial.C (c : k) * (MvPolynomial.X 0 - MvPolynomial.X 1) with hP
  have hne : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp at this
  have hcoef : ∀ s : Fin 2 →₀ ℕ, P.coeff s =
      if s = Finsupp.single 0 1 then (c : k) else if s = Finsupp.single 1 1 then -(c : k) else 0 := by
    intro s
    rw [hP, mul_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    by_cases h0 : s = Finsupp.single 0 1
    · subst h0
      simp [hne]
    · by_cases h1 : s = Finsupp.single 1 1
      · subst h1
        simp [hne, hne.symm]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  have hsub : P.support ⊆ {Finsupp.single 0 1, Finsupp.single 1 1} := by
    intro s hs
    rw [MvPolynomial.mem_support_iff, hcoef] at hs
    by_cases h0 : s = Finsupp.single 0 1
    · simp [h0]
    · by_cases h1 : s = Finsupp.single 1 1
      · simp [h1]
      · simp [h0, h1] at hs
  rw [Finset.sum_subset (s₁ := P.support.filter (fun s => s 0 + a = 1))
    (s₂ := ({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)).filter
      (fun s => s 0 + a = 1))
    (fun s hs => by
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hsub hs.1, hs.2⟩)
    (fun s hs hs' => by
      have : P.coeff s = 0 := by
        rw [← MvPolynomial.notMem_support_iff]
        intro hm
        exact hs' (Finset.mem_filter.2 ⟨hm, (Finset.mem_filter.1 hs).2⟩)
      rw [this, zero_smul])]
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a
    · simp [hcoef, Finset.filter_insert, Finset.filter_singleton, smul_smul,
        ← Units.val_mul]
    · simp [hcoef, hne, Finset.filter_insert, Finset.filter_singleton, smul_smul,
        ← Units.val_mul]
  · have h0 : a ≠ 0 := by omega
    have h1 : a ≠ 1 := by omega
    simp [h0, h1, Finset.filter_insert, Finset.filter_singleton]

end TauSums

section SumTau

variable {D : Type*} [Category D] [Preadditive D] {A : D} (β : ℕ) (f : ℕ → (A ⟶ A))
  (τ : ℕ → (A ⟶ A))

/-- The slide sum when `τ_0 = 1` and `τ_a = 0` for `0 < a ≤ β`. -/
theorem sum_tau_zero (h0 : τ 0 = 𝟙 A) (h : ∀ a, a ≠ 0 → a ≤ β → τ a = 0) :
    ∑ a ∈ Finset.range (β + 1), f (β - a) ≫ τ a = f β := by
  rw [Finset.sum_eq_single_of_mem 0 (by simp) (fun a ha hne => by
    rw [h a hne (by simpa [Nat.lt_succ_iff] using ha), Limits.comp_zero]), h0, Category.comp_id]
  rfl

/-- The slide sum when `τ_0 = 1`, `τ_1 = -x` and `τ_a = 0` for `2 ≤ a ≤ β + 1`. -/
theorem sum_tau_one (x : A ⟶ A) (h0 : τ 0 = 𝟙 A) (h1 : τ 1 = -x)
    (h : ∀ a, 2 ≤ a → a ≤ β + 1 → τ a = 0) :
    ∑ a ∈ Finset.range (β + 1 + 1), f (β + 1 - a) ≫ τ a = f (β + 1) - f β ≫ x := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero (fun a ha => by
      rw [h (a + 1 + 1) (by omega) (by simpa using Nat.succ_le_of_lt (Finset.mem_range.1 ha)),
        Limits.comp_zero]), h0, h1, Preadditive.comp_neg, Category.comp_id]
  simp only [zero_add, Nat.add_sub_cancel, Nat.sub_zero]
  rw [neg_add_eq_sub]

end SumTau

section Cyc

variable
  (hsl : ∀ j l, j ≠ l → RD.pair (RD.iY j) (RD.iX l) = 0 ∨ RD.pair (RD.iY j) (RD.iX l) = -1)
  (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
    Q j l = MvPolynomial.C c *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

/-- The cyclotomic Rouquier family, in the setting of `lem:bubble`. -/
noncomputable abbrev cycFam :=
  cyclotomicFamily.{u, v, w} hQ hlead ha RD Λ hΛ hdeg

include hsl hQlin in
/-- **The relations of the normalized Cautis–Lauda presentation `CLQ.pres` act on the cyclotomic
family** with the scalars of `Q` (`RouqFamily.presCL_rel`; Brundan, arXiv:1501.00350v1, Main
Theorem).  This is the hypothesis `hrel` of `SlideAction`. -/
theorem cyc_hrel :
    ∀ (r : (CLQ.pres RD k (cyclotomicScalars hQ hlead RD hdeg)).Rel) {s t : Xw}
      (hA : Cond (S := psig RD) s t
        ((CLQ.pres RD k (cyclotomicScalars hQ hlead RD hdeg)).dom r))
      (hB : Cond (S := psig RD) s t
        ((CLQ.pres RD k (cyclotomicScalars hQ hlead RD hdeg)).cod r)),
      admissibleMap ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).genImg
        (cyclotomicScalars hQ hlead RD hdeg)) hA hB
        ((CLQ.pres RD k (cyclotomicScalars hQ hlead RD hdeg)).rel r) = 0 := by
  have hhom := hhom_of_lin RD hsl hQlin
  intro r s t hA hB
  exact RouqFamily.presCL_rel _ _
    (cyclotomicFamily_brundanUpKLR hQ hlead ha RD Λ hΛ hdeg fun i j h =>
      coeff_eq_zero_of_lt_of_hom C (hhom i j h))
    (cyclotomicFamily_mixedInversion RD Λ hQ hlead ha hΛ hdeg) (fun _ => rfl)
    (kkScalars_s_eq_zero C hQ _ hhom) r hA hB

/-- The component at `V` of the natural endomorphism `cycBubble x b`, as an endomorphism of `V`. -/
noncomputable abbrev cycBubAt (x : Xw) (b : LEnd RD k (ob RD x []))
    (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj x) : V ⟶ V :=
  (cycBubble.{u, v, w} hQ hlead ha RD Λ hΛ hdeg x b).hom.app V

include hsl hQlin in
/-- For `i ≠ j`, the Cautis–Lauda polynomial of the scalars of `Q` is `Q_{ij}`. -/
theorem qCL_cyc {i j : I} (hij : i ≠ j) :
    CL.qCL (cyclotomicScalars hQ hlead RD hdeg) i j = Q i j := by
  have hhom := hhom_of_lin RD hsl hQlin
  rw [← TwoRep.brundanQ_eq_qCL _ (kkScalars_s_eq_zero C hQ _ hhom)]
  exact (eq_brundanQ C hQ _ (fun i j h p q hpq => coeff_eq_zero_of_lt_of_hom C (hhom i j h) p q hpq)
    hij).symm

/-- `t_{ij}` of the scalars of `Q` is the extremal coefficient of `Q_{ij}`. -/
theorem t_cyc {i j : I} (hij : i ≠ j) :
    (((cyclotomicScalars hQ hlead RD hdeg).t i j : kˣ) : k) = extremalCoeff C Q i j := by
  change ((if h' : i = j then 1 else (isUnit_extremalCoeff C hQ hlead RD hdeg h').unit : kˣ) : k) = _
  rw [dite_eq_right hij, IsUnit.unit_spec]

/-- The coefficient `τ_a` of `SlideAction.slide_cw_ne_app` for the cyclotomic family:
`t_ij⁻¹ Σ_{s ∈ supp qCL, s₀ + a = d_ij} c_s x^{s₁}`. -/
noncomputable abbrev tauAt (lam : Xw) (i j : I)
    (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj lam) (a : ℕ) :
    ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.obj V ⟶
      ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.obj V :=
  ((((cyclotomicScalars hQ hlead RD hdeg).t i j)⁻¹ : kˣ) : k) •
    ∑ s ∈ (CL.qCL (cyclotomicScalars hQ hlead RD hdeg) i j).support.filter
      (fun s => s 0 + a = C.dij i j),
      (CL.qCL (cyclotomicScalars hQ hlead RD hdeg) i j).coeff s •
        dotPow (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam j V (s 1)

include hsl hQlin in
/-- **`τ` for `a_{ij} = 0`**: `τ_0 = 1` and `τ_a = 0` for `a ≥ 1`. -/
theorem tau_cyc_zero [Nontrivial k] {i j : I} (hij : i ≠ j) (h0 : RD.pair (RD.iY i) (RD.iX j) = 0) (lam : Xw)
    (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj lam) (a : ℕ) :
    tauAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam i j V a = if a = 0 then 𝟙 _ else 0 := by
  obtain ⟨c, -, hQc⟩ := hQlin i j hij
  have hd : C.dij i j = 0 := by have := neg_pair_eq_dij C RD hij; omega
  have ht : (((cyclotomicScalars hQ hlead RD hdeg).t i j : kˣ) : k) = c := by
    rw [t_cyc hQ hlead RD hdeg hij, extremalCoeff, hQc, hd, h0]
    simp
  have hQ' : Q i j = MvPolynomial.C (((cyclotomicScalars hQ hlead RD hdeg).t i j : kˣ) : k) := by
    rw [ht, hQc, h0]
    simp
  unfold tauAt
  rw [qCL_cyc hQ hlead RD hdeg hsl hQlin hij, hQ', hd]
  exact tau_sum_const (fun n => dotPow (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam j V n)
    ((cyclotomicScalars hQ hlead RD hdeg).t i j) a

include hsl hQlin in
/-- **`τ` for `a_{ij} = -1`**: `τ_0 = 1`, `τ_1 = -x` (`x` the dot on `E_j V`), `τ_a = 0` for
`a ≥ 2`. -/
theorem tau_cyc_one {i j : I} (hij : i ≠ j) (h1 : RD.pair (RD.iY i) (RD.iX j) = -1) (lam : Xw)
    (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj lam) (a : ℕ) :
    tauAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam i j V a =
      if a = 0 then 𝟙 _ else if a = 1 then -dotAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam j V
      else 0 := by
  obtain ⟨c, -, hQc⟩ := hQlin i j hij
  have hd : C.dij i j = 1 := by have := neg_pair_eq_dij C RD hij; omega
  have hne : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp at this
  have hQc' : Q i j = MvPolynomial.C c * (MvPolynomial.X 0 - MvPolynomial.X 1) := by
    rw [hQc, h1]
    simp
  have ht : (((cyclotomicScalars hQ hlead RD hdeg).t i j : kˣ) : k) = c := by
    rw [t_cyc hQ hlead RD hdeg hij, extremalCoeff, hQc', hd, mul_sub, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X]
    simp [hne]
  have hQ' : Q i j = MvPolynomial.C (((cyclotomicScalars hQ hlead RD hdeg).t i j : kˣ) : k) *
      (MvPolynomial.X 0 - MvPolynomial.X 1) := by rw [ht, hQc']
  unfold tauAt
  rw [qCL_cyc hQ hlead RD hdeg hsl hQlin hij, hQ', hd]
  refine (tau_sum_sub (fun n => dotPow (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam j V n)
    ((cyclotomicScalars hQ hlead RD hdeg).t i j) a).trans ?_
  by_cases h0 : a = 0
  · simp [h0]
    rfl
  · by_cases h1 : a = 1
    · simp [h1]
      exact neg_inj.2 (Category.id_comp _)
    · simp [h0, h1]
      rfl

include hsl hQlin in
/-- Same-colour slide in `lem:bubble` (KL III, arXiv:0807.3250v1, Prop. 3.4, first display,
all degrees). We express
`E_i(c(t)) = c'(t) (1 - x t)^2` in coefficient form, `c(t) = Σ_d b_d t^d` the series of
clockwise bubbles, `c'` that at the region `λ + i_X` on `E_i V`, `x` the dot. -/
theorem cyc_slide_cw_same (lam : Xw) (i : I) (α : ℕ)
    (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj lam) :
    ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E i (up_weight lam i)).obj.map
        (cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam (cwL RD k lam i (ip RD i lam - 1 + α)) V) =
      (cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (KL3.Diagram.wt RD lam [up i])
            (cwL RD k (KL3.Diagram.wt RD lam [up i]) i (ip RD i lam + 1 + ((α : ℤ) - 2)))
            (((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E i (up_weight lam i)).obj.obj V) ≫
          dotAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam i V ≫
            dotAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam i V) -
        2 • (cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (KL3.Diagram.wt RD lam [up i])
            (cwL RD k (KL3.Diagram.wt RD lam [up i]) i (ip RD i lam + 1 + ((α : ℤ) - 1)))
            (((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E i (up_weight lam i)).obj.obj V) ≫
          dotAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam i V) +
        cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (KL3.Diagram.wt RD lam [up i])
            (cwL RD k (KL3.Diagram.wt RD lam [up i]) i (ip RD i lam + 1 + α))
            (((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E i (up_weight lam i)).obj.obj V) :=
  slide_cw_same_app (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) (cyclotomicScalars hQ hlead RD hdeg) (cyc_hrel hQ hlead ha RD Λ hΛ hdeg hsl hQlin) lam i α V

include hsl hQlin in
/-- **Other-colour slide in `lem:bubble`, `a_{ij} = 0`**: `c'(t) = E_j(c(t))`. -/
theorem cyc_slide_cw_ne_zero {i j : I} (hij : i ≠ j) (h0 : RD.pair (RD.iY i) (RD.iX j) = 0)
    [Nontrivial k] (lam : Xw) (β : ℕ) (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj lam) :
    cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (KL3.Diagram.wt RD lam [up j])
        (cwL RD k (KL3.Diagram.wt RD lam [up j]) i (ip RD i (KL3.Diagram.wt RD lam [up j]) - 1 + β))
        (((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.obj V) =
      ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.map
        (cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam (cwL RD k lam i (ip RD i lam - 1 + β)) V) := by
  refine (slide_cw_ne_app (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg)
    (cyclotomicScalars hQ hlead RD hdeg)
    (cyc_hrel hQ hlead ha RD Λ hΛ hdeg hsl hQlin) lam hij β V).trans ?_
  exact sum_tau_zero β
    (fun n => ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.map
      (bubAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) (cyclotomicScalars hQ hlead RD hdeg) lam
        (cwL RD k lam i (ip RD i lam - 1 + (n : ℤ))) V))
    (fun a => tauAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam i j V a)
    ((tau_cyc_zero hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h0 lam V 0).trans (ite_eq_left rfl))
    (fun a ha' _ => (tau_cyc_zero hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h0 lam V a).trans
      (ite_eq_right ha'))

include hsl hQlin in
/-- **Other-colour slide in `lem:bubble`, `a_{ij} = -1`, degree `0`**: `c'_0 = E_j(c_0)`. -/
theorem cyc_slide_cw_ne_one_zero {i j : I} (hij : i ≠ j) (h1 : RD.pair (RD.iY i) (RD.iX j) = -1)
    (lam : Xw) (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj lam) :
    cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (KL3.Diagram.wt RD lam [up j])
        (cwL RD k (KL3.Diagram.wt RD lam [up j]) i
          (ip RD i (KL3.Diagram.wt RD lam [up j]) - 1 + (0 : ℕ)))
        (((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.obj V) =
      ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.map
        (cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam
          (cwL RD k lam i (ip RD i lam - 1 + (0 : ℕ))) V) := by
  refine (slide_cw_ne_app (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg)
    (cyclotomicScalars hQ hlead RD hdeg)
    (cyc_hrel hQ hlead ha RD Λ hΛ hdeg hsl hQlin) lam hij 0 V).trans ?_
  exact sum_tau_zero 0
    (fun n => ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.map
      (bubAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) (cyclotomicScalars hQ hlead RD hdeg) lam
        (cwL RD k lam i (ip RD i lam - 1 + (n : ℤ))) V))
    (fun a => tauAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam i j V a)
    ((tau_cyc_one hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h1 lam V 0).trans (ite_eq_left rfl))
    (fun a ha' hle => absurd (Nat.le_zero.1 hle) ha')

include hsl hQlin in
/-- **Other-colour slide in `lem:bubble`, `a_{ij} = -1`**, in degree `β + 1`:
`c'_{β+1} = E_j(c_{β+1}) - E_j(c_β) x`, i.e. `c'(t) = (1 - x t) E_j(c(t))`. -/
theorem cyc_slide_cw_ne_one_succ {i j : I} (hij : i ≠ j) (h1 : RD.pair (RD.iY i) (RD.iX j) = -1)
    (lam : Xw) (β : ℕ) (V : (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj lam) :
    cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (KL3.Diagram.wt RD lam [up j])
        (cwL RD k (KL3.Diagram.wt RD lam [up j]) i
          (ip RD i (KL3.Diagram.wt RD lam [up j]) - 1 + ((β + 1 : ℕ) : ℤ)))
        (((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.obj V) =
      ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.map
        (cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam
          (cwL RD k lam i (ip RD i lam - 1 + ((β + 1 : ℕ) : ℤ))) V) -
      ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.map
        (cycBubAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam
          (cwL RD k lam i (ip RD i lam - 1 + (β : ℤ))) V) ≫
        dotAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam j V := by
  refine (slide_cw_ne_app (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg)
    (cyclotomicScalars hQ hlead RD hdeg)
    (cyc_hrel hQ hlead ha RD Λ hΛ hdeg hsl hQlin) lam hij (β + 1) V).trans ?_
  exact sum_tau_one β
    (fun n => ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight lam j)).obj.map
      (bubAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) (cyclotomicScalars hQ hlead RD hdeg) lam
        (cwL RD k lam i (ip RD i lam - 1 + (n : ℤ))) V))
    (fun a => tauAt.{u, v, w} hQ hlead ha RD Λ hΛ hdeg lam i j V a)
    (dotAt (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) lam j V)
    ((tau_cyc_one hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h1 lam V 0).trans (ite_eq_left rfl))
    ((tau_cyc_one hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h1 lam V 1).trans
      (by rw [ite_eq_right (by omega), ite_eq_left rfl]))
    (fun a ha2 _ => (tau_cyc_one hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h1 lam V a).trans
      (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]))

end Cyc

end KleshchevMartin
