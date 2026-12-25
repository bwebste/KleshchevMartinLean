/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Categorification.KLR.Rouquier.K0Relations

/-!
# The Serre relations for the choice of `j` in `thm:main`

* `Serre.apply_eq_zero`: if `X`, `Y` satisfy the Serre relations, `X v = 0` and `Yᵗ⁺¹ v = 0`, then
  `Y Xʳ Yᵗ v = 0`.
* `Serre.finrank_serreSeq`: for a finite-dimensional module `M` over a KLR algebra and adjacent letters
  `i`, `j`, `dim e(…jii…)M + dim e(…iij…)M = 2 dim e(…iji…)M`.  This is Rouquier's form of the Serre relation
  (arXiv:0812.5023v1, §4.1.1, Proposition 4.2) applied to `M`.
-/

open Categorification KLR KLRAlgebra TypeA MvPolynomial Module

namespace KleshchevMartin.Serre

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {X Y : Module.End ℚ V}

/-- The commutator commutes with `X`. -/
private lemma comm_left (h : X * X * Y - 2 * (X * Y * X) + Y * X * X = 0) :
    X * (X * Y - Y * X) = (X * Y - Y * X) * X := by
  rw [← sub_eq_zero, ← h]; noncomm_ring

/-- The commutator commutes with `Y`. -/
private lemma comm_right (h : Y * Y * X - 2 * (Y * X * Y) + X * Y * Y = 0) :
    Y * (X * Y - Y * X) = (X * Y - Y * X) * Y := by
  rw [← sub_eq_zero, ← neg_zero, ← h]; noncomm_ring

/-- Moving `X` past a power of `Y`, on a vector killed by `X`. -/
private lemma X_pow_Y (h : Y * Y * X - 2 * (Y * X * Y) + X * Y * Y = 0) {v : V} (hv : X v = 0)
    (t : ℕ) : X ((Y ^ (t + 1)) v) = ((t : ℚ) + 1) • (X * Y - Y * X) ((Y ^ t) v) := by
  induction t with
  | zero => simp [hv]
  | succ t ih =>
    have hz := LinearMap.congr_fun (comm_right h) ((Y ^ t) v)
    have hs : X (Y ((Y ^ (t + 1)) v)) =
        (X * Y - Y * X) ((Y ^ (t + 1)) v) + Y (X ((Y ^ (t + 1)) v)) := by
      simp
    rw [pow_succ' Y (t + 1), Module.End.mul_apply, hs, ih, map_smul]
    rw [Module.End.mul_apply, Module.End.mul_apply] at hz
    rw [hz, ← Module.End.mul_apply Y, ← pow_succ']
    push_cast
    module

/-- The main identity. -/
theorem serre_apply (h₁ : X * X * Y - 2 * (X * Y * X) + Y * X * X = 0)
    (h₂ : Y * Y * X - 2 * (Y * X * Y) + X * Y * Y = 0) {v : V} (hv : X v = 0) (r t : ℕ) :
    ((t : ℚ) + 1) • Y ((X ^ r) ((Y ^ t) v)) =
      ((t : ℚ) + 1 - r) • (X ^ r) ((Y ^ (t + 1)) v) := by
  have cx : Commute (X * Y - Y * X) X := (comm_left h₁).symm
  have cy : Commute (X * Y - Y * X) Y := (comm_right h₂).symm
  induction r generalizing t with
  | zero => simp [pow_succ']
  | succ r ih =>
    have pull (w : V) : (X ^ r) ((X * Y - Y * X) w) = (X * Y - Y * X) ((X ^ r) w) :=
      (LinearMap.congr_fun (cx.pow_right r) w).symm
    have pullY (w : V) : Y ((X * Y - Y * X) w) = (X * Y - Y * X) (Y w) :=
      (LinearMap.congr_fun cy w).symm
    rw [pow_succ X r, Module.End.mul_apply, Module.End.mul_apply, X_pow_Y h₂ hv, map_smul, pull]
    rcases t with _ | t
    · have hr : r = 0 ∨ (X ^ r) v = 0 := by
        rcases r with _ | r
        · exact .inl rfl
        · exact .inr (by rw [pow_succ, Module.End.mul_apply, hv, map_zero])
      rcases hr with rfl | hr <;> simp_all
    · rw [X_pow_Y h₂ hv, map_smul, map_smul, pull, pullY]
      have := congrArg (X * Y - Y * X) (ih t)
      rw [map_smul, map_smul] at this
      push_cast at this ⊢
      rw [this]
      module

/-- If `X v = 0` and `Yᵗ⁺¹ v = 0`, then `Y Xʳ Yᵗ v = 0`. -/
theorem apply_eq_zero (h₁ : X * X * Y - 2 * (X * Y * X) + Y * X * X = 0)
    (h₂ : Y * Y * X - 2 * (Y * X * Y) + X * Y * Y = 0) {v : V} (hv : X v = 0) (r t : ℕ)
    (ht : (Y ^ (t + 1)) v = 0) : Y ((X ^ r) ((Y ^ t) v)) = 0 := by
  have h := serre_apply h₁ h₂ hv r t
  rw [ht, map_zero, smul_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

end Linear

section Ring
variable {A : Type*} [Ring A]

/-- The nilHecke relations on two strands split an idempotent into two equivalent halves. -/
private lemma nil_split {E X Y P : A} (hEY : E * Y = Y) (hEP : E * P = P) (hPE : P * E = P)
    (hXY : X * Y = Y * X) (hl : X * P - P * Y = E) (hr : P * X - Y * P = E) (hP : P * P = 0) :
    IsOrthDecomp E (X * P) (-(P * Y)) ∧
      IsEquivPair (-(X * P * Y)) P (X * P) (-(P * Y)) := by
  have h₁ : P * X * P = P := by
    rw [mul_assoc, sub_eq_iff_eq_add.mp hl, mul_add, hPE, ← mul_assoc, hP, zero_mul, add_zero]
  have h₂ : P * Y * P = -P := by
    have : P * Y = X * P - E := by rw [← hl]; abel
    rw [this, sub_mul, hEP, mul_assoc, hP, mul_zero, zero_sub]
  have h₃ : P * Y * (X * P) = 0 := by
    rw [show P * Y * (X * P) = P * (Y * X) * P by noncomm_ring, ← hXY,
      show P * (X * Y) * P = P * X * (Y * P) by noncomm_ring, sub_eq_iff_eq_add.mp hr, add_mul,
      show Y * P * (Y * P) = Y * (P * Y * P) by noncomm_ring, h₂,
      ← mul_assoc E, hEY]
    noncomm_ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, show X * P * (X * P) = X * (P * X * P) by noncomm_ring, h₁]
  · rw [IsIdempotentElem, show -(P * Y) * -(P * Y) = P * Y * P * Y by noncomm_ring, h₂]
    noncomm_ring
  · rw [show X * P * -(P * Y) = -(X * (P * P) * Y) by noncomm_ring, hP]; simp
  · rw [neg_mul, h₃, neg_zero]
  · rw [← hl]; abel
  · rw [show -(X * P * Y) * P = -(X * (P * Y * P)) by noncomm_ring, h₂]; noncomm_ring
  · rw [show P * -(X * P * Y) = -(P * X * P * Y) by noncomm_ring, h₁]
  · rw [show -(X * P * Y) * P * -(X * P * Y) = X * (P * Y * P) * X * P * Y by noncomm_ring, h₂,
      show X * -P * X * P * Y = -(X * (P * X * P) * Y) by noncomm_ring, h₁]
  · rw [show P * -(X * P * Y) * P = -(P * X * (P * Y * P)) by noncomm_ring, h₂,
      show -(P * X * -P) = P * X * P by noncomm_ring, h₁]

/-- The Serre relation in its idempotent form: `E₁` splits as a copy of `E₀` and a copy of `E₂`. -/
private lemma serre_split {E₀ E₁ E₂ p₀ p₁ m₁ m₂ : A} (h₀ : m₁ * p₀ = E₀)
    (h₁ : m₂ * p₁ - p₀ * m₁ = -E₁) (h₂ : -(p₁ * m₂) = E₂)
    (a₁ : p₀ * E₀ = p₀) (a₂ : E₀ * m₁ = m₁) (a₃ : E₂ * p₁ = p₁) (a₄ : m₂ * E₂ = m₂)
    (a₅ : m₁ * E₁ = m₁) (a₆ : E₁ * p₀ = p₀) :
    IsOrthDecomp E₁ (p₀ * m₁) (-(m₂ * p₁)) ∧ IsEquivPair p₀ m₁ (p₀ * m₁) E₀ ∧
      IsEquivPair m₂ (-p₁) (-(m₂ * p₁)) E₂ := by
  have hP : p₀ * m₁ * (p₀ * m₁) = p₀ * m₁ := by
    rw [show p₀ * m₁ * (p₀ * m₁) = p₀ * (m₁ * p₀) * m₁ by noncomm_ring, h₀, a₁]
  have hR : -(m₂ * p₁) = E₁ - p₀ * m₁ := by
    rw [← neg_eq_iff_eq_neg.mpr h₁]; abel
  refine ⟨⟨hP, ?_, ?_, ?_, ?_⟩, ⟨rfl, h₀, ?_, ?_⟩, ⟨by noncomm_ring, by rw [← h₂]; noncomm_ring, ?_, ?_⟩⟩
  · rw [IsIdempotentElem, show -(m₂ * p₁) * -(m₂ * p₁) = -(m₂ * -(p₁ * m₂) * p₁) by noncomm_ring,
      h₂, a₄]
  · rw [hR, mul_sub, hP, mul_assoc, a₅, sub_self]
  · rw [hR, sub_mul, hP, ← mul_assoc, a₆, sub_self]
  · rw [hR]; abel
  · rw [mul_assoc, h₀, a₁]
  · rw [h₀, a₂]
  · rw [show m₂ * -p₁ * m₂ = m₂ * -(p₁ * m₂) by noncomm_ring, h₂, a₄]
  · rw [show -p₁ * m₂ * -p₁ = -(-(p₁ * m₂) * p₁) by noncomm_ring, h₂, a₃]

end Ring

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (KLRAlgebra k Q ν) M]
  [IsScalarTower k (KLRAlgebra k Q ν) M]

local notation "A" => KLRAlgebra k Q ν

private lemma finrank_pair {a b f f' : A} (h : IsEquivPair a b f f') :
    finrank k (fixSub k M f) = finrank k (fixSub k M f') :=
  h.fixSubEquiv.finrank_eq

private lemma finrank_decomp [FiniteDimensional k M] {e f₁ f₂ : A} (h : IsOrthDecomp e f₁ f₂) :
    finrank k (fixSub k M e) = finrank k (fixSub k M f₁) + finrank k (fixSub k M f₂) :=
  h.fixSubEquivProd.finrank_eq.trans finrank_prod

/-- On two equal adjacent letters, the nilHecke idempotent has half the rank. -/
private lemma finrank_double [FiniteDimensional k M] {p : ℕ} (hp : p + 1 < ν.card) (s : KLR.Seq ν)
    (hs : s.lbl ⟨p, by omega⟩ = s.lbl ⟨p + 1, hp⟩) :
    finrank k (fixSub k M (e s : A)) =
      2 * finrank k (fixSub k M (blockElt p 2 * e s : A)) := by
  have hl := dot_cross_left (Q := Q) p hp s
  have hr := dot_cross_right (Q := Q) p hp s
  have hq := ψ_sq (Q := Q) p hp s
  rw [ite_eq_left hs] at hl hr hq
  have hP : (ψ p * e s : A) = e s * ψ p := by
    rw [ψ_mul_e, sadj_smul_eq_self hp hs]
  have hx (a) : (x a * e s : A) = e s * x a := x_mul_e a s
  have ee : (e s * e s : A) = e s := e_mul_self s
  have drop (u v : A) (hv : v * e s = e s * v) : u * e s * (v * e s) = u * v * e s := by
    rw [mul_assoc u, ← mul_assoc (e s) v, ← hv, mul_assoc v, ee, mul_assoc u]
  have key := nil_split (E := (e s : A)) (X := x ⟨p, by omega⟩ * e s) (Y := x ⟨p + 1, hp⟩ * e s)
    (P := ψ p * e s) (by rw [hx, ← mul_assoc, ee]) (by rw [hP, ← mul_assoc, ee])
    (by rw [mul_assoc, ee]) (by rw [drop _ _ (hx _), drop _ _ (hx _), x_mul_x])
    (by rw [drop _ _ hP, drop _ _ (hx _), ← sub_mul, hl])
    (by rw [drop _ _ hP, drop _ _ (hx _), ← sub_mul, hr]) (by rw [drop _ _ hP, hq])
  rw [finrank_decomp key.1, ← finrank_pair key.2, drop _ _ hP, blockElt_two hp, two_mul]

open Rouquier in
open KL2 (serreSeq serreSeq_lbl_eq_i) in
/-- The Serre relation for the dimensions of three weight spaces, in Ellis's notation: `serreSeq t p a`
is `…iᵃ j i²⁻ᵃ…`. -/
theorem finrank_serreSeq [FiniteDimensional k M] {C : QuantumGroup.CartanDatum I}
    (hQ : IsRouquierQ C Q) {i j : I} (hij : i ≠ j) (hd : C.dij i j = 1) {t : KLR.Seq ν} {p : ℕ}
    (hp : p + 2 < ν.card) (ht₀ : ∀ r : Fin ν.card, (r : ℕ) = p → t.lbl r = j)
    (ht : ∀ r : Fin ν.card, p < r → (r : ℕ) ≤ p + 2 → t.lbl r = i) :
    finrank k (fixSub k M (e (serreSeq t p 0) : A)) +
      finrank k (fixSub k M (e (serreSeq t p 2) : A)) =
        2 * finrank k (fixSub k M (e (serreSeq t p 1) : A)) := by
  let u := hQ.leadingUnit i j hij
  have id (a : ℕ) (ha : a ≤ 2) : (etop t p 2 a * etop t p 2 a : A) = etop t p 2 a :=
    isIdempotentElem_etop hp ht₀ ht ha
  have rel (a : ℕ) (ha : a ≤ 2) := serre_rel hp ht₀ ht hQ hij (by rw [hd]) ha
  have r₀ := rel 0 (by omega)
  have r₁ := rel 1 (by omega)
  have r₂ := rel 2 (by omega)
  rw [serreAm_of_not _ (show ¬(1 ≤ 0 ∧ 0 ≤ 2) by omega), mul_zero, sub_zero, pow_zero,
    one_smul] at r₀
  rw [pow_one, neg_smul, one_smul] at r₁
  rw [serreAm_of_not _ (show ¬(1 ≤ 2 + 1 ∧ 2 + 1 ≤ 2) by omega), zero_mul, zero_sub,
    neg_one_sq, one_smul] at r₂
  have pr (a : ℕ) (ha : a + 1 ≤ 2) : (serreAp t p 2 a * etop t p 2 a : A) = serreAp t p 2 a := by
    rw [serreAp, ite_eq_left ha, mul_assoc, id a (by omega)]
  have pl (a : ℕ) (ha : a + 1 ≤ 2) :
      (etop t p 2 (a + 1) * serreAp t p 2 a : A) = serreAp t p 2 a := by
    rw [serreAp, ite_eq_left ha, ← mul_assoc, etop_mul_aplus hp ht₀ ht ha]
  have mr (a : ℕ) (h1 : 1 ≤ a) (ha : a ≤ 2) :
      (serreAm u t p 2 a * etop t p 2 a : A) = serreAm u t p 2 a := by
    rw [serreAm, ite_eq_left ⟨h1, ha⟩, smul_mul_assoc, mul_assoc, id a ha]
  have ml (a : ℕ) (h1 : 1 ≤ a) (ha : a ≤ 2) :
      (etop t p 2 (a - 1) * serreAm u t p 2 a : A) = serreAm u t p 2 a := by
    rw [serreAm, ite_eq_left ⟨h1, ha⟩, mul_smul_comm, ← mul_assoc, etop_mul_aminus hp ht₀ ht h1 ha]
  obtain ⟨d, p₀, p₂⟩ := serre_split r₀ r₁ r₂ (pr 0 (by omega)) (ml 1 le_rfl (by omega))
    (pl 1 le_rfl) (mr 2 (by omega) le_rfl) (mr 1 le_rfl (by omega)) (pl 0 (by omega))
  have h₁ : (etop t p 2 1 : A) = e (serreSeq t p 1) := by
    rw [etop, blockElt_one, blockElt_one, one_mul, one_mul]
  have h₀ : (etop t p 2 0 : A) = blockElt (p + 1) 2 * e (serreSeq t p 0) := by
    rw [etop, blockElt_zero, one_mul]
  have h₂ : (etop t p 2 2 : A) = blockElt p 2 * e (serreSeq t p 2) := by
    rw [etop, blockElt_zero, mul_one]
  have hi (a r : ℕ) (ha : a ≤ 2) (hr : r < ν.card) (h1 : p ≤ r) (h2 : r ≤ p + 2) (h3 : r ≠ p + a) :
      (serreSeq t p a).lbl ⟨r, hr⟩ = i := serreSeq_lbl_eq_i hp ht₀ ht ha _ h1 h2 h3
  rw [← h₁, finrank_decomp d, finrank_pair p₀, finrank_pair p₂, h₀, h₂,
    finrank_double (p := p + 1) (by omega) _ ((hi 0 (p + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans (hi 0 (p + 1 + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)).symm),
    finrank_double (p := p) (by omega) _ ((hi 2 p (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans (hi 2 (p + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)).symm), mul_add]

end KleshchevMartin.Serre
