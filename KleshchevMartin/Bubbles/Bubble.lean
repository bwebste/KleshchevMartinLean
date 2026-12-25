/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.BlockSlides
import KleshchevMartin.Bubbles.DotFactor
import KleshchevMartin.Bubbles.BubbleBase
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The bubble formula on cyclotomic blocks

For `lem:bubble`, multiply the bubble series by the denominator before inducting.
The last-strand map preserves multiplication but need not preserve the unit, so
we compare the two sides after right multiplication by its image of one.
-/

open Categorification Categorification.KLR Polynomial

noncomputable section

namespace KleshchevMartin

section Series
open PowerSeries
variable {A B : Type*} [Ring A] [Ring B]

private def liftPS (f : A →ₙ+* B) (p : PowerSeries A) :=
  PowerSeries.mk fun n => f (PowerSeries.coeff n p)

private theorem lift_mul (f : A →ₙ+* B) (p q : PowerSeries A) :
    liftPS f (p * q) = liftPS f p * liftPS f q := by
  apply PowerSeries.ext
  intro n
  simp only [liftPS, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]

private def factor (y : B) := (1 - PowerSeries.C y * PowerSeries.X)

private theorem shift (p : PowerSeries B) (y : B) (n : ℕ) :
    PowerSeries.coeff n (p * factor y) = PowerSeries.coeff n p -
      if 1 ≤ n then PowerSeries.coeff (n - 1) p * y else 0 := by
  rw [factor, mul_sub, mul_one, ← mul_assoc, map_sub, ← pow_one (PowerSeries.X : PowerSeries B),
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C]

private theorem twice (b : ℤ → B) (hb : ∀ z, z < 0 → b z = 0) (y : B) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun m : ℕ => b m) * factor y ^ 2) =
      b (n - 2 : ℤ) * y^2 - 2 * b (n - 1 : ℤ) * y + b n := by
  rw [sq (factor y), ← mul_assoc, shift]
  cases n with
  | zero => simp [shift, hb]
  | succ n =>
    cases n with
    | zero => simp [shift, hb]; noncomm_ring
    | succ n =>
      simp [shift, show (↑n + 1 + 1 - 2 : ℤ) = n by omega]
      noncomm_ring

end Series
section Bubble

open Categorification.KLR.CyclotomicAction CategoryTheory QuantumGroup
open Categorification.KL3.Diagram

universe u v w u₁

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k] [Nontrivial k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → k[X]}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

open KLRAlgebra UDot Categorification.TwoRep StringDiagrams
local notation "ps" => PowerSeries.mk
local notation "pc" => PowerSeries.C
local notation "cf" => PowerSeries.coeff

private theorem centralPS {A : Type*} [Ring A] (b : ℕ → A)
    (h : ∀ n r, b n * r = r * b n) (p : PowerSeries A) :
    ps b * p = p * ps b := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [PowerSeries.coeff_mk, h, Prod.swap]

-- Combine the slide with the two dot factorizations in the larger block.
private theorem corner {A B : Type*} [Ring A] [Ring B] (f : A →ₙ+* B)
    (b d r : PowerSeries A) (c D R p q : PowerSeries B)
    (ih : b * d = r) (hb : b * d = d * b) (hc : ∀ z, c * z = z * c)
    (hd : D * pc (f 1) = liftPS f d * p) (hr : R * pc (f 1) = liftPS f r * q)
    (hs : pc (f 1) * c * p = liftPS f b * q) :
    c * D * pc (f 1) = R * pc (f 1) := by
  rw [mul_assoc, hd, hr, ← ih, hb, lift_mul, ← mul_assoc, hc, mul_assoc, mul_assoc]
  have he : liftPS f d * pc (f 1) = liftPS f d := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul_C, liftPS, PowerSeries.coeff_mk, ← map_mul, mul_one]
  rw [← hs, ← mul_assoc, ← mul_assoc, ← mul_assoc, he]

omit [Nontrivial k] in
private theorem negCw {x : Xw} (β : WeightBlocks RD Λ x) (j : I) (z : ℤ) (hz : z < 0) :
    blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β j z = 0 := by
  unfold blockCw blockElt
  rw [cycBubble_cwL hQ hlead ha RD Λ hΛ hdeg j (sub_add_cancel _ _) rfl]
  let L := globalLoc.{u, v, w} RD Λ hQ hlead ha hΛ hdeg j (sub_add_cancel x _) rfl
  have H : L.ccw (ip RD j x - 1 + z) = 0 := by
    by_cases h : 0 < ip RD j x
    · exact L.ccw_of_lt h (by change _ < ip RD j x - 1; omega)
    · exact L.ccw_of_neg_of_lt (by omega) (by change _ < ip RD j x - 1; omega)
  erw [H]
  simp
  erw [Limits.zero_comp]
  rfl

omit [Nontrivial k] in
private theorem dotStep (i : I) {β δ : Multiset I} (h : {i} + β = δ) (f : I → ℕ) :
    ps (dotCoeff k Q a δ f) * pc (lastEmb Q a i h 1) =
      liftPS (lastEmb Q a i h) (ps (dotCoeff k Q a β f)) * factor (dotElt Q a i h) ^ f i := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, dotCoeff_lastEmb, PowerSeries.coeff_mul]
  have sub (p q : Polynomial (CycKLR k Q a δ)) :
      (p - q).toPowerSeries = p.toPowerSeries - q.toPowerSeries :=
    map_sub Polynomial.coeToPowerSeries.ringHom p q
  simp only [liftPS, PowerSeries.coeff_mk, ← Polynomial.coeff_coe, Polynomial.coe_pow,
    sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    factor]

variable
  (hsl : ∀ j l, j ≠ l → RD.pair (RD.iY j) (RD.iX l) = 0 ∨ RD.pair (RD.iY j) (RD.iX l) = -1)
  (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
    Q j l = MvPolynomial.C c *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

private def den (j l : I) : ℕ := if l = j then 2 else 0
private def num (j l : I) : ℕ := if l = j then 0 else (-RD.pair (RD.iY j) (RD.iX l)).toNat

private def bubbles {x : Xw} (β : WeightBlocks RD Λ x) (j : I) :=
  ps fun n : ℕ => blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β j n

section Slide
variable {x : Xw} (β : WeightBlocks RD Λ x) (i j : I)
local notation "D" => blockSucc RD Λ j (up_weight x j) β
local notation "embJ" => lastEmb Q a j (β := Subtype.val β) (δ := Subtype.val D) rfl
local notation "Y" => dotElt Q a j (β := Subtype.val β) (δ := Subtype.val D) rfl

omit [Nontrivial k] in
include hsl hQlin in
private theorem slide :
    pc (embJ 1) * bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D i * factor Y ^ den i j =
      liftPS embJ (bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β i) * factor Y ^ num RD i j := by
  apply PowerSeries.ext
  intro n
  by_cases h : i = j
  · subst i
    simp only [den, num, ite_true, pow_zero, mul_one, mul_assoc, PowerSeries.coeff_C_mul,
      bubbles, liftPS, PowerSeries.coeff_mk]
    rw [twice _ (negCw hQ hlead ha RD Λ hΛ hdeg D j)]
    exact (block_slide_cw_same hQ hlead ha RD Λ hΛ hdeg hsl hQlin β n).symm
  simp only [den, num, ite_eq_right (Ne.symm h), pow_zero, mul_one, PowerSeries.coeff_C_mul,
    bubbles, PowerSeries.coeff_mk]
  rcases hsl i j h with h0 | h1
  · simp only [h0, neg_zero, Int.toNat_zero, pow_zero, mul_one, liftPS, PowerSeries.coeff_mk]
    exact block_slide_cw_ne_zero hQ hlead ha RD Λ hΛ hdeg hsl hQlin β h h0 n
  rw [h1, neg_neg, Int.toNat_one, pow_one, shift]
  cases n with
  | zero =>
    simp only [ite_eq_right (by decide : ¬ (1 : ℕ) ≤ 0), sub_zero, liftPS, PowerSeries.coeff_mk]
    exact block_slide_cw_ne_one_zero hQ hlead ha RD Λ hΛ hdeg hsl hQlin β h h1
  | succ n =>
    simp only [Nat.add_sub_cancel, liftPS, PowerSeries.coeff_mk]
    exact block_slide_cw_ne_one_succ hQ hlead ha RD Λ hΛ hdeg hsl hQlin β h h1 n
end Slide

omit [Nontrivial k] in
private theorem bubbles_comm {x : Xw} (β : WeightBlocks RD Λ x) (j : I)
    (p : PowerSeries (CycKLR k Q a β.1)) :
    bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β j * p =
      p * bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β j :=
  centralPS _ (fun _ r => blockElt_comm RD Λ _ β r) p

private theorem vacuumSeries (j : I) {n : ℕ} (hn : a j = X ^ n) :
    bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (x := blockWeight RD Λ 0) ⟨0, rfl⟩ j = 1 := by
  apply PowerSeries.ext
  intro d
  rw [bubbles, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  unfold blockCw blockElt ip
  rw [cycBubble_cwL_app_zero hQ hlead ha RD Λ hΛ hdeg j hn]
  split
  · erw [Category.id_comp, eqToHom_trans, eqToHom_refl] <;> rfl
  · erw [Limits.zero_comp, Limits.comp_zero]
    rfl

omit [Nontrivial k] in
-- Each word idempotent is supported on a last strand and commutes with both series.
private theorem removeCorners {δ : Multiset I} (hδ : δ ≠ 0)
    (p q : PowerSeries (CycKLR k Q a δ))
    (hp : ∀ t : Seq δ, p * pc (CycKLR.mk k Q a δ (e t)) = pc (CycKLR.mk k Q a δ (e t)) * p)
    (hq : ∀ t : Seq δ, q * pc (CycKLR.mk k Q a δ (e t)) = pc (CycKLR.mk k Q a δ (e t)) * q)
    (h : ∀ i β (h : {i} + β = δ), p * pc (lastEmb Q a i h 1) = q * pc (lastEmb Q a i h 1)) :
    p = q := by
  have hu : (∑ t : Seq δ, pc (CycKLR.mk k Q a δ (e t))) = 1 := by
    rw [← map_sum, ← map_sum, sum_e, map_one, map_one]
  rw [← mul_one p, ← mul_one q, ← hu, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨i, β, he, ht⟩ := exists_e_mul_lastIncl_one Q hδ t
  have he' : pc (CycKLR.mk k Q a δ (e t)) * pc (lastEmb Q a i he 1) =
      pc (CycKLR.mk k Q a δ (e t)) := by
    rw [← map_mul, ← map_one (CycKLR.mk k Q a β), lastEmb_mk, ← map_mul, ht]
  rw [← he', ← mul_assoc, ← mul_assoc, hp, hq, mul_assoc, mul_assoc, h]

omit [Nontrivial k] in
private theorem dots_comm (δ : Multiset I) (f : I → ℕ) (t : Seq δ) :
    ps (dotCoeff k Q a δ f) * pc (CycKLR.mk k Q a δ (e t)) =
      pc (CycKLR.mk k Q a δ (e t)) * ps (dotCoeff k Q a δ f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, dotCoeff,
    ← map_mul, ← map_mul, polNu_mul_e, e_mul_polNu]

section Step
variable {x : Xw} (B : WeightBlocks RD Λ x) (j i : I)
local notation "D" => blockSucc RD Λ i (up_weight x i) B
local notation "embI" => lastEmb Q a i (β := Subtype.val B) (δ := Subtype.val D) rfl

omit [Nontrivial k] in
include hsl hQlin in
private theorem step
    (ih : bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg B j * ps (dotCoeff k Q a B.1 (den j)) =
      ps (dotCoeff k Q a B.1 (num RD j))) :
    bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D j *
      ps (dotCoeff k Q a (D).1 (den j)) * pc (embI 1) =
    ps (dotCoeff k Q a (D).1 (num RD j)) * pc (embI 1) := by
  have hs := slide.{u, v, w} hQ hlead ha RD Λ hΛ hdeg hsl hQlin B j i
  have hd := dotStep (Q := Q) (a := a) i (β := B.1) (δ := (D).1) rfl (den j)
  have hr := dotStep (Q := Q) (a := a) i (β := B.1) (δ := (D).1) rfl (num RD j)
  exact corner embI _ _ _ _ _ _ _ _ ih
    (bubbles_comm.{u, v, w} hQ hlead ha RD Λ hΛ hdeg B j _)
    (bubbles_comm.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D j)
    hd hr hs

end Step

omit [Nontrivial k] in
private theorem dots_empty (f g : I → ℕ) :
    ps (dotCoeff k Q a 0 f) = ps (dotCoeff k Q a 0 g) := by
  congr 1

include hsl hQlin in
private theorem blockFormula (j : I) {n : ℕ} (hn : a j = X ^ n) (δ : Multiset I)
    (x : Xw) (hx : blockWeight RD Λ δ = x) :
    bubbles.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (x := x) ⟨δ, hx⟩ j *
      ps (dotCoeff k Q a δ (den j)) = ps (dotCoeff k Q a δ (num RD j)) := by
  induction δ using Multiset.strongInductionOn generalizing x with
  | _ δ ih =>
    by_cases hδ : δ = 0
    · subst δ x
      rw [vacuumSeries hQ hlead ha RD Λ hΛ hdeg j hn, one_mul]
      exact dots_empty _ _
    refine removeCorners hδ _ _ ?_ (dots_comm _ _) ?_
    · intro t
      rw [mul_assoc, dots_comm, ← mul_assoc, bubbles_comm, mul_assoc]
    intro i β he
    subst δ
    have ih' := ih β (by rw [Multiset.singleton_add]; exact Multiset.lt_cons_self _ _)
      (blockWeight RD Λ β) rfl
    have hw := hx
    rw [blockWeight_cons, up_weight] at hw
    cases hw
    let B : WeightBlocks RD Λ (blockWeight RD Λ β) := ⟨β, rfl⟩
    exact step.{u, v, w} hQ hlead ha RD Λ hΛ hdeg hsl hQlin B j i ih'

/-- **`lem:bubble`**, in the conventions of categorification-lean.

Setting: an undeformed cyclotomic quotient (`a_i = y^{n_i}`), a simply laced Cartan datum, and
`Q_{jℓ} = c (u - v)^{-a_{jℓ}}` with `c` a unit for `j ≠ ℓ` (the paper's `Q` has this form).
Let `x = Σ_{i ∈ β} i_X - Λ` be the weight of the block `β` and `V` an object of the weight space.
Write `b_d` for the clockwise bubble of colour `j` and degree `d` in the region `x`
(`cwL x j (⟨h_j, x⟩ - 1 + d)`; this is the paper's anticlockwise bubble in the region
`λ = Λ - β = -x`, see `cycBubble_cwL`).  Then, on the component of `V` at `β`,
`(Σ_d b_d t^d) · ∏_{a : i_a = j} (1 - y_a t)^2 = ∏_{a : i_a ≠ j} (1 - y_a t)^{-a_{j, i_a}}`,
i.e. the bubble series acts by `∏_ℓ p_ℓ^{-a_{jℓ}}` with `p_ℓ = ∏_{a : i_a = ℓ} (1 - y_a t)`.
With `t = u⁻¹` and the leading power `u^{⟨h_j, Λ - β⟩}` restored this is the paper's
`u^{⟨h_j,Λ⟩} ∏_ℓ p_ℓ(u)^{-a_{jℓ}}`.  The statement is inverse-free: the factor of colour `j` is on
the left. -/
theorem bubble (n : I → ℕ) (hn : ∀ i, a i = X ^ n i)
    (hsl : ∀ j l, j ≠ l → RD.pair (RD.iY j) (RD.iX l) = 0 ∨ RD.pair (RD.iY j) (RD.iX l) = -1)
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
    (j : I) (β : Multiset I)
    (V : weightSpace.{u, v, w} Q a RD Λ (blockWeight RD Λ β))
    (d : ℕ) (m : V ⟨β, rfl⟩) :
    ∑ p ∈ Finset.range (d + 1),
        ((cycBubble.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (blockWeight RD Λ β)
            (cwL RD k (blockWeight RD Λ β) j
              (RD.pair (RD.iY j) (blockWeight RD Λ β) - 1 + p))).hom.app V ⟨β, rfl⟩).hom
          (dotCoeff k Q a β (fun l => if l = j then 2 else 0) (d - p) • m) =
      dotCoeff k Q a β
        (fun l => if l = j then 0 else (-RD.pair (RD.iY j) (RD.iX l)).toNat) d • m := by
  have H := congrArg (cf d)
    (blockFormula.{u, v, w} hQ hlead ha RD Λ hΛ hdeg hsl hQlin j (hn j) β _ rfl)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at H
  simp only [bubbles, PowerSeries.coeff_mk] at H
  refine Eq.trans ?_ (congrArg (fun r : CycKLR k Q a β => r • m) H)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_smul]
  exact app_eq_blockElt_smul RD Λ _ ⟨β, rfl⟩ V _

end Bubble

end KleshchevMartin

end
