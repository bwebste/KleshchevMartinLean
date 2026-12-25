/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.Basic
import KleshchevMartin.Crystal.Defect
import KleshchevMartin.Bubbles.LastStrand
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Nonnegative defect by induction on block height

For `thm:main`, we show that the defect in `eq:defect` is nonnegative on each nonzero
block. Removing a maximal string of one colour reduces the height without increasing
the defect, by the nonnegativity of `φ` in `thm:crystal`.
-/

open CategoryTheory Limits Categorification KLR KLR.CyclotomicAction TwoRep
open KLRAlgebra InductionAlong
open scoped ZeroObject

namespace KleshchevMartin
open Crystal KleshchevMartin.DividedPowers

universe u v w t

section
variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  {C : QuantumGroup.CartanDatum I} {X Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X) (i : I)
  {β : Multiset I} (D : ModuleCat.{max (max u v) w} (CycKLR k Q a β))

private abbrev Fiber (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
    (x : X) := ∀ δ : WeightBlocks RD Λ x,
  ModuleCat.{max (max u v) w} (CycKLR k Q a δ.val)

private lemma transport_zero {x y : X} (e : x = y) (N : Fiber.{u,v,w,t} RD Λ Q a x)
    (P : Multiset I → Prop) :
    (∀ δ : WeightBlocks RD Λ y, P δ.val →
      IsZero (((Pi.eqToEquivalence (Fiber.{u,v,w,t} RD Λ Q a) e).functor.obj N) δ)) ↔
    ∀ δ, P δ.val → IsZero (N δ) := by
  subst y
  rfl

private lemma restrict_zero (m : ℕ) (x : X) (P : Multiset I → Prop) :
    (∀ δ : WeightBlocks RD Λ x, P δ.val → IsZero (restrictPow RD Λ i D (m+1) x δ)) ↔
    ∀ δ : WeightBlocks RD Λ (x + RD.iX i - RD.iX i), P δ.val →
      IsZero ((globalF.{u,v,w} Q a RD Λ i (sub_add_cancel (x + RD.iX i) _)).obj.obj
        (restrictPow RD Λ i D m (x + RD.iX i)) δ) := by
  rw [show restrictPow RD Λ i D (m+1) =
    (restriction Q a RD Λ i).obj (restrictPow RD Λ i D m) from
      Function.iterate_succ_apply' _ _ _]
  exact transport_zero.{u,v,w,t} RD Λ (Q := Q) (a := a) (add_sub_cancel_right x _) _ P

private lemma initial (x : X) (δ : WeightBlocks RD Λ x) :
    restrictPow RD Λ i D 0 x δ = if h : β = δ.val then h ▸ D else 0 := rfl

private lemma support (m : ℕ) (x : X) (δ : WeightBlocks RD Λ x)
    (h : Multiset.replicate m i + δ.val ≠ β) :
    IsZero (restrictPow RD Λ i D m x δ) := by
  induction m generalizing x with
  | zero =>
    simp only [Multiset.replicate_zero, zero_add] at h
    rw [initial, dite_eq_right (Ne.symm h)]
    exact isZero_zero _
  | succ m ih =>
    apply (restrict_zero RD Λ i D m x (fun b => Multiset.replicate (m+1) i + b ≠ β)).2 _ δ h
    intro b hb
    let e := sub_add_cancel (x + RD.iX i) (RD.iX i)
    exact (resBlock Q a RD Λ i e b _ rfl).map_isZero
      (ih _ (blockSucc RD Λ i e b) (by
        rw [blockSucc_val, ← add_assoc, add_comm _ ({i} : Multiset I),
          Multiset.singleton_add]
        exact hb))

/-- A nonzero module at positive height has an active colour (`thm:main`). -/
lemma exists_pos_eps (hβ : β ≠ 0) (hD : ¬ IsZero D) :
    ∃ j, 0 < eps RD Λ j D := by
  by_contra! hn
  apply hD
  apply (IsZero.iff_id_eq_zero _).2
  ext z
  change z = 0
  have hz : z = ∑ s : KLR.Seq β, CycKLR.mk k Q a β (e s) • z := by
    rw [← Finset.sum_smul, ← map_sum, sum_e, map_one, one_smul]
  rw [hz]
  refine Finset.sum_eq_zero fun s _ => ?_
  obtain ⟨j, γ, h, hs⟩ := exists_e_mul_lastIncl_one Q hβ s
  subst β
  have H := (eps_eq_zero_iff RD Λ j D).1 (Nat.eq_zero_of_le_zero (hn j))
  let x := blockWeight RD Λ γ
  let b : WeightBlocks RD Λ (x + RD.iX j - RD.iX j) := ⟨γ, (add_sub_cancel_right x _).symm⟩
  have H' := (restrict_zero RD Λ j D 0 x (fun _ => True)).1
    (fun δ _ => (IsZero.iff_id_eq_zero _).2 (congrFun (congrFun
      ((IsZero.iff_id_eq_zero _).1 H) x) δ)) b trivial
  let f := lastEmb Q a j (show {j} + γ = {j} + γ from rfl)
  change IsZero ((res Q a j (β := γ) rfl).obj
    (restrictPow RD Λ j D 0 _ (blockSucc RD Λ j (sub_add_cancel (x + RD.iX j) _) b))) at H'
  have h0 : restrictPow RD Λ j D 0 _ (blockSucc RD Λ j (sub_add_cancel (x + RD.iX j) _) b) = D := by
    rw [initial]
    simp [b]
    rfl
  rw [h0] at H'
  have : Subsingleton (Res f D) := ModuleCat.isZero_iff_subsingleton.mp H'
  let y : Res f D := Res.mk (f 1 • z) (by rw [← mul_smul, unit_mul_unit])
  have hy : f 1 • z = 0 := congrArg Res.val (Subsingleton.elim y 0)
  have he : CycKLR.mk k Q a _ (e s) * f 1 = CycKLR.mk k Q a _ (e s) := by
    unfold f
    rw [← map_one (CycKLR.mk k Q a γ), lastEmb_mk, ← map_mul, hs]
  rw [← he, mul_smul, hy, smul_zero]

private lemma lower_block (hD : ¬ IsZero D) :
    ∃ γ, Multiset.replicate (eps RD Λ i D) i + γ = β ∧
      Nontrivial (CycKLR k Q a γ) := by
  by_contra hn
  apply not_isZero_restrictPow_eps RD Λ i D hD
  apply (IsZero.iff_id_eq_zero _).2
  refine funext fun x => funext fun δ => (IsZero.iff_id_eq_zero
    (restrictPow RD Λ i D (eps RD Λ i D) x δ)).1 ?_
  by_cases h : Multiset.replicate (eps RD Λ i D) i + δ.val = β
  · apply ModuleCat.isZero_iff_subsingleton.mpr
    by_contra! ht
    exact hn ⟨δ.val, h, Module.nontrivial _ (restrictPow RD Λ i D (eps RD Λ i D) x δ)⟩
  exact support RD Λ i D _ x δ h

private lemma bound (hphi : ∀ (γ : Multiset I) (D : ModuleCat.{max u v} (CycKLR k Q a γ)),
    Simple D → ∀ j, 0 ≤ phi RD Λ j D) (γ : Multiset I)
    (hγ : Nontrivial (CycKLR k Q a γ)) : 0 ≤ twiceDefect RD Λ γ := by
  by_cases hz : γ = 0
  · simp [hz, twiceDefect]
  let R := CycKLR k Q a γ
  obtain ⟨L, hL⟩ := IsCoatomic.exists_coatom (α := Submodule R R)
  let S := ModuleCat.of R (R ⧸ L)
  have : Simple S := (simple_iff_isSimpleModule' S).mpr (isSimpleModule_iff_isCoatom.mpr hL)
  obtain ⟨j, hj⟩ := exists_pos_eps RD Λ S hz (Simple.not_isZero S)
  obtain ⟨δ, he, hd⟩ := lower_block RD Λ j S (Simple.not_isZero S)
  have hc := congrArg Multiset.card he
  rw [Multiset.card_add, Multiset.card_replicate] at hc
  have hlt : δ.card < γ.card := by omega
  have ih := bound hphi δ hd
  let m := eps RD Λ j S
  have hm : Multiset.replicate m j ≤ γ := le_trans le_self_add he.le
  have eq := twiceDefect_sub_replicate RD Λ γ j m (Multiset.le_count_iff_replicate_le.mpr hm)
  have sub : γ - Multiset.replicate m j = δ := by rw [← he, add_tsub_cancel_left]
  rw [sub] at eq
  have hp := hphi γ S inferInstance j
  unfold phi blockWeight at hp
  rw [neg_sub, add_comm] at hp
  rw [mul_neg, neg_mul, ← sub_eq_add_neg] at eq
  exact le_trans ih (eq.le.trans (sub_le_self _
    (mul_nonneg (mul_nonneg (C.dot_self_pos j).le (Int.natCast_nonneg m)) hp)))
termination_by γ.card

/-- Nonnegativity in the Defect subsection (`eq:defect`), using only the φ inequality
from `thm:crystal` (Brundan–Davidson, *Categorical Actions and Crystals*,
arXiv:1603.08938v2, Theorem 4.31, normality and (1)) as an explicit premise. -/
theorem twiceDefect_nonneg
    (hphi : ∀ (γ : Multiset I) (D : ModuleCat.{max u v} (CycKLR k Q a γ)),
      Simple D → ∀ j, 0 ≤ phi RD Λ j D)
    (hD : ¬ IsZero D) : 0 ≤ twiceDefect RD Λ β := by
  have : Nontrivial D := not_subsingleton_iff_nontrivial.mp
    (fun h => hD (ModuleCat.isZero_iff_subsingleton.mpr h))
  exact bound RD Λ hphi β (Module.nontrivial _ D)

end

end KleshchevMartin
