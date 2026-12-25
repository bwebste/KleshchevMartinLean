/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Quiver
import Categorification.KLR.Symmetries

/-!
# Lifting a family of Brundan–Kleshchev generators

BK09 (1.6)–(1.15) present a block of the cyclotomic KLR algebra. We use strand `r` for
BK's strand `r + 1`. With the cyclic orientation in `Quiver.Q`, Ellis's `x` maps to
`-y` and the crossings are unchanged, including on the wrap edge. The mixed relations
`dot_cross_left` and `dot_cross_right` give (1.12) and (1.13), respectively. We compute
the divided difference in the polynomial ring before evaluating it at the negated dots.
-/

open Categorification Categorification.KLR MvPolynomial

noncomputable section

namespace BrundanKleshchev

/-- BK09 (1.15), the braid correction when the outside labels coincide and differ
from the middle label. The arguments `u, v, w` are the three consecutive BK dots. -/
def BKFamily.braidCoeff {m : ℕ} {A : Type*} [Ring A] (i j : Fin (m + 2)) (u v w : A) : A :=
  if Quiver.arrows i j = 1 then
    if Quiver.arrows j i = 1 then u - 2 * v + w else 1
  else if Quiver.arrows j i = 1 then -1 else 0

section Relations

variable {m : ℕ} {A : Type*} [Ring A] {ν : Multiset (Fin (m + 2))}
  (e : Seq ν → A) (y : Fin ν.card → A) (ψ : ℕ → A)

/-- BK09 (1.14), the quadratic relation for adjacent crossings. -/
def BKFamily.PsiSq : Prop :=
  ∀ r (h : r + 1 < ν.card) (i : Seq ν),
    let a : Fin ν.card := ⟨r, by omega⟩
    let b : Fin ν.card := ⟨r + 1, h⟩
    ψ r ^ 2 * e i = if i.lbl a = i.lbl b then 0 else
      (y b - y a) ^ Quiver.arrows (i.lbl a) (i.lbl b) *
      (y a - y b) ^ Quiver.arrows (i.lbl b) (i.lbl a) * e i

/-- BK09 (1.15), the braid relation with its correction on alternating labels. -/
def BKFamily.Braid : Prop :=
  ∀ r (h : r + 2 < ν.card) (i : Seq ν),
    let a : Fin ν.card := ⟨r, by omega⟩
    let b : Fin ν.card := ⟨r + 1, by omega⟩
    let c : Fin ν.card := ⟨r + 2, h⟩
    (ψ r * ψ (r + 1) * ψ r - ψ (r + 1) * ψ r * ψ (r + 1)) * e i =
      (if i.lbl a = i.lbl c ∧ i.lbl a ≠ i.lbl b then
        BKFamily.braidCoeff (i.lbl a) (i.lbl b) (y a) (y b) (y c) else 0) * e i

end Relations

/-- A family satisfying BK09 (1.6)–(1.15) at level one for the quiver of order `m + 2`.
Crossings are extended by zero outside the range of adjacent strands. -/
structure BKFamily (m : ℕ) (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (ν : Multiset (Fin (m + 2))) where
  /-- The orthogonal weight idempotents of BK09 (1.7). -/
  e : Seq ν → A
  /-- The commuting dots of BK09 (1.8)–(1.9), indexed by strand. -/
  y : Fin (Multiset.card ν) → A
  /-- The crossings of BK09 (1.8)–(1.15), zero when strand `r + 1` is out of range. -/
  ψ : ℕ → A
  e_eq_zero : ∀ (i : Seq ν) (h : 0 < Multiset.card ν), i.lbl ⟨0, h⟩ ≠ 0 → e i = 0
  y_zero_mul_e : ∀ (i : Seq ν) (h : 0 < Multiset.card ν),
    i.lbl ⟨0, h⟩ = 0 → y ⟨0, h⟩ * e i = 0
  e_mul_e : ∀ i j, e i * e j = if i = j then e i else 0
  sum_e : ∑ i, e i = 1
  y_mul_e : ∀ a i, y a * e i = e i * y a
  ψ_mul_e : ∀ r i, ψ r * e i = e (TypeA.sadj (Multiset.card ν) r • i) * ψ r
  ψ_eq_zero : ∀ r, Multiset.card ν ≤ r + 1 → ψ r = 0
  y_comm : ∀ a b, y a * y b = y b * y a
  ψ_mul_y : ∀ r (a : Fin (Multiset.card ν)), a.val ≠ r → a.val ≠ r + 1 →
    ψ r * y a = y a * ψ r
  ψ_comm : ∀ r s, r + 1 < s → ψ r * ψ s = ψ s * ψ r
  /-- BK09 (1.12). -/
  ψ_mul_y_succ : ∀ r (h : r + 1 < Multiset.card ν) (i : Seq ν),
    ψ r * y ⟨r + 1, h⟩ * e i =
      (y ⟨r, by omega⟩ * ψ r + if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, h⟩ then 1 else 0) * e i
  /-- BK09 (1.13). -/
  y_succ_mul_ψ : ∀ r (h : r + 1 < Multiset.card ν) (i : Seq ν),
    y ⟨r + 1, h⟩ * ψ r * e i =
      (ψ r * y ⟨r, by omega⟩ + if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, h⟩ then 1 else 0) * e i
  /-- BK09 (1.14). -/
  ψ_sq : BKFamily.PsiSq e y ψ
  /-- BK09 (1.15). -/
  braid : BKFamily.Braid e y ψ

namespace BKFamily

variable {m : ℕ} {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {ν : Multiset (Fin (m + 2))} (F : BKFamily m k A ν)

private theorem qbar_Q (i j : Fin (m + 2)) (h : i ≠ j) :
    qbar (Quiver.Q k i j) = braidCoeff i j (-X 0) (-X 1) (-X 2) := by
  apply X_sub_X_mul_left_cancel (show (0 : Fin 3) ≠ 2 by decide)
  rw [qbar_spec]
  have arrow_cases (a b : Fin (m + 2)) : Quiver.arrows a b = 0 ∨ Quiver.arrows a b = 1 := by
    unfold Quiver.arrows
    split <;> simp
  rcases arrow_cases i j with hij | hij <;> rcases arrow_cases j i with hji | hji <;>
    simp [Quiver.Q, h, braidCoeff, hij, hji]
  all_goals ring

open scoped IsMulCommutative in
private theorem exists_dotMap :
    ∃ φ : MvPolynomial (Fin (Multiset.card ν)) k →ₐ[k] A, ∀ a, φ (X a) = -F.y a := by
  let S := Algebra.adjoin k (Set.range F.y)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact F.y_comm a b)
  let z : Fin (Multiset.card ν) → S := fun a => ⟨F.y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  refine ⟨S.val.comp (aeval fun a => -z a), ?_⟩
  intro a
  rw [AlgHom.comp_apply, aeval_X, map_neg]
  rfl

private def gen : Gen ν → A
  | .idem i => F.e i
  | .dot a => -F.y a
  | .cross r => F.ψ r

private theorem eval_Q (a b : Fin (Multiset.card ν)) (i j : Fin (m + 2)) (h : i ≠ j) :
    FreeAlgebra.lift k F.gen (ncEval ![fx k ν a, fx k ν b] (Quiver.Q k i j)) =
      (F.y b - F.y a) ^ Quiver.arrows i j * (F.y a - F.y b) ^ Quiver.arrows j i := by
  obtain ⟨φ, hφ⟩ := F.exists_dotMap
  have hv : (fun t => FreeAlgebra.lift k F.gen (![fx k ν a, fx k ν b] t)) =
      fun t => φ (X (![a, b] t)) := by
    funext t
    fin_cases t <;> simp [fx, gen, hφ]
  rw [ncEval_map, hv, ncEval_algHom_X]
  simp only [Quiver.Q, ite_eq_right h, map_mul, map_pow, map_sub, rename_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, hφ, neg_sub_neg]

private theorem eval_qbar (a b c : Fin (Multiset.card ν)) (i j : Fin (m + 2)) (h : i ≠ j) :
    FreeAlgebra.lift k F.gen
      (ncEval ![fx k ν a, fx k ν b, fx k ν c] (qbar (Quiver.Q k i j))) =
      braidCoeff i j (F.y a) (F.y b) (F.y c) := by
  obtain ⟨φ, hφ⟩ := F.exists_dotMap
  have hv : (fun t => FreeAlgebra.lift k F.gen (![fx k ν a, fx k ν b, fx k ν c] t)) =
      fun t => φ (X (![a, b, c] t)) := by
    funext t
    fin_cases t <;> simp [fx, gen, hφ]
  rw [ncEval_map, hv, ncEval_algHom_X, qbar_Q i j h]
  unfold braidCoeff
  split_ifs <;> simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, map_zero, map_one,
    rename_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hφ, neg_neg]

private theorem gen_rel ⦃u v : FreeAlgebra k (Gen ν)⦄ (h : Rel k (Quiver.Q k) ν u v) :
    FreeAlgebra.lift k F.gen u = FreeAlgebra.lift k F.gen v := by
  cases h with
  | idem_mul i j => simp [fe, gen, apply_ite (FreeAlgebra.lift k F.gen), F.e_mul_e]
  | idem_sum => simp [fe, gen, F.sum_e]
  | dot_idem a i => simp [fx, fe, gen, F.y_mul_e]
  | cross_idem r i => simp [fψ, fe, gen, F.ψ_mul_e]
  | cross_zero r hr => simp [fψ, gen, F.ψ_eq_zero r hr]
  | dot_dot a b => simpa [fx, gen] using F.y_comm a b
  | cross_cross r s hrs => simp [fψ, gen, F.ψ_comm r s hrs]
  | dot_cross a r ha hb => simp [fx, fψ, gen, F.ψ_mul_y r a ha hb]
  | dot_cross_left r hr i =>
    simp only [apply_ite (FreeAlgebra.lift k F.gen), map_zero, map_mul, map_sub, fx, fψ, fe,
      FreeAlgebra.lift_ι_apply, gen, neg_mul, mul_neg, neg_sub_neg]
    rw [sub_mul, F.ψ_mul_y_succ r hr i, add_mul, add_sub_cancel_left]
    split <;> simp
  | dot_cross_right r hr i =>
    simp only [apply_ite (FreeAlgebra.lift k F.gen), map_zero, map_mul, map_sub, fx, fψ, fe,
      FreeAlgebra.lift_ι_apply, gen, neg_mul, mul_neg, neg_sub_neg]
    rw [sub_mul, F.y_succ_mul_ψ r hr i, add_mul, add_sub_cancel_left]
    split <;> simp
  | cross_sq r hr i =>
    rw [apply_ite (FreeAlgebra.lift k F.gen), map_zero, map_mul, map_mul, map_mul]
    simp only [fe, fψ, FreeAlgebra.lift_ι_apply, gen, ← pow_two, F.ψ_sq r hr i]
    split
    · rfl
    · next h => rw [F.eval_Q _ _ _ _ h]
  | braid r hr i =>
    rw [apply_ite (FreeAlgebra.lift k F.gen), map_zero]
    simp only [map_mul, map_sub, fe, fψ, FreeAlgebra.lift_ι_apply, gen, F.braid r hr i]
    split
    · next h => rw [F.eval_qbar _ _ _ _ _ h.2]
    · exact zero_mul _

private def liftR : KLRAlgebra k (Quiver.Q k) ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k F.gen, F.gen_rel⟩

private theorem liftR_mk (u : FreeAlgebra k (Gen ν)) :
    F.liftR (KLRAlgebra.mk k (Quiver.Q k) ν u) = FreeAlgebra.lift k F.gen u :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

private theorem liftR_cycElt (i : Seq ν) :
    F.liftR (KLRAlgebra.cycElt (Quiver.Q k) (Quiver.a k) i) = 0 := by
  by_cases h : 0 < Multiset.card ν
  · rw [KLRAlgebra.cycElt_of_pos _ _ _ h]
    by_cases hi : i.lbl ⟨0, h⟩ = 0
    · simp [Quiver.a, hi, KLRAlgebra.x, KLRAlgebra.e, liftR_mk, fx, fe, gen,
        F.y_zero_mul_e i h hi]
    · simp [Quiver.a, hi, KLRAlgebra.e, liftR_mk, fe, gen, F.e_eq_zero i h hi]
  · simp [KLRAlgebra.cycElt, h]

/-- BK09 (1.6)–(1.15) induce an algebra map from the level-one cyclotomic block. -/
def lift : CycKLR k (Quiver.Q k) (Quiver.a k) ν →ₐ[k] A :=
  CycKLR.lift F.liftR F.liftR_cycElt

/-- The lift preserves the idempotents of BK09 (1.7). -/
@[simp] theorem lift_e (i : Seq ν) :
    F.lift (CycKLR.mk k (Quiver.Q k) (Quiver.a k) ν (KLRAlgebra.e i)) = F.e i := by
  simp [lift, KLRAlgebra.e, liftR_mk, fe, gen]

/-- The lift sends Ellis's dot to the negative of the dot of BK09 (1.9). -/
@[simp] theorem lift_x (a : Fin (Multiset.card ν)) :
    F.lift (CycKLR.mk k (Quiver.Q k) (Quiver.a k) ν (KLRAlgebra.x a)) = -F.y a := by
  simp [lift, KLRAlgebra.x, liftR_mk, fx, gen]

/-- The lift preserves the crossings of BK09 (1.8). -/
@[simp] theorem lift_ψ (r : ℕ) :
    F.lift (CycKLR.mk k (Quiver.Q k) (Quiver.a k) ν (KLRAlgebra.ψ r)) = F.ψ r := by
  simp [lift, KLRAlgebra.ψ, liftR_mk, fψ, gen]

/-- The image of the lift contains the subalgebra generated by the dots of BK09 (1.9). -/
theorem adjoin_y_le_range_lift : Algebra.adjoin k (Set.range F.y) ≤ F.lift.range := by
  apply Algebra.adjoin_le
  rintro _ ⟨a, rfl⟩
  apply (AlgHom.mem_range _).mpr
  refine ⟨-CycKLR.mk k (Quiver.Q k) (Quiver.a k) ν (KLRAlgebra.x a), ?_⟩
  rw [map_neg, lift_x, neg_neg]

end BKFamily
end BrundanKleshchev
