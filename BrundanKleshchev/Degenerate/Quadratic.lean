/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.Mixed

/-!
# The quadratic relation in BK09 Theorem 3.2

Clear the two invertible normalizing factors in (3.34). For equal labels,
moving (3.27) through the crossing contributes two copies of the intertwiner,
exactly the equal-label term of (3.19). For distinct labels, (2.6) simply
swaps the variables, leaving the product of (3.28).
-/

noncomputable section

open Categorification Categorification.KLR Categorification.TypeA MvPowerSeries

namespace BrundanKleshchev.DegenerateData

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A]

variable [CharP k (m + 2)] {ν : Multiset (Fin (m + 2))}
  (D : DegenerateData m k A ν.card) (r : ℕ) (hr : r + 1 < ν.card) (i : Seq ν)

section

local notation "a" => (Fin.mk r (Nat.lt_trans (Nat.lt_succ_self r) hr) : Fin ν.card)
local notation "b" => (Fin.mk (r + 1) hr : Fin ν.card)

private theorem q_mul_ψ_mul_e :
    D.q a b (sadj ν.card r • i) * D.ψ r * D.e i =
      D.ψ r * D.q b a i * D.e i + if i.lbl a = i.lbl b then D.e i + D.e i else 0 := by
  have hl := D.ψ_mul_y_succ r hr i
  have hr' := D.y_succ_mul_ψ r hr i
  have hs : D.q a b (sadj ν.card r • i) = D.evalY (qSeries k a b (i.lbl b) (i.lbl a)) := by
    simp only [q, Seq.lbl, Seq.smul_apply, ← Equiv.Perm.inv_def, sadj_inv,
      sadj_apply_left hr, sadj_apply_right hr]
  rw [hs, q]
  by_cases h : i.lbl a = i.lbl b
  · rw [ite_eq_left h] at hl hr' ⊢
    rw [qSeries_of_eq k _ _ _ _ h.symm, map_sub, map_add, map_one, evalY_X, evalY_X,
      qSeries_of_eq k _ _ _ _ h.symm, map_sub, map_add, map_one, evalY_X, evalY_X]
    simp only [sub_mul, add_mul, one_mul, mul_sub, mul_add, mul_one] at hl hr' ⊢
    rw [hl, hr']
    abel
  · rw [ite_eq_right h, add_zero] at hl hr' ⊢
    have ht := evalNil_mul_psi_of_ne r hr (y := D.y) (fun u v _ => D.y_comm u v)
      D.y_nilpotent (e := D.e i) (ψ := D.ψ r) (fun t => (D.y_mul_e t i).symm)
      (D.ψ_mul_y r) hl hr' (qSeries k a b (i.lbl b) (i.lbl a))
    rw [rename_qSeries, Equiv.swap_apply_left, Equiv.swap_apply_right] at ht
    exact ht

private theorem ψ_mul_e_mul_q :
    D.ψ r * D.e i * D.q a b i = D.blockPhi r hr * D.e i := by
  rw [D.ψ_mul_e_eq i r hr, mul_assoc, show D.e i * D.q a b i = D.q a b i * D.e i from
    (D.evalY_e _ i).symm, ← mul_assoc, mul_assoc _ (D.qInv a b i), D.qInv_mul_q, mul_one]

-- BK09 (3.34) with both factors moved to the right.
private theorem blockPhi_sq_mul_e :
    D.blockPhi r hr ^ 2 * D.e i =
      D.ψ r ^ 2 * D.e i * D.q b a i * D.q a b i +
        if i.lbl a = i.lbl b then
          D.blockPhi r hr * D.e i + D.blockPhi r hr * D.e i else 0 := by
  have ht : D.blockPhi r hr * (D.ψ r * D.e i) =
      D.ψ r * (D.q a b (sadj ν.card r • i) * D.ψ r * D.e i) := by
    rw [D.ψ_mul_e, ← mul_assoc, ← D.ψ_mul_e_mul_q, mul_assoc (D.q a b _),
      D.ψ_mul_e r i, ← mul_assoc (D.q a b _), q, D.evalY_e]
    simp only [mul_assoc]
  rw [sq, mul_assoc, ← D.ψ_mul_e_mul_q, ← mul_assoc, ht, D.q_mul_ψ_mul_e,
    mul_add, add_mul, mul_assoc (D.ψ r) (D.q b a i),
    show D.q b a i * D.e i = D.e i * D.q b a i from D.evalY_e _ i, sq]
  simp only [← mul_assoc]
  split
  · rw [mul_add, add_mul, D.ψ_mul_e_mul_q]
  · rw [mul_zero, zero_mul]

end

-- Evaluate (3.28) and include the projector in the square as in (3.25).
private theorem q_product_mul_e (a b : Fin ν.card) (h : i.lbl a ≠ i.lbl b) :
    (D.y b - D.y a) ^ Quiver.arrows (i.lbl a) (i.lbl b) *
      (D.y a - D.y b) ^ Quiver.arrows (i.lbl b) (i.lbl a) * D.e i *
        D.q b a i * D.q a b i = D.e i - (D.p a b i * D.e i) ^ 2 := by
  have hp := qSeries_product k a b (i.lbl a) (i.lbl b) h
  rw [mul_comm, mul_comm (qSeries k a b _ _), ← mul_assoc] at hp
  have hv := congrArg D.evalY hp
  simp only [map_mul, map_pow, map_sub, map_one, evalY_X] at hv
  have hc : Commute (D.p a b i) (D.e i) := D.evalY_e _ i
  rw [hc.mul_pow, sq (D.e i), D.e_mul_e, ite_eq_left rfl, q, q,
    mul_assoc _ (D.e i), ← D.evalY_e, ← mul_assoc, mul_assoc _ (D.e i),
    ← D.evalY_e, ← mul_assoc, hv, sub_mul, one_mul]
  rfl

private theorem isUnit_q (a b : Fin ν.card) : IsUnit (D.q a b i) :=
  ⟨⟨_, _, D.q_mul_qInv a b i, D.qInv_mul_q a b i⟩, rfl⟩

/-- BK09 Theorem 3.2, (1.14), with the arrow multiplicities of `LiftBK`. -/
theorem ψ_sq :
    let a : Fin ν.card := ⟨r, by omega⟩
    let b : Fin ν.card := ⟨r + 1, hr⟩
    D.ψ r ^ 2 * D.e i = if i.lbl a = i.lbl b then 0 else
      (D.y b - D.y a) ^ Quiver.arrows (i.lbl a) (i.lbl b) *
      (D.y a - D.y b) ^ Quiver.arrows (i.lbl b) (i.lbl a) * D.e i := by
  intro a b
  apply (D.isUnit_q i b a).mul_right_cancel
  apply (D.isUnit_q i a b).mul_right_cancel
  have hs := D.blockPhi_sq_mul_e r hr i
  have hv : (D.blockPhi r hr ^ 2 * D.e i).val = D.phi r hr ^ 2 * D.weightIdem i.val := by
    rw [sq, mul_assoc, blockPhi_mul_val, blockPhi_mul_val, val_e, ← mul_assoc, sq]
  rw [D.phi_sq_mul_weightIdem] at hv
  split
  · next h =>
    rw [ite_eq_left h] at hs
    rw [dite_eq_left h, two_mul, add_mul] at hv
    rw [zero_mul, zero_mul]
    apply add_right_cancel (b := D.blockPhi r hr * D.e i + D.blockPhi r hr * D.e i)
    rw [← hs, zero_add]
    apply Corner.ext
    rw [hv, Corner.val_add, blockPhi_mul_val, val_e]
  · next h =>
    rw [ite_eq_right h, add_zero] at hs
    rw [dite_eq_right h] at hv
    rw [← hs, D.q_product_mul_e i a b h]
    apply Corner.ext
    rw [hv, Corner.val_sub, val_e, sq (D.p a b i * D.e i), Corner.val_mul,
      D.p_mul_e_of_ne a b i h, sq]

end BrundanKleshchev.DegenerateData
