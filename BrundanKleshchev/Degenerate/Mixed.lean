/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.KLGenerators

/-!
# The mixed relations for BK09 Theorem 3.2

Project to one weight and use (3.14) to read off the shifted residue on the
other side of the intertwiner. The correction on equal labels is exactly
the factor (3.27), before normalizing the crossing.
-/

noncomputable section

open Categorification Categorification.KLR Categorification.TypeA MvPowerSeries

namespace BrundanKleshchev.DegenerateData

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] [CharP k (m + 2)]
  {ν : Multiset (Fin (m + 2))} (D : DegenerateData m k A ν.card)

variable (r : ℕ) (hr : r + 1 < ν.card)

variable (i : Seq ν)

/-- BK09 Theorem 3.2, (1.8). -/
theorem ψ_mul_e :
    D.ψ r * D.e i = D.e (sadj ν.card r • i) * D.ψ r := by
  by_cases h : r + 1 < ν.card
  · apply D.ext_e
    intro j
    rw [mul_assoc, D.e_mul_e, mul_assoc, D.ψ_mul_e_eq j r h,
      mul_assoc, qInv, D.evalY_e, ← mul_assoc (D.blockPhi r h), D.blockPhi_mul_e,
      ← mul_assoc, ← mul_assoc, D.e_mul_e]
    simp only [smul_left_cancel_iff]
    split
    · subst j
      rw [D.ψ_mul_e_eq i r h, mul_assoc, qInv, D.evalY_e, ← mul_assoc, D.blockPhi_mul_e]
    · simp
  · simp [D.ψ_eq_zero r (by omega)]

private theorem phi_y_val (a : Fin ν.card) :
    (D.blockPhi r hr * D.y a * D.e i).val =
      D.phi r hr * D.x a * D.weightIdem i.val -
      algebraMap k A ((i.lbl a).val : k) * (D.phi r hr * D.weightIdem i.val) := by
  rw [mul_assoc, D.y_mul_e_eq, blockPhi_mul_val, shifted_mul_val, val_e,
    ← mul_assoc, mul_sub, ← Algebra.commutes, sub_mul, mul_assoc (algebraMap k A _)]

private theorem y_phi_val (a : Fin ν.card) :
    (D.y a * D.blockPhi r hr * D.e i).val =
      D.x a * D.phi r hr * D.weightIdem i.val -
      algebraMap k A ((i.lbl (sadj ν.card r a)).val : k) * (D.phi r hr * D.weightIdem i.val) := by
  rw [mul_assoc, D.blockPhi_mul_e, ← mul_assoc, D.y_mul_e_eq, mul_assoc, ← D.blockPhi_mul_e,
    shifted_mul_val, blockPhi_mul_val, val_e, sub_mul, ← mul_assoc]
  simp only [Seq.lbl, Seq.smul_apply, ← Equiv.Perm.inv_def, sadj_inv]

/-- BK09 (3.15) in the dot coordinates of (3.21). -/
theorem blockPhi_y (a : Fin ν.card) (ha : a.val ≠ r) (ha' : a.val ≠ r + 1) :
    D.blockPhi r hr * D.y a = D.y a * D.blockPhi r hr := by
  apply D.ext_e
  intro j
  apply Corner.ext
  rw [D.phi_y_val, D.y_phi_val, sadj_apply_of_ne a ha ha', D.phi_x_comm r hr a a.isLt ha ha']

private theorem blockPhi_y_succ :
    D.blockPhi r hr * D.y ⟨r + 1, hr⟩ * D.e i =
      D.y ⟨r, by omega⟩ * D.blockPhi r hr * D.e i +
        if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩ then
          D.q ⟨r, by omega⟩ ⟨r + 1, hr⟩ i * D.e i else 0 := by
  apply Corner.ext
  rw [D.phi_y_val, Corner.val_add, D.y_phi_val, sadj_apply_left hr,
    D.phi_mul_x_succ_mul_weightIdem r hr i.val]
  by_cases h : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩
  · rw [ite_eq_left h, ite_eq_left h, D.q_mul_e_of_eq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h]
    noncomm_ring
  · rw [ite_eq_right h, ite_eq_right h, Corner.val_zero, add_zero]

private theorem y_succ_blockPhi :
    D.y ⟨r + 1, hr⟩ * D.blockPhi r hr * D.e i =
      D.blockPhi r hr * D.y ⟨r, by omega⟩ * D.e i +
        if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩ then
          D.q ⟨r, by omega⟩ ⟨r + 1, hr⟩ i * D.e i else 0 := by
  apply Corner.ext
  rw [D.y_phi_val, Corner.val_add, D.phi_y_val, sadj_apply_right hr,
    D.x_succ_mul_phi_mul_weightIdem r hr i.val]
  by_cases h : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩
  · rw [ite_eq_left h, ite_eq_left h, D.q_mul_e_of_eq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h]
    noncomm_ring
  · rw [ite_eq_right h, ite_eq_right h, Corner.val_zero, add_zero]

private theorem ψ_y_e (a : Fin ν.card) :
    D.ψ r * D.y a * D.e i =
      D.blockPhi r hr * D.y a * D.e i * D.qInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i := by
  rw [mul_assoc, D.y_mul_e, ← mul_assoc, D.ψ_mul_e_eq i r hr, mul_assoc, ← D.y_mul_e,
    mul_assoc, qInv, ← mul_assoc _ (D.y a), D.evalY_y, mul_assoc (D.y a), D.evalY_e]
  simp only [mul_assoc]

private theorem y_ψ_e (a : Fin ν.card) :
    D.y a * D.ψ r * D.e i =
      D.y a * D.blockPhi r hr * D.e i * D.qInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i := by
  rw [mul_assoc, D.ψ_mul_e_eq i r hr, mul_assoc, qInv, D.evalY_e]
  simp only [mul_assoc]

private theorem correction_qInv :
    (if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩ then
          D.q ⟨r, by omega⟩ ⟨r + 1, hr⟩ i * D.e i else 0) *
        D.qInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i =
      (if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩ then 1 else 0) * D.e i := by
  split
  · rw [mul_assoc, show D.e i * D.qInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i =
        D.qInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i * D.e i from
          (D.evalY_e _ i).symm, ← mul_assoc, D.q_mul_qInv]
  · simp

/-- BK09 Theorem 3.2, (1.12). -/
theorem ψ_mul_y_succ :
    D.ψ r * D.y ⟨r + 1, hr⟩ * D.e i =
      (D.y ⟨r, by omega⟩ * D.ψ r +
        if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩ then 1 else 0) * D.e i := by
  rw [D.ψ_y_e r hr, add_mul, D.y_ψ_e r hr, D.blockPhi_y_succ, add_mul, D.correction_qInv]

/-- BK09 Theorem 3.2, (1.13). -/
theorem y_succ_mul_ψ :
    D.y ⟨r + 1, hr⟩ * D.ψ r * D.e i =
      (D.ψ r * D.y ⟨r, by omega⟩ +
        if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩ then 1 else 0) * D.e i := by
  rw [D.y_ψ_e r hr, add_mul, D.ψ_y_e r hr, D.y_succ_blockPhi, add_mul, D.correction_qInv]

/-- BK09 Theorem 3.2, (1.10). -/
theorem ψ_mul_y (a : Fin ν.card) (ha : a.val ≠ r) (ha' : a.val ≠ r + 1) :
    D.ψ r * D.y a = D.y a * D.ψ r := by
  by_cases h : r + 1 < ν.card
  · apply D.ext_e
    intro j
    rw [D.ψ_y_e r h, D.y_ψ_e r h, D.blockPhi_y r h a ha ha']
  · simp [D.ψ_eq_zero r (by omega)]

end BrundanKleshchev.DegenerateData
