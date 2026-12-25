/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.KLDots

/-! # Restriction and normalization of the intertwiner in BK09 §4.3 -/

noncomputable section
namespace BrundanKleshchev.HeckeData
open Categorification KLR IsIdempotentElem.Corner Hecke

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}
  (ν : Multiset (Fin (m + 2))) (D : HeckeData m k q A ν.card) (hq : IsPrimitiveRoot q (m + 2))

variable (u v : Fin ν.card) (i : Seq ν)

/-- BK09 (4.30). The projector is already included in `ratioInv`. -/
theorem ev_P_mul_e :
    cornerVal _ (D.ev ν hq (P q (i.lbl u) (i.lbl v) u v) * D.e ν hq i) =
      if h : i.lbl u = i.lbl v then D.weightIdem hq i.1
      else (1 - q) • D.ratioInv hq u v i.1 h := by
  split
  · rename_i h
    rw [P, ite_eq_left h, map_one, one_mul, incl_e]
  · rename_i h
    have hp := congrArg (fun f => cornerVal _ (D.ev ν hq f * D.e ν hq i))
      (P_mul_sub (i.lbl u) (i.lbl v) u v hq h)
    rw [map_mul (D.ev ν hq), map_sub (D.ev ν hq), mul_assoc, sub_mul, D.ev_Y_mul_e, D.ev_Y_mul_e,
      map_mul (D.ev ν hq), map_sub (D.ev ν hq), map_one, ev_C, mul_assoc, D.ev_Y_mul_e,
      map_mul, map_sub, incl_blockX_mul, incl_blockX_mul,
      sub_mul, one_mul, smul_mul_assoc, one_mul, map_sub,
      incl_smul,
      incl_blockX_mul, incl_e, ← sub_mul] at hp
    obtain ⟨_, he, hx, _⟩ := D.XDiffInv_spec hq v u i.1 (Ne.symm h)
    have ht := congrArg (· * D.XDiffInv hq v u i.1 (Ne.symm h)) hp
    rw [mul_assoc, mul_assoc, he, hx, sub_mul, smul_mul_assoc, mul_assoc (D.X v), he,
      XDiffInv, ← mul_assoc, D.X_mul_Xinv, one_mul] at ht
    rw [map_mul, incl_e]
    rw [sub_smul, one_smul]
    exact ht

variable (r : ℕ) (hr : r + 1 < ν.card)
local notation "L" => (Fin.mk r (Nat.lt_of_succ_lt hr) : Fin ν.card)
local notation "R" => (Fin.mk (r + 1) hr : Fin ν.card)
local notation "σ" => TypeA.sadj ν.card r

/-- BK09 (4.14) for sequences of fixed content. -/
theorem phi_weight_seq :
    D.phi hq r hr * D.weightIdem hq i.1 =
      D.weightIdem hq (σ • i).1 * D.phi hq r hr := by
  rw [TypeA.sadj, dite_eq_left hr]
  exact D.phi_mul_weightIdem hq r hr i.1

/-- Summing BK09 (4.14) over a block shows that Φ commutes with its idempotent. -/
theorem phi_blockIdem : Commute (D.phi hq r hr) (D.blockIdem ν hq) := by
  unfold Commute SemiconjBy blockIdem
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun j => D.phi_weight_seq ν hq j r hr

/-- Restriction of the intertwiner Φ of BK09 (4.9) to the block. -/
def blockPhi : D.Block ν hq := D.restrictBlock ν hq _ (D.phi_blockIdem ν hq r hr)

/-- BK09 (4.14) inside the block. -/
theorem blockPhi_e : D.blockPhi ν hq r hr * D.e ν hq i =
    D.e ν hq (σ • i) * D.blockPhi ν hq r hr := by
  apply incl_injective
  rw [blockPhi, incl_restrict_mul _ (D.phi_blockIdem ν hq r hr),
    incl_mul_restrict _ (D.phi_blockIdem ν hq r hr), incl_e, incl_e, D.phi_weight_seq ν hq i r hr]

/-- BK09 (4.31) on one summand, in the ambient algebra. -/
theorem incl_blockPhi_e :
    cornerVal _ (D.blockPhi ν hq r hr * D.e ν hq i) =
      (D.T r + cornerVal _ (D.ev ν hq (P q (i.lbl L) (i.lbl R) L R))) * D.weightIdem hq i.1 := by
  rw [blockPhi, incl_restrict_mul _ (D.phi_blockIdem ν hq r hr), incl_e, add_mul, ← D.incl_e ν hq i,
    ← map_mul, D.ev_P_mul_e, incl_e]
  split
  · rename_i h
    rw [D.phi_mul_weightIdem_of_eq hq r hr i.1 h, add_mul, one_mul]
  · rename_i h
    rw [D.phi_mul_weightIdem_of_ne hq r hr i.1 h, theta, add_mul, mul_assoc,
      D.one_sub_XRatio_mul_ratioInv hq L R i.1 h, smul_mul_assoc, one_mul]

/-- The intertwiner of BK09 (4.9) acts on the block by left multiplication. -/
theorem incl_blockPhi_mul (z : D.Block ν hq) :
    cornerVal _ (D.blockPhi ν hq r hr * z) = D.phi hq r hr * cornerVal _ z :=
  incl_restrict_mul _ (D.phi_blockIdem ν hq r hr) z

/-- BK09 (4.16) inside the block. -/
theorem blockPhi_comm (t : ℕ) (ht : t + 1 < ν.card) (h : r + 1 < t) :
    Commute (D.blockPhi ν hq r hr) (D.blockPhi ν hq t ht) := by
  apply incl_injective
  rw [incl_blockPhi_mul, incl_blockPhi_mul]
  change D.phi hq r hr * (D.phi hq t ht * D.blockIdem ν hq) =
    D.phi hq t ht * (D.phi hq r hr * D.blockIdem ν hq)
  rw [← mul_assoc, D.phi_comm hq r hr t ht (.inl h), mul_assoc]

/-- The transposition in BK09 (4.14) fixes the label on a distant strand. -/
theorem sadj_lbl_of_ne (h : u.val ≠ r) (h' : u.val ≠ r + 1) :
    (TypeA.sadj ν.card r • i).lbl u = i.lbl u := by
  unfold Seq.lbl TypeA.sadj
  split
  · rw [Seq.smul_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne
      (fun eq => h (congrArg Fin.val eq)) (fun eq => h' (congrArg Fin.val eq))]
  · rw [one_smul]

/-- BK09 (4.15), (4.21) for a distant dot. -/
theorem blockPhi_y (h : u.val ≠ r) (h' : u.val ≠ r + 1) :
    Commute (D.blockPhi ν hq r hr) (D.y ν hq u) := by
  have hc : Commute (D.blockPhi ν hq r hr) (D.blockX ν hq u) := by
    apply incl_injective
    rw [incl_blockPhi_mul, incl_blockX_mul]
    change D.phi hq r hr * (D.X u * D.blockIdem ν hq) =
      D.X u * (D.phi hq r hr * D.blockIdem ν hq)
    rw [← mul_assoc, D.phi_X_comm hq r hr u u.isLt h h', mul_assoc]
  apply D.block_ext ν hq
  intro j
  rw [mul_assoc, D.y_mul_e_eq, ← mul_assoc, ((Commute.one_right _).sub_right
    (hc.smul_right _)).eq, mul_assoc, mul_assoc (D.y ν hq u), D.blockPhi_e,
    ← mul_assoc, ← mul_assoc, D.y_mul_e_eq, sadj_lbl_of_ne ν u j r h h']

private theorem incl_phi_y_e :
    cornerVal _ (D.blockPhi ν hq r hr * D.y ν hq u * D.e ν hq i) =
      D.phi hq r hr * D.weightIdem hq i.1 -
        (q ^ (i.lbl u).val)⁻¹ • (D.phi hq r hr * D.X u * D.weightIdem hq i.1) := by
  rw [mul_assoc, D.y_mul_e_eq, incl_blockPhi_mul, sub_mul, one_mul, smul_mul_assoc,
    map_sub, incl_smul, incl_blockX_mul, incl_e, mul_sub, mul_smul_comm, mul_assoc]

private theorem incl_y_phi_e :
    cornerVal _ (D.y ν hq u * D.blockPhi ν hq r hr * D.e ν hq i) =
      D.phi hq r hr * D.weightIdem hq i.1 -
        (q ^ ((σ • i).lbl u).val)⁻¹ • (D.X u * D.phi hq r hr * D.weightIdem hq i.1) := by
  rw [mul_assoc, D.blockPhi_e, ← mul_assoc, D.y_mul_e_eq, mul_assoc, ← D.blockPhi_e,
    sub_mul, one_mul, smul_mul_assoc, map_sub, incl_smul, incl_blockX_mul,
    incl_blockPhi_mul, incl_e, mul_assoc]

/-- The correction in BK09 (4.39), expressed using (4.33). -/
theorem incl_Q_e_of_eq (h : i.lbl L = i.lbl R) :
    cornerVal _ (D.ev ν hq (Q q (i.lbl L) (i.lbl R) L R) * D.e ν hq i) =
      (q ^ (i.lbl L).val)⁻¹ • ((D.X r - q • D.X (r + 1)) * D.weightIdem hq i.1) := by
  rw [Q, ite_eq_left h, map_sub (D.ev ν hq), map_add (D.ev ν hq),
    map_sub (D.ev ν hq), map_one, map_mul (D.ev ν hq), ev_C, ev_X, ev_X,
    smul_mul_assoc, one_mul, sub_mul, add_mul, sub_mul, one_mul, smul_mul_assoc,
    one_mul, smul_mul_assoc, D.y_mul_e_eq, D.y_mul_e_eq, ← h]
  simp only [sub_mul, one_mul, smul_mul_assoc, map_add, map_sub, incl_smul, incl_blockX_mul,
    incl_e]
  module

local notation "δQ" => ite (i.lbl L = i.lbl R) (D.ev ν hq (Q q (i.lbl L) (i.lbl R) L R)) 0

/-- BK09 (4.17) in dot coordinates, before normalizing Φ. -/
theorem blockPhi_y_succ :
    D.blockPhi ν hq r hr * D.y ν hq R * D.e ν hq i =
      (D.y ν hq L * D.blockPhi ν hq r hr + δQ) * D.e ν hq i := by
  have hs : (σ • i).lbl L = i.lbl R := by
    rw [TypeA.sadj, dite_eq_left hr]
    exact congrArg i.1 (Equiv.swap_apply_left L R)
  apply incl_injective
  rw [incl_phi_y_e, add_mul, map_add, incl_y_phi_e, hs, Fin.val_mk, Fin.val_mk,
    D.phi_mul_X_succ_mul_weightIdem hq r hr i.1]
  by_cases h : i.lbl L = i.lbl R
  · rw [ite_eq_left h, ite_eq_left h, D.incl_Q_e_of_eq ν hq i r hr h, h]
    simp only [sub_mul, add_mul, smul_mul_assoc]
    module
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, map_zero, add_zero]

/-- BK09 (4.18), (4.39) in dot coordinates, before normalizing Φ. -/
theorem y_succ_blockPhi :
    D.y ν hq R * D.blockPhi ν hq r hr * D.e ν hq i =
      (D.blockPhi ν hq r hr * D.y ν hq L + δQ) * D.e ν hq i := by
  have hs : (σ • i).lbl R = i.lbl L := by
    rw [TypeA.sadj, dite_eq_left hr]
    exact congrArg i.1 (Equiv.swap_apply_right L R)
  apply incl_injective
  rw [incl_y_phi_e, add_mul, map_add, incl_phi_y_e, hs, Fin.val_mk, Fin.val_mk,
    D.X_succ_mul_phi_mul_weightIdem hq r hr i.1]
  by_cases h : i.lbl L = i.lbl R
  · rw [ite_eq_left h, ite_eq_left h, D.incl_Q_e_of_eq ν hq i r hr h]
    simp only [sub_mul, add_mul, smul_mul_assoc]
    module
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, map_zero, add_zero]

end BrundanKleshchev.HeckeData
