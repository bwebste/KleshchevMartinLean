/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.KLGenerators

/-! # The quadratic relation in BK09 Theorem 4.2

Clear the two invertible series in (4.40). On distinct labels (2.6) swaps the
variables, leaving the product in (4.34). On equal labels the mixed relations
contribute the term `(1 + q) • (Φ * e(i))` from (4.19).
-/

noncomputable section
namespace BrundanKleshchev.HeckeData
open Categorification KLR IsIdempotentElem.Corner Hecke MvPowerSeries

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}
  (ν : Multiset (Fin (m + 2))) (D : HeckeData m k q A ν.card) (hq : IsPrimitiveRoot q (m + 2))
  (r : ℕ) (hr : r + 1 < ν.card) (i : Seq ν)

local notation "L" => (Fin.mk r (Nat.lt_of_succ_lt hr) : Fin ν.card)
local notation "R" => (Fin.mk (r + 1) hr : Fin ν.card)
local notation "σ" => TypeA.sadj ν.card r
local notation "Qi" => Q q (i.lbl L) (i.lbl R) L R
local notation "Qr" => Q q (i.lbl R) (i.lbl L) R L
local notation "Pi" => P q (i.lbl L) (i.lbl R) L R

-- One factor of (4.19), expressed using (4.30).
private theorem incl_ev_q_add_P (u v : Fin ν.card) (h : i.lbl u ≠ i.lbl v) :
    cornerVal _ (D.ev ν hq (C q + P q (i.lbl u) (i.lbl v) u v) * D.e ν hq i) =
      (D.X v - q • D.X u) * D.XDiffInv hq v u i.1 h.symm := by
  rw [map_add (D.ev ν hq), add_mul, map_add, ev_C, smul_mul_assoc, one_mul, incl_smul,
    incl_e, D.ev_P_mul_e, dite_eq_right h, D.sub_smul_mul_XDiffInv,
    ← D.one_sub_XRatio_mul_ratioInv hq u v i.1 h]
  simp only [sub_mul, one_mul, smul_mul_assoc]
  module

private theorem blockPhi_sq_e_of_ne (h : i.lbl L ≠ i.lbl R) :
    D.blockPhi ν hq r hr ^ 2 * D.e ν hq i =
      D.ev ν hq ((1 - Pi) * (C q + Pi)) * D.e ν hq i := by
  have hp : 1 - Pi = C q + P q (i.lbl R) (i.lbl L) R L := by
    have hs := P_add_reverse _ _ L R hq h
    rw [← sub_eq_iff_eq_add'.mpr hs.symm]
    abel
  have he (f g : MvPowerSeries (Fin ν.card) k) :
      D.ev ν hq (f * g) * D.e ν hq i =
        D.ev ν hq f * D.e ν hq i * (D.ev ν hq g * D.e ν hq i) := by
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc (D.e ν hq i), (D.e_ev ν hq i g).eq,
      mul_assoc (D.ev ν hq g), D.e_mul_e, ite_eq_left rfl]
  apply incl_injective
  rw [hp, mul_comm _ (C q + Pi), he, map_mul (cornerVal _)
    (D.ev ν hq _ * D.e ν hq i) (D.ev ν hq _ * D.e ν hq i),
    D.incl_ev_q_add_P ν hq i L R h, D.incl_ev_q_add_P ν hq i R L h.symm,
    sq, mul_assoc, incl_blockPhi_mul, incl_blockPhi_mul, incl_e, ← mul_assoc, ← sq,
    D.phi_sq_mul_weightIdem, dite_eq_right h]

-- Move the numerator through the crossing before cancelling the two units.
private theorem ev_Q_mul_ψ_e :
    D.ev ν hq (Q q (i.lbl R) (i.lbl L) L R) * D.ψ ν hq r * D.e ν hq i =
      D.ψ ν hq r * D.ev ν hq Qr * D.e ν hq i +
        if i.lbl L = i.lbl R then (1 + q) • D.e ν hq i else 0 := by
  have hl := D.ψ_mul_y_succ ν hq r hr i
  have hr' := D.y_succ_mul_ψ ν hq r hr i
  by_cases h : i.lbl L = i.lbl R
  · rw [ite_eq_left h, add_mul, one_mul] at hl hr'
    rw [ite_eq_left h, add_smul (1 : k) q (D.e ν hq i), one_smul,
      Q, ite_eq_left h.symm, Q, ite_eq_left h.symm]
    simp only [map_sub, map_add, map_one, map_mul, ev_C, ev_X, smul_mul_assoc, one_mul,
      sub_mul, add_mul, mul_sub, mul_add, mul_one, mul_smul_comm, hl, hr', smul_add]
    abel
  · rw [ite_eq_right h, add_zero] at hl hr' ⊢
    have ht := evalNil_mul_psi_of_ne r hr (y := D.y ν hq)
      (fun u v _ => D.y_comm ν hq u v) (D.y_nilpotent ν hq)
      (e := D.e ν hq i) (ψ := D.ψ ν hq r) (fun t => (D.y_mul_e ν hq t i).symm)
      (D.ψ_mul_y ν hq r) hl hr' (Q q (i.lbl R) (i.lbl L) L R)
    rw [rename_Q, Equiv.swap_apply_left, Equiv.swap_apply_right] at ht
    exact ht

/-- BK09 (4.38) after clearing the unit on one weight. -/
theorem ψ_e_mul_ev_Q :
    D.ψ ν hq r * D.e ν hq i * D.ev ν hq Qi = D.blockPhi ν hq r hr * D.e ν hq i := by
  rw [D.ψ_e ν hq r hr, mul_assoc, (D.e_ev ν hq i _).eq, ← mul_assoc,
    mul_assoc _ (D.ev ν hq Qi⁻¹), ← map_mul, MvPowerSeries.inv_mul_cancel _
      (constantCoeff_Q _ _ L R hq), map_one, mul_one]

-- BK09 (4.40) after clearing both denominators.
private theorem blockPhi_sq_e :
    D.blockPhi ν hq r hr ^ 2 * D.e ν hq i =
      D.ψ ν hq r ^ 2 * D.e ν hq i * D.ev ν hq Qr * D.ev ν hq Qi +
        if i.lbl L = i.lbl R then (1 + q) • (D.blockPhi ν hq r hr * D.e ν hq i) else 0 := by
  have ht : D.blockPhi ν hq r hr * (D.ψ ν hq r * D.e ν hq i) =
      D.ψ ν hq r * (D.ev ν hq (Q q (i.lbl R) (i.lbl L) L R) * D.ψ ν hq r * D.e ν hq i) := by
    have hl : (σ • i).lbl L = i.lbl R := by
      rw [TypeA.sadj, dite_eq_left hr]
      exact congrArg i.1 (Equiv.swap_apply_left L R)
    have hr' : (σ • i).lbl R = i.lbl L := by
      rw [TypeA.sadj, dite_eq_left hr]
      exact congrArg i.1 (Equiv.swap_apply_right L R)
    rw [D.ψ_mul_e, ← mul_assoc, ← D.ψ_e_mul_ev_Q, hl, hr',
      mul_assoc (D.ev ν hq _), D.ψ_mul_e ν hq r i, ← mul_assoc (D.ev ν hq _),
      ← (D.e_ev ν hq (σ • i) _).eq]
    simp only [mul_assoc]
  rw [sq, mul_assoc, ← D.ψ_e_mul_ev_Q, ← mul_assoc, ht, D.ev_Q_mul_ψ_e, mul_add, add_mul,
    mul_assoc (D.ψ ν hq r) (D.ev ν hq Qr), ← (D.e_ev ν hq i Qr).eq, sq]
  simp only [← mul_assoc]
  split
  · rw [mul_smul_comm, smul_mul_assoc, D.ψ_e_mul_ev_Q]
  · rw [mul_zero, zero_mul]

/-- BK09 Theorem 4.2, relation (1.14), with the arrow multiplicities of `LiftBK`. -/
theorem ψ_sq :
    let a : Fin ν.card := ⟨r, by omega⟩
    let b : Fin ν.card := ⟨r + 1, hr⟩
    D.ψ ν hq r ^ 2 * D.e ν hq i = if i.lbl a = i.lbl b then 0 else
      (D.y ν hq b - D.y ν hq a) ^ Quiver.arrows (i.lbl a) (i.lbl b) *
      (D.y ν hq a - D.y ν hq b) ^ Quiver.arrows (i.lbl b) (i.lbl a) * D.e ν hq i := by
  intro a b
  have hu (u v : Fin ν.card) : IsUnit (D.ev ν hq (Q q (i.lbl u) (i.lbl v) u v)) :=
    IsUnit.map _ (MvPowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (constantCoeff_Q _ _ u v hq)))
  apply (hu b a).mul_right_cancel
  apply (hu a b).mul_right_cancel
  have hs := D.blockPhi_sq_e ν hq r hr i
  split
  · next h =>
    rw [ite_eq_left h] at hs
    rw [zero_mul, zero_mul]
    apply add_right_cancel (b := (1 + q) • (D.blockPhi ν hq r hr * D.e ν hq i))
    rw [← hs, zero_add]
    apply incl_injective
    rw [sq, mul_assoc, incl_blockPhi_mul, incl_blockPhi_mul, incl_e, ← mul_assoc, ← sq,
      D.phi_sq_mul_weightIdem, dite_eq_left h, incl_smul, incl_blockPhi_mul, incl_e]
  · next h =>
    rw [ite_eq_right h, add_zero] at hs
    have hp := Q_product _ _ a b hq h
    rw [mul_comm, mul_comm (Q q _ _ a b), ← mul_assoc] at hp
    rw [← hs, D.blockPhi_sq_e_of_ne ν hq r hr i h, ← hp, map_mul, map_mul, map_mul,
      map_pow, map_pow, map_sub, map_sub, ev_X, ev_X, mul_assoc _ (D.e ν hq i),
      (D.e_ev ν hq i _).eq, ← mul_assoc, mul_assoc _ (D.e ν hq i), (D.e_ev ν hq i _).eq,
      ← mul_assoc]

end BrundanKleshchev.HeckeData
