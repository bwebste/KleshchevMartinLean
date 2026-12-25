/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.KLIntertwiner
import BrundanKleshchev.KLR.LiftBK

/-! # The crossing relations in BK09 Theorem 4.2 through (1.13)

`BrundanKleshchev.Hecke.KLDots` proves (1.6), (1.7), the dot identity in (1.8)
and (1.9). Here we define the crossings by (4.38) and prove the other identity
in (1.8) and relations (1.10)–(1.13). See `BrundanKleshchev.LiftBK` for the sign
conventions in the KLR presentation.
-/

noncomputable section
namespace BrundanKleshchev.HeckeData
open Categorification KLR IsIdempotentElem.Corner Hecke

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}
  (ν : Multiset (Fin (m + 2))) (D : HeckeData m k q A ν.card) (hq : IsPrimitiveRoot q (m + 2))

variable (r : ℕ) (hr : r + 1 < ν.card) (i : Seq ν)
local notation "L" => (Fin.mk r (Nat.lt_of_succ_lt hr) : Fin ν.card)
local notation "R" => (Fin.mk (r + 1) hr : Fin ν.card)
local notation "σ" => TypeA.sadj ν.card r
local notation "Qi" => Q q (i.lbl L) (i.lbl R) L R

/-- The diagonal factor on the right of Φ in BK09 (4.38). -/
def normalizer : D.Block ν hq :=
  ∑ j : Seq ν, D.ev ν hq (Q q (j.lbl L) (j.lbl R) L R)⁻¹ * D.e ν hq j

/-- BK09 (4.38), extended by zero as in `BKFamily`. -/
def ψ : D.Block ν hq :=
  if h : r + 1 < ν.card then D.blockPhi ν hq r h * D.normalizer ν hq r h else 0

/-- The out-of-range convention for BK09 (4.38). -/
theorem ψ_eq_zero (h : ν.card ≤ r + 1) : D.ψ ν hq r = 0 := by
  rw [ψ, dite_eq_right (not_lt.mpr h)]

/-- On one weight the diagonal factor in BK09 (4.38) reduces to a single inverse. -/
theorem normalizer_e :
    D.normalizer ν hq r hr * D.e ν hq i = D.ev ν hq Qi⁻¹ * D.e ν hq i := by
  simp [normalizer, Finset.sum_mul, mul_assoc, D.e_mul_e ν hq, mul_ite]

/-- The diagonal factor in BK09 (4.38) commutes with each weight idempotent. -/
theorem normalizer_comm_e : Commute (D.normalizer ν hq r hr) (D.e ν hq i) := by
  apply Commute.sum_left
  intro j _
  apply Commute.mul_left (D.e_ev ν hq i _).symm
  show _ * _ = _ * _
  rw [D.e_mul_e, D.e_mul_e]
  split
  · subst j
    rw [ite_eq_left rfl]
  · rename_i h
    rw [ite_eq_right (Ne.symm h)]

/-- The diagonal factor in BK09 (4.38) commutes with each dot by (1.8)–(1.9). -/
theorem normalizer_y (u : Fin ν.card) : Commute (D.normalizer ν hq r hr) (D.y ν hq u) :=
  Commute.sum_left _ _ _ fun j _ =>
    (D.y_ev ν hq u _).symm.mul_left (show Commute _ _ from (D.y_mul_e ν hq u j).symm)

/-- BK09 (4.38) on one weight. -/
theorem ψ_e :
    D.ψ ν hq r * D.e ν hq i =
      D.blockPhi ν hq r hr * D.ev ν hq Qi⁻¹ * D.e ν hq i := by
  rw [ψ, dite_eq_left hr, mul_assoc, normalizer_e, mul_assoc]

/-- BK09 Theorem 4.2, (1.8). -/
theorem ψ_mul_e : D.ψ ν hq r * D.e ν hq i = D.e ν hq (σ • i) * D.ψ ν hq r := by
  unfold ψ
  split
  · rename_i h
    rw [mul_assoc, (D.normalizer_comm_e ν hq r h i).eq, ← mul_assoc, blockPhi_e, mul_assoc]
  · rw [zero_mul, mul_zero]

/-- BK09 Theorem 4.2, (1.10). -/
theorem ψ_mul_y (u : Fin ν.card) (h : u.val ≠ r) (h' : u.val ≠ r + 1) :
    D.ψ ν hq r * D.y ν hq u = D.y ν hq u * D.ψ ν hq r := by
  unfold ψ
  split
  · rename_i hr'
    exact (D.blockPhi_y ν hq u r hr' h h').mul_left (D.normalizer_y ν hq r hr' u)
  · rw [zero_mul, mul_zero]

private theorem commute_inv {z : D.Block ν hq} {f : MvPowerSeries (Fin ν.card) k}
    (hc : Commute z (D.ev ν hq f)) : Commute z (D.ev ν hq f⁻¹) := by
  by_cases h : MvPowerSeries.constantCoeff f = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr h, map_zero]
    exact Commute.zero_right _
  let U : (D.Block ν hq)ˣ :=
    ⟨D.ev ν hq f, D.ev ν hq f⁻¹,
      by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h, map_one],
      by rw [← map_mul, MvPowerSeries.inv_mul_cancel _ h, map_one]⟩
  exact Commute.units_inv_right (u := U) hc

/-- Locality of the series in BK09 (4.36). -/
theorem commute_ev_Q {z : D.Block ν hq} (u v : Fin ν.card) (a b : Fin (m + 2))
    (hu : Commute z (D.y ν hq u)) (hv : Commute z (D.y ν hq v)) :
    Commute z (D.ev ν hq (Q q a b u v)⁻¹) := by
  have hc (c : k) : Commute z (D.ev ν hq (MvPowerSeries.C c)) := by
    rw [ev_C]
    exact (Commute.one_right _).smul_right _
  have hy (x : Fin ν.card) (j : Fin (m+2)) (h : Commute z (D.y ν hq x)) :
      Commute z (D.ev ν hq (Y q j x)) := by
    rw [Y, map_mul, map_sub, map_one, ev_X]
    exact (hc _).mul_right ((Commute.one_right _).sub_right h)
  have ha := hy u a hu
  have hb := hy v b hv
  have hd : Commute z (D.ev ν hq (Y q a u - Y q b v)⁻¹) := by
    apply commute_inv
    rw [map_sub]
    exact ha.sub_right hb
  apply commute_inv
  unfold Q
  split
  · rw [map_sub, map_add, map_sub, map_one, map_mul, ev_X, ev_X]
    exact (((Commute.one_right _).sub_right (hc _)).add_right ((hc _).mul_right hv)).sub_right hu
  · split
    · split
      · rw [map_mul]
        exact (hc _).mul_right hd
      · exact hc _
    · split
      · rw [map_mul, map_sub, map_mul, map_pow]
        exact (ha.sub_right ((hc _).mul_right hb)).mul_right (hd.pow_right _)
      · rw [map_mul, map_sub, map_mul]
        exact (ha.sub_right ((hc _).mul_right hb)).mul_right hd

variable (t : ℕ) (ht : t + 1 < ν.card)

private theorem blockPhi_normalizer (h : r + 1 < t ∨ t + 1 < r) :
    Commute (D.blockPhi ν hq r hr) (D.normalizer ν hq t ht) := by
  let u : Fin ν.card := ⟨t, by omega⟩
  let v : Fin ν.card := ⟨t + 1, ht⟩
  have hu := D.blockPhi_y ν hq u r hr (by simp [u]; omega) (by simp [u]; omega)
  have hv := D.blockPhi_y ν hq v r hr (by simp [v]; omega) (by simp [v]; omega)
  unfold Commute SemiconjBy normalizer
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun j => ?_
  rw [← mul_assoc, (D.commute_ev_Q ν hq u v (j.lbl u) (j.lbl v) hu hv).eq, mul_assoc,
    blockPhi_e, ← mul_assoc, MulAction.toPerm_apply,
    sadj_lbl_of_ne ν u j r (by simp [u]; omega) (by simp [u]; omega),
    sadj_lbl_of_ne ν v j r (by simp [v]; omega) (by simp [v]; omega)]

private theorem normalizer_comm :
    Commute (D.normalizer ν hq r hr) (D.normalizer ν hq t ht) := by
  apply Commute.sum_right
  intro j _
  exact (commute_evalNil _ _ (D.normalizer_y ν hq r hr) _).mul_right
    (D.normalizer_comm_e ν hq r hr j)

/-- BK09 Theorem 4.2, (1.11). -/
theorem ψ_comm (h : r + 1 < t) : D.ψ ν hq r * D.ψ ν hq t = D.ψ ν hq t * D.ψ ν hq r := by
  by_cases ht' : t + 1 < ν.card
  · have hr' : r + 1 < ν.card := by omega
    rw [ψ, ψ, dite_eq_left hr', dite_eq_left ht']
    exact ((D.blockPhi_comm ν hq r hr' t ht' h).mul_right
      (D.blockPhi_normalizer ν hq r hr' t ht' (.inl h))).mul_left
        ((D.blockPhi_normalizer ν hq t ht' r hr' (.inr h)).symm.mul_right
          (D.normalizer_comm ν hq r hr' t ht'))
  · rw [D.ψ_eq_zero ν hq t (by omega), mul_zero, zero_mul]

local notation "δQ" => ite (i.lbl L = i.lbl R) (D.ev ν hq Qi) 0

private theorem correction_normalizer :
    δQ * D.normalizer ν hq r hr * D.e ν hq i =
      (if i.lbl L = i.lbl R then (1 : D.Block ν hq) else 0) * D.e ν hq i := by
  rw [mul_assoc, D.normalizer_e]
  split
  · rw [← mul_assoc, ← map_mul, MvPowerSeries.mul_inv_cancel _
      (constantCoeff_Q (i.lbl L) (i.lbl R) L R hq), map_one]
  · rw [zero_mul, zero_mul]

/-- BK09 Theorem 4.2, (1.12). -/
theorem ψ_mul_y_succ :
    D.ψ ν hq r * D.y ν hq R * D.e ν hq i =
      (D.y ν hq L * D.ψ ν hq r + if i.lbl L = i.lbl R then 1 else 0) * D.e ν hq i := by
  have hp := congrArg (· * D.normalizer ν hq r hr) (D.blockPhi_y_succ ν hq i r hr)
  rw [mul_assoc, (D.normalizer_comm_e ν hq r hr i).symm.eq, ← mul_assoc,
    mul_assoc (D.blockPhi ν hq r hr), ← (D.normalizer_y ν hq r hr R).eq, ← mul_assoc,
    mul_assoc (_ + _), ← (D.normalizer_comm_e ν hq r hr i).eq, ← mul_assoc (_ + _),
    add_mul, add_mul, D.correction_normalizer ν hq r hr i, mul_assoc (D.y ν hq L)] at hp
  rw [ψ, dite_eq_left hr, add_mul]
  exact hp

/-- BK09 Theorem 4.2, (1.13), using (4.39) and cancellation of (4.33). -/
theorem y_succ_mul_ψ :
    D.y ν hq R * D.ψ ν hq r * D.e ν hq i =
      (D.ψ ν hq r * D.y ν hq L + if i.lbl L = i.lbl R then 1 else 0) * D.e ν hq i := by
  have hp := congrArg (· * D.normalizer ν hq r hr) (D.y_succ_blockPhi ν hq i r hr)
  rw [mul_assoc, ← (D.normalizer_comm_e ν hq r hr i).eq, ← mul_assoc,
    mul_assoc (D.y ν hq R), mul_assoc (_ + _), ← (D.normalizer_comm_e ν hq r hr i).eq,
    ← mul_assoc (_ + _), add_mul, add_mul, D.correction_normalizer ν hq r hr i,
    mul_assoc (D.blockPhi ν hq r hr), ← (D.normalizer_y ν hq r hr L).eq, ← mul_assoc
      (D.blockPhi ν hq r hr)] at hp
  rw [ψ, dite_eq_left hr, add_mul]
  exact hp

end BrundanKleshchev.HeckeData
