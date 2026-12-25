/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.Dots
import BrundanKleshchev.Degenerate.Series

/-!
# The crossings of BK09 (3.32)

All normalizing factors are evaluated in the block. We retain the raw intertwiner
in the ambient algebra and denote its restriction by `blockPhi`.
-/

noncomputable section

open Categorification Categorification.KLR Categorification.TypeA MvPowerSeries

namespace BrundanKleshchev.DegenerateData

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] [CharP k (m + 2)]
  {ν : Multiset (Fin (m + 2))} (D : DegenerateData m k A ν.card)

variable (a b : Fin ν.card) (i : Seq ν)

/-- BK09 (3.22) evaluated at the dots. -/
def p : D.Block := D.evalY (pSeries k a b (i.lbl a) (i.lbl b))

/-- BK09 (3.30) evaluated at the dots. -/
def q : D.Block := D.evalY (qSeries k a b (i.lbl a) (i.lbl b))

/-- The inverse normalizing factor of BK09 (3.32). -/
def qInv : D.Block := D.evalY (qSeries k a b (i.lbl a) (i.lbl b))⁻¹

/-- Right inverse for the evaluated normalizing factor in BK09 (3.32). -/
theorem q_mul_qInv : D.q a b i * D.qInv a b i = 1 := by
  rw [q, qInv, ← map_mul, MvPowerSeries.mul_inv_cancel _ (qSeries_ne k a b (i.lbl a) (i.lbl b)), map_one]

/-- Left inverse for the evaluated normalizing factor in BK09 (3.32). -/
theorem qInv_mul_q : D.qInv a b i * D.q a b i = 1 := by
  rw [q, qInv, ← map_mul, MvPowerSeries.inv_mul_cancel _ (qSeries_ne k a b (i.lbl a) (i.lbl b)), map_one]

/-- BK09 (3.27) on an equal-label weight. -/
theorem q_mul_e_of_eq (h : i.lbl a = i.lbl b) :
    (D.q a b i * D.e i).val = (1 - (D.x a - D.x b)) * D.weightIdem i.val := by
  rw [q, qSeries_of_eq k a b _ _ h, map_sub, map_add, map_one, evalY_X, evalY_X,
    sub_mul, add_mul, one_mul, y_mul_e_eq, y_mul_e_eq, Corner.val_sub, Corner.val_add,
    shifted_mul_val, shifted_mul_val, val_e, h]
  noncomm_ring

private theorem denominator_mul_e :
    (D.evalY (denominator k a b (i.lbl a) (i.lbl b)) * D.e i).val =
      (D.x a - D.x b) * D.weightIdem i.val := by
  rw [denominator, c_eq_algebraMap, map_sub, map_add, AlgHom.commutes,
    evalY_X, evalY_X, sub_mul, add_mul, y_mul_e_eq, y_mul_e_eq, Corner.val_sub,
    Corner.val_add, shifted_mul_val, shifted_mul_val, Corner.val_mul, Corner.val_algebraMap,
    val_e, mul_assoc, block_mul_weight, map_sub]
  noncomm_ring

/-- BK09 (3.25) for distinct residues. -/
theorem p_mul_e_of_ne (h : i.lbl a ≠ i.lbl b) :
    (D.p a b i * D.e i).val = D.xDiffInv a b i.val h := by
  let f := denominator k a b (i.lbl a) (i.lbl b)
  have he : D.evalY f * D.e i * D.p a b i = D.e i := by
    rw [evalY_e, mul_assoc, p, ← map_mul, denominator_mul_p k a b _ _ h, map_one, mul_one]
  have hv := congrArg (fun z : D.Block => z.val) he
  dsimp only [f] at hv
  rw [Corner.val_mul, D.denominator_mul_e, val_e] at hv
  have hx := congrArg (D.xDiffInv a b i.val h * ·) hv
  rw [← mul_assoc, ← mul_assoc, D.xDiffInv_mul_xDiff, (D.completeOrthogonalIdempotents.idem _).eq,
    D.xDiffInv_mul_weightIdem] at hx
  rw [p, evalY_e, Corner.val_mul, val_e]
  exact hx

variable (r : ℕ) (hr : r + 1 < ν.card)

private theorem phi_weight :
    D.phi r hr * D.weightIdem i.val =
      D.weightIdem (sadj ν.card r • i).val * D.phi r hr := by
  rw [D.phi_mul_weightIdem]
  rw [sadj, dite_eq_left hr]
  rfl

private theorem phi_block : Commute (D.phi r hr) D.blockIdem := by
  show D.phi r hr * D.blockIdem = D.blockIdem * D.phi r hr
  rw [blockIdem, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_equiv (MulAction.toPerm (sadj ν.card r)) (by simp) fun j _ =>
    D.phi_weight j r hr

/-- Restriction of BK09 (3.9) to the block in Theorem 3.2. -/
def blockPhi : D.Block := restrict D.block_idempotent (D.phi r hr) (D.phi_block r hr)

/-- The intertwiner of BK09 (3.9) acts on the block by left multiplication. -/
theorem blockPhi_mul_val (z : D.Block) :
    (D.blockPhi r hr * z).val = D.phi r hr * z.val :=
  restrict_mul_val ..

/-- BK09 (3.14) in the block. -/
theorem blockPhi_mul_e :
    D.blockPhi r hr * D.e i = D.e (sadj ν.card r • i) * D.blockPhi r hr := by
  apply Corner.ext
  rw [blockPhi_mul_val, blockPhi, val_mul_restrict, val_e, val_e, D.phi_weight]

/-- BK09 (3.26) on one weight, using the inverse in (3.25). -/
theorem phi_eq_s_add_p :
    (D.blockPhi r hr * D.e i).val = (D.s r + (D.p ⟨r, by omega⟩ ⟨r + 1, hr⟩ i).val) * D.weightIdem i.val := by
  rw [blockPhi_mul_val, val_e, add_mul, ← val_e D i, ← Corner.val_mul, val_e]
  by_cases h : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩
  · rw [D.phi_mul_weightIdem_of_eq r hr i.val h, p, pSeries, ite_eq_left h,
      map_one, one_mul, val_e, add_mul, one_mul]
  · rw [D.phi_mul_weightIdem_of_ne r hr i.val h, p_mul_e_of_ne _ _ _ _ h,
      theta, add_mul, one_mul, mul_assoc, D.xDiff_mul_xDiffInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i.val h]

/-- BK09 (3.32). Crossings outside the strand range are zero, as in `LiftBK`. -/
def ψ : D.Block :=
  if h : r + 1 < ν.card then
    ∑ j : Seq ν, D.blockPhi r h * D.qInv ⟨r, Nat.lt_trans (Nat.lt_succ_self r) h⟩ ⟨r + 1, h⟩ j * D.e j
  else 0

/-- The zero extension of BK09 (3.32) required by `BKFamily`. -/
theorem ψ_eq_zero (h : ν.card ≤ r + 1) : D.ψ r = 0 := by
  rw [ψ, dite_eq_right (by omega)]

/-- BK09 (3.32) on one weight. -/
theorem ψ_mul_e_eq :
    D.ψ r * D.e i = D.blockPhi r hr * D.qInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i * D.e i := by
  rw [ψ, dite_eq_left hr, Finset.sum_mul]
  simp only [mul_assoc, D.e_mul_e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

end BrundanKleshchev.DegenerateData
