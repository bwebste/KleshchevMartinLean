/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.Corner
import BrundanKleshchev.Hecke.KLSeries
import BrundanKleshchev.Hecke.Intertwiner

/-! # The block, weight idempotents and dots in BK09 §4.3 -/

noncomputable section
namespace BrundanKleshchev.HeckeData
open Categorification KLR Hecke

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}
  (ν : Multiset (Fin (m + 2))) (D : HeckeData m k q A ν.card) (hq : IsPrimitiveRoot q (m + 2))

/-- The block idempotent of BK09 (1.3). -/
def blockIdem : A := ∑ i : Seq ν, D.weightIdem hq i.1

/-- Left action of the block sum in BK09 (1.3) on a weight projector. -/
theorem blockIdem_mul_weight (i : Seq ν) :
    D.blockIdem ν hq * D.weightIdem hq i.1 = D.weightIdem hq i.1 :=
  (D.weightData hq).sum_mul_weightIdem i

/-- Right action of the block sum in BK09 (1.3) on a weight projector. -/
theorem weight_mul_blockIdem (i : Seq ν) :
    D.weightIdem hq i.1 * D.blockIdem ν hq = D.weightIdem hq i.1 :=
  (D.weightData hq).orthogonalIdempotents_seq.mul_sum_of_mem (Finset.mem_univ i)

/-- Idempotence of the sum in BK09 (1.3). -/
theorem blockIdem_idempotent : IsIdempotentElem (D.blockIdem ν hq) :=
  (D.weightData hq).orthogonalIdempotents_seq.isIdempotentElem_sum

/-- The corner algebra of BK09 Theorem 4.2. -/
abbrev Block := (D.blockIdem_idempotent ν hq).Corner

/-- BK09 (4.37), the weight idempotent in its block. -/
def e (i : Seq ν) : D.Block ν hq :=
  Corner.mk (D.weightIdem hq i.1) (by rw [D.blockIdem_mul_weight, D.weight_mul_blockIdem])

/-- The ambient weight projector of BK09 (4.37). -/
@[simp] theorem val_e (i : Seq ν) : (D.e ν hq i).val = D.weightIdem hq i.1 := rfl

/-- The inclusion of the block sends the idempotent of BK09 (4.37) to its weight projector. -/
theorem incl_e (i : Seq ν) : cornerVal _ (D.e ν hq i) = D.weightIdem hq i.1 := by
  rw [cornerVal_apply, val_e]

/-- BK09 Theorem 4.2, (1.7). -/
theorem e_mul_e (i j : Seq ν) :
    D.e ν hq i * D.e ν hq j = if i = j then D.e ν hq i else 0 := by
  apply Corner.ext
  refine ((D.weightData hq).orthogonalIdempotents_seq.mul_eq i j).trans ?_
  split <;> rfl

/-- BK09 Theorem 4.2, (1.7). -/
theorem sum_e : ∑ i, D.e ν hq i = 1 := by
  apply Corner.ext
  rw [Corner.val_sum]
  rfl

/-- BK09 (1.7) reduces equality in the block to equality on each weight. -/
theorem block_ext {x z : D.Block ν hq} (h : ∀ i, x * D.e ν hq i = z * D.e ν hq i) : x = z :=
  eq_of_mul_eq_of_sum_eq_one (D.sum_e ν hq) h

/-- Restrict an operator preserving the block of BK09 (1.4). -/
def restrictBlock (x : A) (hx : Commute x (D.blockIdem ν hq)) : D.Block ν hq :=
  restrict (D.blockIdem_idempotent ν hq) x hx

variable {ν D hq} in
/-- Left multiplication after restriction to the block of BK09 (1.4). -/
theorem incl_restrict_mul (x : A) (hx : Commute x (D.blockIdem ν hq)) (z : D.Block ν hq) :
    cornerVal _ (D.restrictBlock ν hq x hx * z) = x * cornerVal _ z :=
  restrict_mul_val (D.blockIdem_idempotent ν hq) x hx z

variable {ν D hq} in
/-- Right multiplication after restriction to the block of BK09 (1.4). -/
theorem incl_mul_restrict (x : A) (hx : Commute x (D.blockIdem ν hq)) (z : D.Block ν hq) :
    cornerVal _ (z * D.restrictBlock ν hq x hx) = cornerVal _ z * x :=
  val_mul_restrict (D.blockIdem_idempotent ν hq) z x hx

variable (u v : Fin ν.card) (i : Seq ν)

private theorem X_blockIdem : Commute (D.X u) (D.blockIdem ν hq) :=
  Commute.sum_right _ _ _ fun j _ => D.commute_weightIdem hq j.1 u

/-- BK09 (4.23), the restriction of a Jucys–Murphy element. -/
def blockX : D.Block ν hq :=
  D.restrictBlock ν hq (D.X u) (D.X_blockIdem ν hq u)

private theorem blockX_mul_val (z : D.Block ν hq) :
    (D.blockX ν hq u * z).val = D.X u * z.val :=
  restrict_mul_val (D.blockIdem_idempotent ν hq) _ (D.X_blockIdem ν hq u) z

/-- Ambient action of the restricted Jucys–Murphy element in BK09 (4.23). -/
theorem incl_blockX_mul (z : D.Block ν hq) :
    cornerVal _ (D.blockX ν hq u * z) = D.X u * cornerVal _ z :=
  incl_restrict_mul _ (D.X_blockIdem ν hq u) z

/-- The element in BK09 (4.23) preserves each weight. -/
theorem blockX_e : Commute (D.blockX ν hq u) (D.e ν hq i) := by
  apply Corner.ext
  unfold blockX restrictBlock
  rw [restrict_mul_val, val_mul_restrict, val_e]
  exact D.commute_weightIdem hq i.1 u

/-- The Jucys–Murphy elements in BK09 (4.23) commute after restriction. -/
theorem blockX_comm : Commute (D.blockX ν hq u) (D.blockX ν hq v) := by
  apply Corner.ext
  rw [blockX_mul_val, blockX_mul_val]
  change D.X u * (D.X v * D.blockIdem ν hq) = D.X v * (D.X u * D.blockIdem ν hq)
  rw [← mul_assoc, D.X_comm, mul_assoc]

/-- BK09 (4.21). -/
def y : D.Block ν hq :=
  ∑ j : Seq ν, (1 - (q ^ (j.lbl u).val)⁻¹ • D.blockX ν hq u) * D.e ν hq j

private theorem e_comm (j : Seq ν) : Commute (D.e ν hq i) (D.e ν hq j) := by
  apply Corner.ext
  rw [Corner.val_mul, Corner.val_mul, val_e, val_e]
  exact D.laurent_commute (D.weightIdem_mem_laurent hq _) (D.weightIdem_mem_laurent hq _)

/-- BK09 Theorem 4.2, (1.8). -/
theorem y_mul_e : D.y ν hq u * D.e ν hq i = D.e ν hq i * D.y ν hq u :=
  Commute.sum_left _ _ _ fun j _ =>
    ((Commute.one_left _).sub_left ((D.blockX_e ν hq u i).smul_left _)).mul_left
      (D.e_comm ν hq j i)

/-- BK09 (4.21) on a weight. -/
theorem y_mul_e_eq : D.y ν hq u * D.e ν hq i =
    (1 - (q ^ (i.lbl u).val)⁻¹ • D.blockX ν hq u) * D.e ν hq i := by
  simp [y, Finset.sum_mul, mul_assoc, D.e_mul_e ν hq, mul_ite]

private theorem term_comm (j : Seq ν) :
    Commute ((1 - (q ^ (i.lbl u).val)⁻¹ • D.blockX ν hq u) * D.e ν hq i)
      ((1 - (q ^ (j.lbl v).val)⁻¹ • D.blockX ν hq v) * D.e ν hq j) := by
  apply Commute.mul_left
  · apply Commute.sub_left (Commute.one_left _)
    apply Commute.smul_left
    exact ((Commute.one_right _).sub_right ((D.blockX_comm ν hq u v).smul_right _)).mul_right
      (D.blockX_e ν hq u j)
  · exact ((Commute.one_right _).sub_right ((D.blockX_e ν hq v i).symm.smul_right _)).mul_right
      (D.e_comm ν hq i j)

/-- BK09 Theorem 4.2, (1.9). -/
theorem y_comm : D.y ν hq u * D.y ν hq v = D.y ν hq v * D.y ν hq u :=
  Commute.sum_left _ _ _ fun j _ => Commute.sum_right _ _ _ fun l _ =>
    D.term_comm ν hq u v j l

private theorem shifted_pow (c : k) (n : ℕ) :
    ((D.blockX ν hq u - c • 1)^n * D.e ν hq i).val =
      (D.X u - algebraMap k A c)^n * D.weightIdem hq i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, sub_mul, Corner.val_sub,
      smul_mul_assoc, one_mul, Corner.val_smul, blockX_mul_val, ih, sub_mul, ← Algebra.smul_def]

/-- Nilpotence of the dots following BK09 (4.21). -/
theorem y_nilpotent : IsNilpotent (D.y ν hq u) := by
  apply Commute.isNilpotent_sum _ (fun j l _ _ => D.term_comm ν hq u u j l)
  intro j _
  let c := q ^ (j.lbl u).val
  have hc : c ≠ 0 := pow_ne_zero _ (hq.ne_zero (by omega))
  obtain ⟨n, hn⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero hq j.1 u
  have he : IsIdempotentElem (D.e ν hq j) := by
    change _ * _ = _
    rw [D.e_mul_e, ite_eq_left rfl]
  have hs : (D.blockX ν hq u - c • 1)^n * D.e ν hq j = 0 := by
    apply Corner.ext
    rw [D.shifted_pow, Corner.val_zero]
    exact hn
  have ht : 1 - c⁻¹ • D.blockX ν hq u = (-c⁻¹) • (D.blockX ν hq u - c • 1) := by
    rw [neg_smul c⁻¹ (D.blockX ν hq u - c • 1), smul_sub, inv_smul_smul₀ hc, neg_sub]
  have hcomm := (Commute.one_left _).sub_left ((D.blockX_e ν hq u j).smul_left c⁻¹)
  refine ⟨n + 1, ?_⟩
  rw [hcomm.mul_pow, he.pow_succ_eq, ht, smul_pow, smul_mul_assoc, pow_succ' (_ - _), mul_assoc,
    hs, mul_zero, smul_zero]

/-- BK09 Theorem 4.2, (1.6) on a nonzero first label. -/
theorem e_eq_zero (h : 0 < ν.card) (hi : i.lbl ⟨0, h⟩ ≠ 0) : D.e ν hq i = 0 := by
  apply Corner.ext
  rw [val_e, Corner.val_zero]
  obtain ⟨n, hn⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero hq i.1 ⟨0, h⟩
  have hc : 1 - q ^ (i.lbl ⟨0, h⟩).val ≠ 0 := sub_ne_zero.mpr fun he =>
    hi (Fin.ext (hq.pow_inj (i.lbl ⟨0, h⟩).isLt (0 : Fin (m + 2)).isLt
      (by simpa using he.symm)))
  rw [D.X_zero, ← map_one (algebraMap k A), ← map_sub, ← map_pow, ← Algebra.smul_def] at hn
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero _ hc)

/-- BK09 Theorem 4.2, (1.6) on a zero first label. -/
theorem y_zero_mul_e (h : 0 < ν.card) (hi : i.lbl ⟨0, h⟩ = 0) :
    D.y ν hq ⟨0, h⟩ * D.e ν hq i = 0 := by
  rw [D.y_mul_e_eq, hi, Fin.val_zero, pow_zero, inv_one, one_smul, sub_mul, one_mul]
  apply Corner.ext
  rw [Corner.val_sub, blockX_mul_val, D.X_zero, one_mul, sub_self, Corner.val_zero]

/-- BK09 (2.3) applied to (4.21). -/
def ev : MvPowerSeries (Fin ν.card) k →ₐ[k] D.Block ν hq :=
  evalNil k (D.y ν hq) (fun a b _ => D.y_comm ν hq a b) (D.y_nilpotent ν hq)

/-- Evaluation in BK09 (2.3) sends each variable to the dot in (4.21). -/
@[simp] theorem ev_X : D.ev ν hq (MvPowerSeries.X u) = D.y ν hq u :=
  evalNil_X _ _ _ _ _

/-- Evaluation in BK09 (2.3) sends constants to scalars in the block. -/
@[simp] theorem ev_C (c : k) : D.ev ν hq (MvPowerSeries.C c) = c • 1 :=
  ((D.ev ν hq).commutes c).trans (Algebra.algebraMap_eq_smul_one c)

/-- Weight projectors commute with series in the dots by BK09 (1.8) and (2.3). -/
theorem e_ev (f : MvPowerSeries (Fin ν.card) k) : Commute (D.e ν hq i) (D.ev ν hq f) :=
  commute_evalNil _ _ (fun t => (D.y_mul_e ν hq t i).symm) f

/-- Each dot commutes with series in the dots by BK09 (1.9) and (2.3). -/
theorem y_ev (f : MvPowerSeries (Fin ν.card) k) : Commute (D.y ν hq u) (D.ev ν hq f) :=
  commute_evalNil _ _ (fun t => D.y_comm ν hq u t) f

/-- BK09 (4.23). -/
theorem ev_Y_mul_e :
    D.ev ν hq (Y q (i.lbl u) u) * D.e ν hq i = D.blockX ν hq u * D.e ν hq i := by
  rw [Y, map_mul, map_sub, map_one, ev_C, ev_X, smul_mul_assoc, one_mul, smul_mul_assoc,
    sub_mul, D.y_mul_e_eq, sub_mul, sub_sub_cancel, smul_mul_assoc,
    smul_inv_smul₀ (pow_ne_zero _ (hq.ne_zero (by omega)))]

end BrundanKleshchev.HeckeData
