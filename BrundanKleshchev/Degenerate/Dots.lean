/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.Corner
import BrundanKleshchev.Degenerate.Intertwiner
import BrundanKleshchev.Common.PowerSeries

/-!
# Weight idempotents and dots in a degenerate block

The convention for the dots is that of BK09 (3.21), as in `LiftBK`.
-/

noncomputable section

open Categorification.KLR

namespace BrundanKleshchev.DegenerateData

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] [CharP k (m + 2)]
  {ν : Multiset (Fin (m + 2))} (D : DegenerateData m k A ν.card)

local notation "n" => Multiset.card ν

/-- The block idempotent of BK09 (1.3). -/
def blockIdem : A := ∑ i : Seq ν, D.weightIdem i.val

/-- Left action of the block sum in BK09 (1.3) on a weight projector. -/
theorem block_mul_weight (i : Seq ν) :
    D.blockIdem * D.weightIdem i.val = D.weightIdem i.val :=
  D.weightData.sum_mul_weightIdem i

/-- Right action of the block sum in BK09 (1.3) on a weight projector. -/
theorem weight_mul_block (i : Seq ν) :
    D.weightIdem i.val * D.blockIdem = D.weightIdem i.val :=
  D.weightData.orthogonalIdempotents_seq.mul_sum_of_mem (Finset.mem_univ i)

/-- Idempotence of the sum in BK09 (1.3). -/
theorem block_idempotent : IsIdempotentElem D.blockIdem :=
  D.weightData.orthogonalIdempotents_seq.isIdempotentElem_sum

/-- The block algebra for BK09 Theorem 3.2. -/
abbrev Block := D.block_idempotent.Corner

/-- BK09 (3.31), the weight idempotents with content `ν`. -/
def e (i : Seq ν) : D.Block :=
  Corner.mk (D.weightIdem i.val) (by rw [D.block_mul_weight, D.weight_mul_block])

/-- The ambient weight projector of BK09 (3.31). -/
@[simp] theorem val_e (i : Seq ν) : (D.e i).val = D.weightIdem i.val := rfl

/-- BK09 Theorem 3.2, (1.7). -/
theorem e_mul_e (i j : Seq ν) : D.e i * D.e j = if i = j then D.e i else 0 := by
  apply Corner.ext
  refine (D.weightData.orthogonalIdempotents_seq.mul_eq i j).trans ?_
  split <;> rfl

/-- BK09 Theorem 3.2, (1.7). -/
theorem sum_e : ∑ i, D.e i = 1 := by
  apply Corner.ext
  rw [Corner.val_sum]
  rfl

/-- BK09 (1.7) reduces equality in the block to equality on each weight. -/
theorem ext_e {x z : D.Block} (h : ∀ i, x * D.e i = z * D.e i) : x = z :=
  eq_of_mul_eq_of_sum_eq_one D.sum_e h

private theorem x_block (a : Fin n) : Commute (D.x a) D.blockIdem :=
  Commute.sum_right _ _ _ fun i _ => D.commute_weightIdem i.val a

/-- Restriction of the shifted Jucys–Murphy element in BK09 (3.21). -/
def shifted (a : Fin n) (i : Seq ν) : D.Block :=
  restrict D.block_idempotent (D.x a - algebraMap k A ((i.lbl a).val : k))
    ((D.x_block a).sub_left (Algebra.commutes _ _))

/-- The shifted element of BK09 (3.21) acts by left multiplication in the ambient algebra. -/
theorem shifted_mul_val (a : Fin n) (i : Seq ν) (z : D.Block) :
    (D.shifted a i * z).val = (D.x a - algebraMap k A ((i.lbl a).val : k)) * z.val :=
  restrict_mul_val ..

private theorem shifted_e (a : Fin n) (i j : Seq ν) : Commute (D.shifted a i) (D.e j) := by
  apply Corner.ext
  unfold shifted
  rw [restrict_mul_val, val_mul_restrict, val_e]
  exact (D.commute_weightIdem j.val a).sub_left (Algebra.commutes _ _)

private theorem shifted_comm (a b : Fin n) (i j : Seq ν) :
    Commute (D.shifted a i) (D.shifted b j) := by
  apply Corner.ext
  rw [shifted_mul_val, shifted_mul_val]
  change _ * (_ * D.blockIdem) = _ * (_ * D.blockIdem)
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have h : Commute (D.x a) (D.x b) := D.x_comm _ _
  exact (h.sub_right (Algebra.commutes _ _).symm).sub_left (Algebra.commutes _ _)

/-- BK09 (3.21), the nilpotent dots. -/
def y (a : Fin n) : D.Block := ∑ i, D.shifted a i * D.e i

/-- BK09 Theorem 3.2, (1.8). -/
theorem y_mul_e (a : Fin n) (i : Seq ν) : D.y a * D.e i = D.e i * D.y a := by
  apply Commute.sum_left
  intro j _
  apply (D.shifted_e a j i).mul_left
  show D.e j * D.e i = D.e i * D.e j
  rw [D.e_mul_e, D.e_mul_e]
  split <;> simp_all [eq_comm]

/-- BK09 (3.21) on a weight. -/
theorem y_mul_e_eq (a : Fin n) (i : Seq ν) : D.y a * D.e i = D.shifted a i * D.e i := by
  simp [y, Finset.sum_mul, mul_assoc, D.e_mul_e, mul_ite]

/-- BK09 Theorem 3.2, (1.9). -/
theorem y_comm (a b : Fin n) : D.y a * D.y b = D.y b * D.y a := by
  apply Commute.sum_right
  intro j _
  refine Commute.mul_right ?_ (D.y_mul_e a j)
  apply Commute.sum_left
  intro i _
  exact (D.shifted_comm a b i j).mul_left (D.shifted_e b j i).symm

private theorem pow_y_mul_val (a : Fin n) (i : Seq ν) (N : ℕ) :
    (D.y a ^ N * D.e i).val =
      (D.x a - algebraMap k A ((i.lbl a).val : k)) ^ N * D.weightIdem i.val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, mul_assoc, D.y_mul_e_eq, ← mul_assoc]
    have h : Commute (D.y a) (D.shifted a i) :=
      Commute.sum_left _ _ _ fun j _ =>
        (D.shifted_comm a a j i).mul_left (D.shifted_e a i j).symm
    rw [(h.pow_left N).eq, mul_assoc, shifted_mul_val, ih, pow_succ', mul_assoc]

/-- Nilpotence for the evaluation in BK09 (3.21). -/
theorem y_nilpotent (a : Fin n) : IsNilpotent (D.y a) := by
  choose N h using fun i : Seq ν => D.exists_pow_sub_mul_weightIdem_eq_zero i.val a
  refine ⟨Finset.univ.sup N, D.ext_e fun i => ?_⟩
  rw [zero_mul]
  apply Corner.ext
  rw [pow_y_mul_val, Corner.val_zero]
  exact pow_mul_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (h i)

/-- BK09 Theorem 3.2, (1.6) away from residue zero. -/
theorem e_eq_zero (i : Seq ν) (h : 0 < n) (hi : i.lbl ⟨0, h⟩ ≠ 0) : D.e i = 0 := by
  let a : Fin n := ⟨0, h⟩
  obtain ⟨N, hN⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero i.val a
  have hn : ((i.lbl a).val : k) ≠ 0 := by
    intro he
    apply hi
    apply D.weightData.inj
    simpa [weightData, a] using he
  change (D.x 0 - algebraMap k A ((i.lbl a).val : k)) ^ N * _ = 0 at hN
  rw [D.x_zero, zero_sub] at hN
  apply Corner.ext
  exact (((hn.isUnit.map (algebraMap k A)).neg.pow N).mul_right_eq_zero).mp hN

/-- BK09 Theorem 3.2, (1.6) at residue zero. -/
theorem y_zero_mul_e (i : Seq ν) (h : 0 < n) (hi : i.lbl ⟨0, h⟩ = 0) :
    D.y ⟨0, h⟩ * D.e i = 0 := by
  apply Corner.ext
  rw [y_mul_e_eq, shifted_mul_val, hi]
  simp [D.x_zero]

/-- Evaluation in the corner, BK09 (2.3), (3.21). -/
def evalY : MvPowerSeries (Fin n) k →ₐ[k] D.Block :=
  evalNil k D.y (fun a b _ => D.y_comm a b) D.y_nilpotent

/-- Evaluation in BK09 (2.3) sends each variable to the dot in (3.21). -/
@[simp] theorem evalY_X (a : Fin n) : D.evalY (MvPowerSeries.X a) = D.y a :=
  evalNil_X ..

/-- Series in the dots commute with weight projectors by BK09 (1.8) and (2.3). -/
theorem evalY_e (f : MvPowerSeries (Fin n) k) (i : Seq ν) :
    D.evalY f * D.e i = D.e i * D.evalY f :=
  (commute_evalNil _ _ (fun a => show Commute (D.e i) (D.y a) from
    (D.y_mul_e a i).symm) f).symm

/-- Series in the dots commute with each dot by BK09 (1.9) and (2.3). -/
theorem evalY_y (f : MvPowerSeries (Fin n) k) (a : Fin n) :
    D.evalY f * D.y a = D.y a * D.evalY f :=
  evalNil_commute _ _ f a

end BrundanKleshchev.DegenerateData
