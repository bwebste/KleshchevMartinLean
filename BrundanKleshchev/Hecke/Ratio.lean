/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.Weights
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Laurent polynomials and corner inverses for BK09 (4.8) -/

namespace BrundanKleshchev.HeckeData

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}
variable (D : HeckeData m k q A d)

/-- BK09 (4.2), packaging the given inverse. -/
def XUnit (r : ℕ) : Aˣ := ⟨D.X r, D.Xinv r, D.X_mul_Xinv r, D.Xinv_mul_X r⟩

/-- BK09 (4.8). -/
def XRatio (r s : ℕ) : A := D.X r * D.Xinv s

/-- BK09 (4.2). Commutation with both strands implies commutation with their ratio. -/
theorem commute_XRatio {a : A} {r s : ℕ} (hr : Commute a (D.X r)) (hs : Commute a (D.X s)) :
    Commute a (D.XRatio r s) :=
  hr.mul_right (Commute.units_inv_right (u := D.XUnit s) hs)

/-- Clearing the denominator of BK09 (4.8). -/
theorem one_sub_XRatio_mul_X (r s : ℕ) :
    (1 - D.XRatio r s) * D.X s = D.X s - D.X r := by
  rw [XRatio, sub_mul, one_mul, mul_assoc, D.Xinv_mul_X, mul_one]

/-- The Laurent polynomial algebra of BK09 §4.1, before (4.8), across all blocks. -/
def laurent : Subalgebra k A := Algebra.adjoin k (D.X '' Set.Iio d ∪ D.Xinv '' Set.Iio d)

/-- The Laurent generators commute by BK09 (4.2). -/
instance : IsMulCommutative D.laurent := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) _ (⟨s, _, rfl⟩ | ⟨s, _, rfl⟩) _
  · exact D.X_comm r s
  · exact Commute.units_inv_right (u := D.XUnit s) (D.X_comm r s)
  · exact Commute.units_inv_left (u := D.XUnit r) (D.X_comm r s)
  · exact Commute.units_inv_left (u := D.XUnit r)
      (Commute.units_inv_right (u := D.XUnit s) (D.X_comm r s))

open scoped IsMulCommutative in
/-- Laurent polynomials in the generators of BK09 (4.2) commute in the ambient algebra. -/
theorem laurent_commute {u v : A} (hu : u ∈ D.laurent) (hv : v ∈ D.laurent) : Commute u v :=
  congrArg D.laurent.val (mul_comm (⟨u, hu⟩ : D.laurent) ⟨v, hv⟩)

/-- Each generator `Xᵣ` of BK09 (4.2) belongs to the Laurent subalgebra. -/
theorem X_mem_laurent (r : Fin d) : D.X r ∈ D.laurent :=
  Algebra.subset_adjoin (Or.inl ⟨r, r.isLt, rfl⟩)

/-- The ratio in BK09 (4.8) lies in the Laurent subalgebra. -/
theorem XRatio_mem_laurent (r s : Fin d) : D.XRatio r s ∈ D.laurent :=
  mul_mem (D.X_mem_laurent r) (Algebra.subset_adjoin (Or.inr ⟨s, s.isLt, rfl⟩))

variable (hq : IsPrimitiveRoot q (m + 2))

/-- The weight idempotents lie in the Laurent subalgebra, as explained after BK09 (4.7). -/
theorem weightIdem_mem_laurent (i : Fin d → Fin (m + 2)) : D.weightIdem hq i ∈ D.laurent :=
  Algebra.adjoin_mono Set.subset_union_left (D.weightIdem_mem hq i)

variable (r s : Fin d) (i : Fin d → Fin (m + 2))

open scoped IsMulCommutative in
private theorem exists_ratioInv (h : i r ≠ i s) :
    ∃ y ∈ D.laurent, y * D.weightIdem hq i = y ∧
      (1 - D.XRatio r s) * y = D.weightIdem hq i := by
  let B := D.laurent
  let x (t : Fin d) : B := ⟨D.X t, D.X_mem_laurent t⟩
  let e : B := ⟨D.weightIdem hq i, D.weightIdem_mem_laurent hq i⟩
  have he : IsIdempotentElem e := Subtype.ext ((D.completeOrthogonalIdempotents hq).idem i).eq
  let a (t : Fin d) : k := q ^ (i t).val
  let n (t : Fin d) := (x t - algebraMap k B (a t)) * e
  have hn (t) : IsNilpotent (n t) := by
    obtain ⟨N, hN⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero hq i t
    refine ⟨N + 1, ?_⟩
    unfold n
    rw [mul_pow, he.pow_succ_eq]
    exact Subtype.ext (pow_mul_eq_zero_of_le (Nat.le_succ N) hN)
  have hne : a s - a r ≠ 0 := sub_ne_zero.mpr (fun H => h.symm ((D.weightData hq).inj H))
  -- Invert the scalar plus its nilpotent perturbation in B, then multiply by e.
  have hu := ((Commute.all _ _).isNilpotent_sub (hn s) (hn r)).isUnit_add_left_of_commute
    (hne.isUnit.map (algebraMap k B)) (Commute.all _ _)
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  have hz' : (x s - x r) * (z * e) = e := by
    have he' := he.eq
    unfold n at hz
    rw [map_sub] at hz
    calc
      _ = ((algebraMap k B (a s) - algebraMap k B (a r)) +
          ((x s - algebraMap k B (a s)) * e - (x r - algebraMap k B (a r)) * e)) * z * e := by
        linear_combination -(x s - algebraMap k B (a s) - (x r - algebraMap k B (a r))) * z * he'
      _ = e := by rw [hz, one_mul]
  refine ⟨D.X s * ↑(z * e), mul_mem (D.X_mem_laurent s) (z * e).property, ?_, ?_⟩
  · rw [mul_assoc]
    exact congrArg (D.X s * ·) (congrArg B.val (show z * e * e = z * e by rw [mul_assoc, he.eq]))
  · rw [← mul_assoc, D.one_sub_XRatio_mul_X]
    exact congrArg B.val hz'

/-- BK09 (4.8). The inverse of `1 - Xᵣ Xₛ⁻¹` in the weight corner, extended by zero. -/
noncomputable def ratioInv (h : i r ≠ i s) : A := (D.exists_ratioInv hq r s i h).choose

variable (h : i r ≠ i s)

/-- BK09 (4.8). The corner inverse is a Laurent polynomial in the Jucys–Murphy elements. -/
theorem ratioInv_mem : D.ratioInv hq r s i h ∈ D.laurent :=
  (D.exists_ratioInv hq r s i h).choose_spec.1

/-- Right support of the inverse in BK09 (4.8). -/
theorem ratioInv_mul_weightIdem :
    D.ratioInv hq r s i h * D.weightIdem hq i = D.ratioInv hq r s i h :=
  (D.exists_ratioInv hq r s i h).choose_spec.2.1

/-- Left support of the inverse in BK09 (4.8). -/
theorem weightIdem_mul_ratioInv :
    D.weightIdem hq i * D.ratioInv hq r s i h = D.ratioInv hq r s i h := by
  rw [(D.laurent_commute (D.weightIdem_mem_laurent hq i) (D.ratioInv_mem hq r s i h)).eq,
    D.ratioInv_mul_weightIdem]

/-- BK09 (4.8), cancelling `1 - Xᵣ Xₛ⁻¹` on the left. -/
theorem one_sub_XRatio_mul_ratioInv :
    (1 - D.XRatio r s) * D.ratioInv hq r s i h = D.weightIdem hq i :=
  (D.exists_ratioInv hq r s i h).choose_spec.2.2

/-- BK09 (4.8), cancelling `1 - Xᵣ Xₛ⁻¹` on the right. -/
theorem ratioInv_mul_one_sub_XRatio :
    D.ratioInv hq r s i h * (1 - D.XRatio r s) = D.weightIdem hq i := by
  rw [(D.laurent_commute (D.ratioInv_mem hq r s i h)
    (sub_mem (one_mem _) (D.XRatio_mem_laurent r s))).eq, D.one_sub_XRatio_mul_ratioInv]

/-- The inverse of `Xᵣ - Xₛ` on a weight in BK09 (4.19), using (4.8). -/
noncomputable def XDiffInv : A := D.Xinv r * D.ratioInv hq s r i h.symm

/-- BK09 (4.19). Rewrite one of the two fractions using the ratio of (4.8). -/
theorem sub_smul_mul_XDiffInv (c : k) :
    (D.X r - c • D.X s) * D.XDiffInv hq r s i h =
      (1 - c • D.XRatio s r) * D.ratioInv hq s r i h.symm := by
  rw [XDiffInv, ← mul_assoc, sub_mul, D.X_mul_Xinv, smul_mul_assoc, XRatio]

/-- BK09 (4.19). The difference inverse is supported on the given weight and
cancels the difference on either side. -/
theorem XDiffInv_spec :
    let y := D.XDiffInv hq r s i h
    y * D.weightIdem hq i = y ∧ D.weightIdem hq i * y = y ∧
      (D.X r - D.X s) * y = D.weightIdem hq i ∧ y * (D.X r - D.X s) = D.weightIdem hq i := by
  have hy : D.XDiffInv hq r s i h ∈ D.laurent :=
    mul_mem (Algebra.subset_adjoin (Or.inr ⟨r, r.isLt, rfl⟩)) (D.ratioInv_mem hq _ _ _ _)
  have he : D.XDiffInv hq r s i h * D.weightIdem hq i = D.XDiffInv hq r s i h := by
    rw [XDiffInv, mul_assoc, D.ratioInv_mul_weightIdem]
  have hx := D.sub_smul_mul_XDiffInv hq r s i h 1
  rw [one_smul, one_smul, D.one_sub_XRatio_mul_ratioInv] at hx
  exact ⟨he, (D.laurent_commute (D.weightIdem_mem_laurent hq i) hy).eq.trans he, hx,
    (D.laurent_commute hy (sub_mem (D.X_mem_laurent r) (D.X_mem_laurent s))).eq.trans hx⟩

end BrundanKleshchev.HeckeData
