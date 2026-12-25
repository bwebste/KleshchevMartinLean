/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.PowerSeries
import BrundanKleshchev.Quiver
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The normalizing series of BK09 §4.3

Use explicit strand and residue arguments. This also permits evaluating (4.35)
on nonconsecutive variables without changing the ambient series ring.
-/

noncomputable section
namespace BrundanKleshchev.Hecke
open MvPowerSeries BrundanKleshchev.Quiver

variable {k : Type*} [Field k] {m d : ℕ} (q : k)
  (a b : Fin (m + 2)) (u v : Fin d)

/-- BK09 (4.22), with residue `a` at position `u`. -/
def Y : MvPowerSeries (Fin d) k := C (q ^ a.val) * (1 - X u)

/-- BK09 (4.27), clearing the inner fraction. -/
def P : MvPowerSeries (Fin d) k :=
  if a = b then 1 else
    (1 - C q) * Y q b v * (Y q b v - Y q a u)⁻¹

/-- BK09 (4.33), (4.36). The two arrow tests are independent, including at order two. -/
def Q : MvPowerSeries (Fin d) k :=
  if a = b then 1 - C q + C q * X v - X u
  else if arrows b a = 1 then
    if arrows a b = 1 then C (q ^ a.val) * (Y q a u - Y q b v)⁻¹ else C (q ^ a.val)
  else if arrows a b = 1 then (Y q a u - C q * Y q b v) * ((Y q a u - Y q b v)⁻¹)^2
  else (Y q a u - C q * Y q b v) * (Y q a u - Y q b v)⁻¹

/-- The constant term of BK09 (4.22) is the eigenvalue for residue `a`. -/
@[simp] theorem constantCoeff_Y : constantCoeff (Y q a u) = q ^ a.val := by simp [Y]

variable {q} (hq : IsPrimitiveRoot q (m + 2))
include hq

private theorem pow_next : q ^ (a + 1).val = q * q ^ a.val := by
  rw [Fin.val_add_one]
  split
  · subst a
    rw [Fin.val_last, pow_zero, ← pow_succ', hq.pow_eq_one]
  · rw [pow_succ']

/-- BK09 (4.24). -/
theorem Y_sub_of_arrow (h : arrows a b = 1) :
    Y q b v - C q * Y q a u = C (q ^ b.val) * (X u - X v) := by
  have hb : b = a + 1 := by simpa [arrows] using h
  rw [hb, Y, Y, pow_next a hq, map_mul]
  ring

/-- BK09 (4.25). -/
theorem Y_sub_of_reverse (h : arrows b a = 1) :
    Y q a u - C q * Y q b v = C (q ^ a.val) * (X v - X u) :=
  Y_sub_of_arrow b a v u hq h

/-- Distinct residues give a unit difference in the denominator of BK09 (4.32). -/
theorem constantCoeff_Y_sub (h : a ≠ b) :
    constantCoeff (Y q a u - Y q b v) ≠ 0 := by
  rw [map_sub, constantCoeff_Y, constantCoeff_Y]
  exact sub_ne_zero.mpr fun e => h (Fin.ext (hq.pow_inj a.isLt b.isLt e))

/-- BK09 (4.36) has nonzero constant coefficient in every case. -/
theorem constantCoeff_Q : constantCoeff (Q q a b u v) ≠ 0 := by
  unfold Q
  split
  · simpa using sub_ne_zero.mpr (hq.ne_one (by omega)).symm
  · rename_i h
    have hd := inv_ne_zero (constantCoeff_Y_sub a b u v hq h)
    have ha := pow_ne_zero a.val (hq.ne_zero (by omega))
    split
    · split <;> simp only [map_mul, constantCoeff_C, constantCoeff_inv]
      · exact mul_ne_zero ha hd
      · exact ha
    · rename_i hr
      have hn : constantCoeff (Y q a u - C q * Y q b v) ≠ 0 := by
        rw [map_sub, map_mul, constantCoeff_Y, constantCoeff_Y, constantCoeff_C,
          ← pow_next b hq]
        exact sub_ne_zero.mpr fun e => hr (by
          simp [arrows, Fin.ext (hq.pow_inj a.isLt (b + 1).isLt e)])
      split <;> rw [map_mul] <;> apply mul_ne_zero hn
      · rw [map_pow, constantCoeff_inv]
        exact pow_ne_zero _ hd
      · rwa [constantCoeff_inv]

/-- BK09 (4.27) with the difference of the two series in (4.22) cleared. -/
theorem P_mul_sub (h : a ≠ b) :
    P q a b u v * (Y q b v - Y q a u) = (1 - C q) * Y q b v := by
  rw [P, ite_eq_right h, mul_assoc, MvPowerSeries.inv_mul_cancel _
    (constantCoeff_Y_sub b a v u hq h.symm), mul_one]

private theorem neg_inv_sub (h : a ≠ b) :
    (Y q b v - Y q a u)⁻¹ = -(Y q a u - Y q b v)⁻¹ := by
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one (constantCoeff_Y_sub b a v u hq h.symm),
    neg_mul, ← mul_neg, neg_sub, MvPowerSeries.inv_mul_cancel _ (constantCoeff_Y_sub a b u v hq h)]

/-- BK09 (4.28), with the swapped series expressed on the reversed pair. -/
theorem P_add_reverse (h : a ≠ b) : P q a b u v + P q b a v u = 1 - C q := by
  rw [P, P, ite_eq_right h, ite_eq_right h.symm, neg_inv_sub a b u v hq h]
  calc
    _ = (1 - C q) * ((Y q a u - Y q b v) * (Y q a u - Y q b v)⁻¹) := by ring
    _ = _ := by rw [MvPowerSeries.mul_inv_cancel _ (constantCoeff_Y_sub a b u v hq h), mul_one]

/-- BK09 (4.32). Both difference denominators are units. -/
theorem P_product (h : a ≠ b) :
    (1 - P q a b u v) * (C q + P q a b u v) =
      (Y q b v - C q * Y q a u) * (Y q a u - C q * Y q b v) *
        (Y q b v - Y q a u)⁻¹ * (Y q a u - Y q b v)⁻¹ := by
  have h₁ : 1 - P q a b u v = (Y q a u - C q * Y q b v) * (Y q a u - Y q b v)⁻¹ := by
    rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_Y_sub a b u v hq h),
      sub_mul, one_mul, ← neg_sub (Y q b v), mul_neg, P_mul_sub a b u v hq h]
    ring
  have h₂ : C q + P q a b u v = (Y q b v - C q * Y q a u) * (Y q b v - Y q a u)⁻¹ := by
    rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_Y_sub b a v u hq h.symm),
      add_mul, P_mul_sub a b u v hq h]
    ring
  rw [h₁, h₂]
  ring

/-- BK09 (4.34) as exact division in the series ring, before evaluation. -/
theorem Q_product (h : a ≠ b) :
    Q q a b u v * Q q b a v u * ((X v - X u) ^ arrows a b * (X u - X v) ^ arrows b a) =
      (1 - P q a b u v) * (C q + P q a b u v) := by
  rw [P_product a b u v hq h, Q, Q, ite_eq_right h, ite_eq_right h.symm]
  have cases' (i j : Fin (m + 2)) : arrows i j = 0 ∨ arrows i j = 1 := by
    unfold arrows
    split <;> simp
  rcases cases' a b with hab | hab <;> rcases cases' b a with hba | hba <;>
    simp only [hab, hba, zero_ne_one, ↓reduceIte, pow_zero, pow_one, neg_inv_sub a b u v hq h]
  · ring
  · rw [Y_sub_of_reverse a b u v hq hba]
    ring
  · rw [Y_sub_of_arrow a b u v hq hab]
    ring
  · rw [Y_sub_of_arrow a b u v hq hab, Y_sub_of_reverse a b u v hq hba]
    ring

omit hq
variable (q) (σ : Equiv.Perm (Fin d))

private theorem rename_inv (f : MvPowerSeries (Fin d) k) :
    rename σ f⁻¹ = (rename σ f)⁻¹ := by
  by_cases h : constantCoeff f = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr h, map_zero,
      MvPowerSeries.inv_eq_zero.mpr (by rw [constantCoeff_rename, h])]
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [constantCoeff_rename]; exact h),
    ← map_mul, MvPowerSeries.inv_mul_cancel _ h, map_one]

/-- BK09 (4.26), transporting the strand with its label. -/
theorem rename_Y : rename σ (Y q a u) = Y q a (σ u) := by
  simp only [Y, map_mul, rename_C, map_sub, map_one, rename_X]

/-- Transport for BK09 (4.34)–(4.35). -/
theorem rename_Q : rename σ (Q q a b u v) = Q q a b (σ u) (σ v) := by
  simp only [Q, apply_ite (rename σ), map_one, map_mul, map_sub, map_add, map_pow, rename_C,
    rename_inv, rename_Y, rename_X]

end BrundanKleshchev.Hecke
