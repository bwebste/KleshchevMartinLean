/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.PowerSeries
import BrundanKleshchev.Quiver

/-!
# The normalizing series of BK09 §3.3

Use two arbitrary strand positions and their two residues as arguments. This makes
(3.24) and (3.29) instances of renaming, also for the nonadjacent pair in the braid.
-/

noncomputable section

open MvPowerSeries

namespace BrundanKleshchev.DegenerateData

variable {m d : ℕ} (k : Type*) [Field k] (a b : Fin d) (i j : Fin (m + 2))

local notation "S" => MvPowerSeries (Fin d) k

/-- The denominator of BK09 (3.22). -/
def denominator : S := C ((i.val : k) - j.val) + X a - X b

/-- BK09 (3.22). -/
def pSeries : S := if i = j then 1 else (denominator k a b i j)⁻¹

/-- BK09 (3.30). For a forward edge, `-p` cancels the difference of dots
in `1 + p`. On a double edge `1 + p = 1 - p`. -/
def qSeries : S :=
  if i = j then 1 + X b - X a
  else if Quiver.arrows i j = 1 then
    if Quiver.arrows j i = 1 then -pSeries k a b i j
    else -pSeries k a b i j * (1 - pSeries k a b i j)
  else if Quiver.arrows j i = 1 then 1 else 1 - pSeries k a b i j

/-- BK09 (3.27). -/
theorem qSeries_of_eq (h : i = j) : qSeries k a b i j = 1 + X b - X a := by
  rw [qSeries, ite_eq_left h]

variable [CharP k (m + 2)]

private theorem cast_inj {i j : Fin (m + 2)} (h : (i.val : k) = j.val) : i = j :=
  Fin.ext (CharP.natCast_injOn_Iio k (m + 2) i.isLt j.isLt h)

private theorem cast_next : ((i + 1).val : k) = i.val + 1 := by
  rw [Fin.val_add_one]
  split
  · next h =>
    rw [h, Fin.val_last, Nat.cast_zero, ← Nat.cast_succ]
    exact (CharP.cast_eq_zero k (m + 2)).symm
  · rw [Nat.cast_succ]

private theorem arrows_iff :
    Quiver.arrows i j = 1 ↔ (j.val : k) = i.val + 1 := by
  rw [← cast_next k i]
  simp only [Quiver.arrows, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact ⟨fun h => by rw [h], cast_inj k⟩

/-- Distinct residues give a unit denominator in BK09 (3.22). -/
theorem denominator_ne (h : i ≠ j) : constantCoeff (denominator k a b i j) ≠ 0 := by
  simpa [denominator] using sub_ne_zero.mpr (mt (cast_inj k (i := i) (j := j)) h)

/-- The inverse in BK09 (3.22). -/
theorem denominator_mul_p (h : i ≠ j) :
    denominator k a b i j * pSeries k a b i j = 1 := by
  rw [pSeries, ite_eq_right h, MvPowerSeries.mul_inv_cancel _ (denominator_ne k a b i j h)]

/-- BK09 (3.23) after exchanging the variables and labels. -/
theorem pSeries_flip (h : i ≠ j) :
    pSeries k b a j i = -pSeries k a b i j := by
  have hd : denominator k b a j i = -denominator k a b i j := by
    unfold denominator
    rw [← neg_sub (i.val : k), map_neg]
    ring
  symm
  conv_rhs => rw [pSeries, ite_eq_right h.symm]
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (denominator_ne k b a j i h.symm), hd,
    neg_mul_neg, mul_comm, denominator_mul_p k a b i j h]

private theorem forward (h : i ≠ j) (hij : Quiver.arrows i j = 1) :
    -pSeries k a b i j * (X b - X a) = 1 + pSeries k a b i j := by
  have hd := denominator_mul_p k a b i j h
  have e : (i.val : k) - j.val = -1 := by rw [(arrows_iff k i j).mp hij]; ring
  rw [denominator, e, map_neg, map_one] at hd
  linear_combination hd

private theorem double (hij : Quiver.arrows i j = 1) (hji : Quiver.arrows j i = 1) :
    (1 : S) = -1 := by
  have hi := (arrows_iff k i j).mp hij
  have hj := (arrows_iff k j i).mp hji
  have e : (1 : k) = -1 := by linear_combination -hi - hj
  simpa using congrArg (C (σ := Fin d)) e

/-- The exact quotient in the double-edge case of BK09 (3.30). -/
theorem qSeries_double (h : i ≠ j) (hij : Quiver.arrows i j = 1)
    (hji : Quiver.arrows j i = 1) :
    qSeries k a b i j * (X b - X a) = 1 - pSeries k a b i j := by
  rw [qSeries, ite_eq_right h, ite_eq_left hij, ite_eq_left hji, forward k a b i j h hij]
  have hp := congrArg (· * pSeries k a b i j) (double (d := d) k i j hij hji)
  simp only [neg_mul, one_mul] at hp
  simpa only [sub_eq_add_neg] using congrArg (1 + ·) hp

/-- The exact quotient for a single forward edge in BK09 (3.30). -/
theorem qSeries_forward (h : i ≠ j) (hij : Quiver.arrows i j = 1)
    (hji : Quiver.arrows j i ≠ 1) :
    qSeries k a b i j * (X b - X a) = 1 - pSeries k a b i j ^ 2 := by
  rw [qSeries, ite_eq_right h, ite_eq_left hij, ite_eq_right hji, mul_right_comm, forward k a b i j h hij]
  ring

/-- Invertibility required in BK09 (3.32). -/
theorem qSeries_ne : constantCoeff (qSeries k a b i j) ≠ 0 := by
  by_cases h : i = j
  · simp [qSeries_of_eq k a b i j h]
  have hp : constantCoeff (pSeries k a b i j) = ((i.val : k) - j.val)⁻¹ := by
    simp [pSeries, h, denominator, constantCoeff_inv]
  have hn : (i.val : k) - j.val ≠ 0 := sub_ne_zero.mpr (mt (cast_inj k) h)
  have hs (hji : Quiver.arrows j i ≠ 1) : 1 - ((i.val : k) - j.val)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, inv_eq_one, sub_eq_iff_eq_add, add_comm (1 : k)]
    exact mt (arrows_iff k j i).mpr hji
  rw [qSeries, ite_eq_right h]
  split_ifs with hij hji hji <;> simp [*]

/-- BK09 (3.28), with the exact denominators multiplied through. The second
factor has both the labels and variables interchanged. -/
theorem qSeries_product (h : i ≠ j) :
    qSeries k a b i j * qSeries k b a j i *
      ((X b - X a) ^ Quiver.arrows i j * (X a - X b) ^ Quiver.arrows j i) =
      1 - pSeries k a b i j ^ 2 := by
  have zero {u v : Fin (m + 2)} (h : Quiver.arrows u v ≠ 1) : Quiver.arrows u v = 0 := by
    unfold Quiver.arrows at *
    split <;> simp_all
  by_cases hij : Quiver.arrows i j = 1
  · by_cases hji : Quiver.arrows j i = 1
    · rw [hij, hji, pow_one, pow_one, mul_mul_mul_comm,
        qSeries_double k a b i j h hij hji, qSeries_double k b a j i h.symm hji hij,
        pSeries_flip k a b i j h]
      ring
    · have ht : qSeries k b a j i = 1 := by simp [qSeries, h.symm, hij, hji]
      rw [hij, zero hji, pow_one, pow_zero, mul_one, ht, mul_one,
        qSeries_forward k a b i j h hij hji]
  · by_cases hji : Quiver.arrows j i = 1
    · have ht : qSeries k a b i j = 1 := by simp [qSeries, h, hij, hji]
      rw [zero hij, hji, pow_zero, pow_one, one_mul, ht, one_mul,
        qSeries_forward k b a j i h.symm hji hij, pSeries_flip k a b i j h, neg_sq]
    · rw [zero hij, zero hji, pow_zero, pow_zero, mul_one, mul_one]
      simp only [qSeries, ite_eq_right h, ite_eq_right h.symm, ite_eq_right hij,
        ite_eq_right hji, pSeries_flip k a b i j h]
      ring

/-- BK09 (3.24) in arbitrary positions. Renaming sends the two variables to
their images and leaves the pair of residues unchanged. -/
theorem rename_pSeries (w : Equiv.Perm (Fin d)) :
    rename w (pSeries k a b i j) = pSeries k (w a) (w b) i j := by
  by_cases h : i = j
  · simp [pSeries, h]
  apply left_inv_eq_right_inv _ (denominator_mul_p k _ _ i j h)
  have he : rename w (denominator k a b i j) = denominator k (w a) (w b) i j := by
    simp [denominator]
  rw [mul_comm, ← he, ← map_mul, denominator_mul_p k a b i j h, map_one]

/-- BK09 (3.29) in arbitrary positions, including the outside pair in the braid. -/
theorem rename_qSeries (w : Equiv.Perm (Fin d)) :
    rename w (qSeries k a b i j) = qSeries k (w a) (w b) i j := by
  unfold qSeries
  split_ifs <;> simp [rename_pSeries]

end BrundanKleshchev.DegenerateData
