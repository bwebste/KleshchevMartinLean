/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.KLR.Dimension
import BrundanKleshchev.Quiver

/-!
# Dimension of the level-one cyclotomic KLR algebra of BK's quiver

`finrank_cycKLRΛ₀` specializes the Hu–Shi count `Dimension.finrank_eq_factorial`
to the cyclic orientation of BK09 (1.6)–(1.15) for `e = m + 2 ≥ 2`. Each vertex
of `Γ_e` has one incoming and one outgoing arrow. At `e = 2` both meet the same
neighbour, giving a single off-diagonal entry `-2` and again a zero column sum.
-/

open Categorification.KLR Categorification.QuantumGroup Categorification.QuantumGroup.UDot

noncomputable section

namespace BrundanKleshchev

namespace Quiver

variable {m : ℕ}
local notation "I" => Fin (m + 2)

/-- The Cartan datum of BK09 (1.14), with both arrows counted for a double edge. -/
def cartanDatum (m : ℕ) : CartanDatum (Fin (m + 2)) where
  dot i j := if i = j then 2 else -((arrows i j : ℤ) + arrows j i)
  symm i j := by simp only [eq_comm (a := i) (b := j), add_comm (arrows i j : ℤ)]
  dot_self_pos i := by simp
  dot_self_even i := by simp
  dot_nonpos i j h := by simp [h]
  dvd_two_mul i j := by
    rw [ite_eq_left rfl]
    exact dvd_mul_right 2 _

private theorem sum_cartan (j : I) : ∑ i, A (cartanDatum m) i j = 0 := by
  have entry (i : I) : A (cartanDatum m) i j =
      (if i = j then 2 else 0) - ((arrows i j : ℤ) + arrows j i) := by
    by_cases h : i = j
    · subst i
      simp [A, cartanDatum, arrows, left_eq_add]
    · simp [A, cartanDatum, h]
  have hin : ∑ i, arrows i j = 1 := by simp [arrows, ← sub_eq_iff_eq_add]
  have hout : ∑ i, arrows j i = 1 := by simp [arrows]
  simp_rw [entry]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hin, hout]
  simp

open MvPolynomial in
/-- The crossing polynomials of BK09 (1.14) satisfy Rouquier's conditions,
including the double edge `i ⇄ j` at `e = 2`. -/
theorem isRouquierQ (k : Type*) [CommRing k] :
    IsRouquierQ (cartanDatum m) (Q k) where
  symm i j h := by simp [Q, h, h.symm, mul_comm]
  homogeneous i j h := by
    have h₀ := isWeightedHomogeneous_X k ![(2 : ℤ), 2] (0 : Fin 2)
    have h₁ := isWeightedHomogeneous_X k ![(2 : ℤ), 2] (1 : Fin 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
    simp only [Q, cartanDatum, h, ite_false, ite_true]
    convert ((h₀.sub h₁).pow (arrows i j)).mul ((h₁.sub h₀).pow (arrows j i)) using 1
    simp only [nsmul_eq_mul]
    ring
  unit_coeff i j h := by
    simp only [Q, CartanDatum.dij, cartanDatum, h, ite_false, ite_true, arrows]
    split_ifs <;> norm_num [mul_sub, coeff_mul_X', Finsupp.mem_support_iff,
      ← Finsupp.single_tsub]

end Quiver

/-- For BK's cyclic quiver (`e = m + 2 ≥ 2`), the level-one algebra of BK09
(1.6)–(1.15) has dimension `d!` over any field. This is the dimension count
used in both cases of the BK09 Main Theorem. -/
theorem finrank_cycKLRΛ₀ (m : ℕ) (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (CycKLRΛ₀ m k d) = d.factorial :=
  Dimension.finrank_eq_factorial (Λ := fun i => if i = 0 then 1 else 0)
    (Quiver.isRouquierQ (m := m) k) Quiver.sum_cartan (by simp) d

end BrundanKleshchev
