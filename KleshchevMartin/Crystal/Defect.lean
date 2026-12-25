/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.AffineA
import Categorification.QuantumGroup.PreF

/-! # The defect

We compute the change in `eq:defect` under addition or removal of copies of a simple root.
The paper's weight Λ − β is the negative of Ellis's `blockWeight`.
We use Ellis's symmetric multiset form `wdot C.dot` (symmetry by `wdot_comm C.dot C.symm`).
-/

open Categorification.QuantumGroup

namespace KleshchevMartin

section Defect

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : CartanDatum I}
  (RD : UDot.WeightDatum C X Y) (Λ : X)

/-- Twice the defect in the paper's Defect subsection (`eq:defect`).
The factor on the coroot pairing is twice the symmetrizer. -/
def twiceDefect (β : Multiset I) : ℤ :=
  (β.map fun i => C.dot i i * RD.pair (RD.iY i) Λ).sum - wdot C.dot β β

private theorem pair_sum_roots (j : I) (β : Multiset I) :
    C.dot j j * RD.pair (RD.iY j) (β.map RD.iX).sum = 2 * (β.map (C.dot j)).sum := by
  induction β using Multiset.induction_on with
  | empty => simp
  | cons i β ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, mul_add, ih,
      RD.pair_iY_iX, Int.mul_ediv_cancel' (C.dvd_two_mul j i)]

/-- `eq:defect` for adding copies of a simple root, with arbitrary root lengths. -/
theorem twiceDefect_add_replicate (β : Multiset I) (j : I) (n : ℕ) :
    twiceDefect RD Λ (β + Multiset.replicate n j) = twiceDefect RD Λ β +
      C.dot j j * n * (RD.pair (RD.iY j) (Λ - (β.map RD.iX).sum) - n) := by
  unfold twiceDefect
  rw [wdot_add_left, wdot_add_right, wdot_add_right,
    wdot_comm C.dot C.symm β (Multiset.replicate n j), map_sub]
  simp only [wdot, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul]
  linear_combination (n : ℤ) * pair_sum_roots RD j β

/-- `eq:defect` for removing copies of a simple root, with arbitrary root lengths. -/
theorem twiceDefect_sub_replicate [DecidableEq I] (β : Multiset I) (j : I) (n : ℕ)
    (h : n ≤ β.count j) :
    twiceDefect RD Λ (β - Multiset.replicate n j) = twiceDefect RD Λ β +
      C.dot j j * (-(n : ℤ)) * (RD.pair (RD.iY j) (Λ - (β.map RD.iX).sum) + n) := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp h)
  rw [add_comm (Multiset.replicate n j), add_tsub_cancel_right, twiceDefect_add_replicate]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, map_sub, map_add, map_nsmul, RD.pair_iY_iX_self, nsmul_eq_mul]
  ring

end Defect

end KleshchevMartin
