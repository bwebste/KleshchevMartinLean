/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Concat

/-!
# Corners for the blocks of BK09 (1.3) and (1.4), Theorems 3.2 and 4.2

We use `Categorification.KLR.cornerAlgebra` on Mathlib's `IsIdempotentElem.Corner`.
Restriction of an element commuting with the block idempotent acts by the original
element on either side of the corner.
-/

noncomputable section

open Categorification.KLR

namespace BrundanKleshchev

/-- By completeness in BK09 (1.7), equality can be tested on all right projections. -/
theorem eq_of_mul_eq_of_sum_eq_one {ι A : Type*} [Fintype ι] [Semiring A] {e : ι → A}
    (he : ∑ i, e i = 1) {x z : A} (h : ∀ i, x * e i = z * e i) : x = z := by
  simpa only [← Finset.mul_sum, he, mul_one] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)

variable {A : Type*} [Ring A] {f : A} (hf : IsIdempotentElem f)

/-- Restrict a block-preserving element to the corner in BK09 (1.4). -/
def restrict (x : A) (h : Commute x f) : hf.Corner :=
  Corner.mkComm x h.eq.symm

/-- Left multiplication after restriction to the block of BK09 (1.4). -/
theorem restrict_mul_val (x : A) (h : Commute x f) (z : hf.Corner) :
    (restrict hf x h * z).val = x * z.val := by
  change x * f * z.val = _
  rw [mul_assoc, Corner.E_mul_val]

/-- Right multiplication after restriction to the block of BK09 (1.4). -/
theorem val_mul_restrict (z : hf.Corner) (x : A) (h : Commute x f) :
    (z * restrict hf x h).val = z.val * x := by
  change z.val * (x * f) = _
  rw [h.eq, ← mul_assoc, Corner.val_mul_E]

end BrundanKleshchev

namespace IsIdempotentElem.Corner

variable {A : Type*} [Ring A] {f : A} {h : IsIdempotentElem f}
  {k : Type*} [CommRing k] [Algebra k A]

/-- The inclusion of the block in BK09 (1.4) is injective. -/
theorem incl_injective : Function.Injective (cornerVal h) := Corner.val_injective

/-- The inclusion of the block in BK09 (1.4) respects scalar multiplication. -/
theorem incl_smul (c : k) (z : h.Corner) : cornerVal h (c • z) = c • cornerVal h z :=
  Corner.val_smul c z

end IsIdempotentElem.Corner
