/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! # Degenerate intertwiners and the adjacent braid (BK09 (3.10), (3.12)–(3.13)) -/

namespace BrundanKleshchev.DegenerateData

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (D : DegenerateData m k A d)

/-- The other mixed relation from BK09 (3.3)–(3.4). -/
theorem s_x (r : ℕ) (hr : r + 1 < d) :
    D.s r * D.x r = D.x (r + 1) * D.s r - 1 := by
  have h := (D.s_commute_sum_prod r hr).1.eq
  rw [mul_add, add_mul, D.s_x_succ r hr] at h
  linear_combination (norm := noncomm_ring) h

/-- BK09 (3.10), swapping strands `r` and `r + 1`. -/
def theta (r : ℕ) : A := D.s r * (D.x r - D.x (r + 1)) + 1

/-- BK09 (3.12) on the first strand. -/
theorem theta_mul_x (r : ℕ) (hr : r + 1 < d) :
    D.theta r * D.x r = D.x (r + 1) * D.theta r := by
  unfold theta
  rw [add_mul, mul_assoc, (Commute.sub_left (Commute.refl _) (D.x_comm _ _)).eq,
    ← mul_assoc, D.s_x r hr]
  noncomm_ring

/-- BK09 (3.12) on the second strand. -/
theorem theta_mul_x_succ (r : ℕ) (hr : r + 1 < d) :
    D.theta r * D.x (r + 1) = D.x r * D.theta r := by
  unfold theta
  rw [add_mul, mul_assoc, (Commute.sub_left (D.x_comm _ _) (Commute.refl _)).eq,
    ← mul_assoc, D.s_x_succ r hr]
  noncomm_ring

/-- BK09 (3.12) away from the crossing. -/
theorem theta_x_comm (r t : ℕ) (hr : r + 1 < d) (ht : t < d)
    (h : t ≠ r) (h' : t ≠ r + 1) : D.theta r * D.x t = D.x t * D.theta r :=
  (Commute.add_left (Commute.mul_left (D.s_x_comm r t hr ht h h')
    (Commute.sub_left (D.x_comm _ _) (D.x_comm _ _))) (Commute.one_left _)).eq

/- Move the differences a, b, c = a + b to the right. The resulting expression is
symmetric under exchanging (S,a) and (T,b), up to the Coxeter braid. -/
private theorem braid_expansion (S T a b c : A) (hc : c = a + b) (hS : S * S = 1)
    (ha : a * T = T * c + 1) (hb : b * S = S * c + 1) (hs : c * S = S * b - 1) :
    (S * a + 1) * (T * b + 1) * (S * a + 1) =
      S * T * S * (b * c * a) + S * T * (c * b) + T * S * (c * a) +
        b * a + (S + T) * c + 1 := by
  have hcb : c * b * S = S * (b * c) := by
    rw [mul_assoc, hb, mul_add, ← mul_assoc, hs]
    noncomm_ring
  have h₂ : (S * a + 1) * (T * b + 1) = S * T * (c * b) + S * c + T * b + 1 := by
    linear_combination (norm := noncomm_ring) S * ha * b - S * hc
  rw [h₂]
  linear_combination (norm := noncomm_ring)
    S * T * hcb * a + S * hs * a + hS * b * a + T * hb * a - T * hc

/-- BK09 (3.13) for adjacent crossings. -/
theorem theta_braid (r : ℕ) (hr : r + 2 < d) :
    D.theta r * D.theta (r + 1) * D.theta r = D.theta (r + 1) * D.theta r * D.theta (r + 1) := by
  let a := D.x r - D.x (r + 1)
  let b := D.x (r + 1) - D.x (r + 2)
  let c := D.x r - D.x (r + 2)
  have h : r + 1 < d := by omega
  have hc : c = a + b := by unfold a b c; abel
  have ha : a * D.s (r + 1) = D.s (r + 1) * c + 1 := by
    unfold a c
    rw [sub_mul, mul_sub, D.s_x_comm _ _ hr (by omega) (by omega) (by omega),
      D.s_x_succ _ hr]
    noncomm_ring
  have hb : b * D.s r = D.s r * c + 1 := by
    unfold b c
    rw [sub_mul, mul_sub, D.s_x _ h, D.s_x_comm _ _ h hr (by omega) (by omega)]
    noncomm_ring
  have hs : c * D.s r = D.s r * b - 1 := by
    unfold c b
    rw [sub_mul, mul_sub, D.s_x_succ _ h, D.s_x_comm _ _ h hr (by omega) (by omega)]
    noncomm_ring
  have ht : c * D.s (r + 1) = D.s (r + 1) * a - 1 := by
    unfold c a
    rw [sub_mul, mul_sub, D.s_x_comm _ _ hr (by omega) (by omega) (by omega), D.s_x _ hr]
    noncomm_ring
  have hab : Commute a b := Commute.sub_left (Commute.sub_right (D.x_comm _ _) (D.x_comm _ _))
    (Commute.sub_right (D.x_comm _ _) (D.x_comm _ _))
  have he : b * c * a = a * c * b := by
    rw [hc, mul_add, mul_add, add_mul, add_mul, ← hab.eq, mul_assoc a, mul_assoc b,
      ← hab.eq, ← mul_assoc, ← mul_assoc, ← hab.eq, add_comm]
  unfold theta
  rw [braid_expansion _ _ a b c hc (D.s_mul_self _ h) ha hb hs,
    braid_expansion _ _ b a c (hc.trans (add_comm _ _)) (D.s_mul_self _ hr) hb ha ht,
    he, D.braid _ hr, hab.eq, add_comm (D.s r) (D.s (r + 1))]
  abel

end BrundanKleshchev.DegenerateData
