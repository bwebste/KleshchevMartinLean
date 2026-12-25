/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.Intertwiner

/-!
# The modified braid relation for degenerate intertwiners

In the calculations for BK09 (3.20), write S, T for the simple reflections,
P, Q for the modified intertwiners, a, b for the adjacent differences and
c for their sum. Exchanging (S, P, a) with (T, Q, b) gives the other braid word.
The capital letters U, V, W denote the inverses of a, b, c on the weight E.
-/

namespace BrundanKleshchev.DegenerateData

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (D : DegenerateData m k A d) [CharP k (m + 2)]

private structure InvOn (E a U : A) : Prop where
  left : U * a = E
  right : a * U = E
  support : E * U = U
  support' : U * E = U

private theorem invOn (u v : Fin d) (i : Fin d → Fin (m + 2)) (h : i u ≠ i v) :
    InvOn (D.weightIdem i) (D.x u - D.x v) (D.xDiffInv u v i h) :=
  ⟨D.xDiffInv_mul_xDiff _ _ _ _, D.xDiff_mul_xDiffInv _ _ _ _,
    D.weightIdem_mul_xDiffInv _ _ _ _, D.xDiffInv_mul_weightIdem _ _ _ _⟩

open scoped IsMulCommutative in
private theorem inv_comm (u v w z : Fin d) (i : Fin d → Fin (m + 2))
    (h : i u ≠ i v) (h' : i w ≠ i z) :
    Commute (D.xDiffInv u v i h) (D.xDiffInv w z i h') := by
  let B := Algebra.adjoin k (D.x '' Set.Iio d)
  have : IsMulCommutative B := Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩ _
    exact D.x_comm p q)
  exact congrArg B.val (mul_comm (⟨_, D.xDiffInv_mem u v i h⟩ : B)
    ⟨_, D.xDiffInv_mem w z i h'⟩)

/- F is the part of a braid word already applied to the weight idempotent.
On unequal labels we keep (3.9) with its denominator cleared. -/
private def Step (P S a F : A) (same : Prop) : Prop :=
  (same → P * F = (S + 1) * F) ∧ (¬same → (P - S) * (a * F) = F)

private theorem step (r : ℕ) (hr : r + 1 < d) (i : Fin d → Fin (m + 2))
    (F : A) (hF : D.weightIdem i * F = F) :
    Step (D.phi r hr) (D.s r) (D.x r - D.x (r + 1)) F
      (i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩) := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  constructor
  · intro h
    rw [← hF, ← mul_assoc, D.phi_mul_weightIdem_of_eq r hr i h, mul_assoc]
  · intro h
    have hc := Commute.sub_left (D.commute_weightIdem i u) (D.commute_weightIdem i v)
    have he : (D.phi r hr - D.s r) * D.weightIdem i = D.xDiffInv u v i h := by
      rw [sub_mul, D.phi_mul_weightIdem_of_ne r hr i h, theta, add_mul, one_mul, mul_assoc,
        D.xDiff_mul_xDiffInv u v i h, add_sub_cancel_left]
    change _ * ((D.x u - D.x v) * F) = F
    conv_lhs => rw [← hF, ← mul_assoc _ (D.weightIdem i), hc.eq, mul_assoc,
      ← mul_assoc, he, ← mul_assoc, D.xDiffInv_mul_xDiff, hF]

private theorem next_weight (r : ℕ) (hr : r + 1 < d) (i : Fin d → Fin (m + 2))
    (F : A) (hF : D.weightIdem i * F = F) :
    D.weightIdem (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) * (D.phi r hr * F) =
      D.phi r hr * F := by
  rw [← mul_assoc, ← D.phi_mul_weightIdem, mul_assoc, hF]

private theorem s_support (r : ℕ) (hr : r + 1 < d) (i : Fin d → Fin (m + 2))
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩) :
    D.weightIdem i * (D.s r * D.weightIdem i) = D.s r * D.weightIdem i := by
  have he := (D.completeOrthogonalIdempotents.idem i).eq
  have hp := D.next_weight r hr i _ he
  rw [show i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ = i from
    funext (Equiv.apply_swap_eq_self h), D.phi_mul_weightIdem_of_eq _ _ _ h,
    add_mul, one_mul, mul_add, he] at hp
  exact add_right_cancel hp

section Calculation

variable {P Q S T a b c E U V W : A}

private theorem expand_one (hu : InvOn E a U) (h : (P - S) * (a * E) = E) :
    P * E = S * E + U := by
  have H := congrArg (· * U) h
  rw [mul_assoc, mul_assoc a, hu.support, hu.right, sub_mul] at H
  exact sub_eq_iff_eq_add'.mp H

private theorem move_inv (hu : InvOn E a U) (hc : Commute a b) (he : Commute b E) :
    Commute U b := by
  show U * b = b * U
  calc
    _ = U * (b * (a * U)) := by rw [hu.right, he.eq, ← mul_assoc, hu.support']
    _ = _ := by rw [← mul_assoc b, ← hc.eq, mul_assoc a, ← mul_assoc, hu.left,
                  ← mul_assoc, ← he.eq, mul_assoc, hu.support]

/- Move the inverse for the second crossing to the original weight. -/
private theorem expand_next {F : A} (hw : InvOn E c W) (hf : F * E = F)
    (hm : a * F = F * c) (h : (P - S) * (a * F) = F) :
    P * F = S * F + F * W := by
  have H := congrArg (· * W) h
  rw [hm, mul_assoc, mul_assoc F, hw.right, hf, sub_mul] at H
  exact sub_eq_iff_eq_add'.mp H

private theorem theta_next {F : A} (hw : InvOn E c W) (hf : F * E = F)
    (hm : a * F = F * c) (h : (P - S) * (a * F) = F) :
    P * F = (S * a + 1) * (F * W) := by
  rw [expand_next hw hf hm h, add_mul, one_mul, mul_assoc S, ← mul_assoc a,
    hm, mul_assoc F, hw.right, hf]

private theorem move_diff {X F : A} (hm : b * X = X * c) (hf : c * F = F * c) :
    b * (X * F) = X * F * c := by
  rw [← mul_assoc, hm, mul_assoc, hf, mul_assoc]

/- Case 1. The three denominators transported to the right are b, c, a. -/
private theorem distinct_word (hv : InvOn E b V) (hw : InvOn E c W)
    (he : E * E = E) (hwb : Commute W b)
    (hp : P * E = (S * a + 1) * U)
    (hb : b * (P * E) = P * E * c) (hc : c * (P * E) = P * E * b)
    (ht : a * (T * b + 1) = (T * b + 1) * c)
    (hq : (Q - T) * (b * (P * E)) = P * E)
    (hp' : (P - S) * (a * (Q * (P * E))) = Q * (P * E)) :
    P * (Q * (P * E)) = (S * a + 1) * (T * b + 1) * (S * a + 1) * (U * W * V) := by
  have h₁ : P * E * E = P * E := by rw [mul_assoc, he]
  have h₂ := theta_next hw h₁ hb hq
  have h₃ : Q * (P * E) * E = Q * (P * E) := by rw [mul_assoc, h₁]
  have h₄ : a * (Q * (P * E)) = Q * (P * E) * b := by
    rw [h₂, ← mul_assoc, ht, mul_assoc, ← mul_assoc c, hc, mul_assoc (P * E)]
    simp only [mul_assoc, hwb.eq]
  rw [theta_next hv h₃ h₄ hp', h₂, hp]
  simp only [mul_assoc]

/- Cases 2 and 3. The equal pair is crossed by S. -/
private theorem inverse_slide (hv : InvOn E b V) (hw : InvOn E c W)
    (hs : E * (S * E) = S * E) (hb : b * S = S * c + 1) (hc : c * S = S * b - 1)
    (hvw : Commute V W) :
    V * (S * E) = S * W - V * W ∧ W * (S * E) = S * V + V * W ∧
      V * W * (S * E) = S * (V * W) := by
  have hs' {Y : A} (hy : E * Y = Y) : E * (S * Y) = S * Y := by
    rw [← hy, ← mul_assoc S, ← mul_assoc, hs]
  have h₁ : V * (S * E) = S * W - V * W := by
    have H := congrArg (fun x => V * (x * W)) hb
    rw [mul_assoc b, ← mul_assoc, hv.left, hs' hw.support, add_mul, mul_assoc S,
      hw.right, one_mul, mul_add] at H
    exact eq_sub_of_add_eq H.symm
  have h₂ : W * (S * E) = S * V + V * W := by
    have H := congrArg (fun x => W * (x * V)) hc
    rw [mul_assoc c, ← mul_assoc, hw.left, hs' hv.support, sub_mul, mul_assoc S,
      hv.right, one_mul, mul_sub, ← hvw.eq] at H
    exact sub_eq_iff_eq_add.mp H.symm
  refine ⟨h₁, h₂, ?_⟩
  have h₃ := congrArg (· * V) h₁
  rw [mul_assoc V, mul_assoc S, hv.support, sub_mul, mul_assoc S, mul_assoc V,
    ← hvw.eq] at h₃
  rw [mul_assoc, h₂, mul_add, h₃, sub_add_cancel]

private theorem equal_pair (hv : InvOn E b V) (hw : InvOn E c W) (he : E * E = E)
    (hs : E * (S * E) = S * E) (hb : b * S = S * c + 1) (hc : c * S = S * b - 1)
    (hvw : Commute V W) (hS : S * S = 1) (hT : T * T = 1) (hst : S * T * S = T * S * T)
    (hp : P * E = (S + 1) * E) (hq : (Q - T) * (b * E) = E)
    (ha : a * (Q * E) = Q * E * c) (hp' : (P - S) * (a * (Q * E)) = Q * E)
    (hq' : Q * (P * (Q * E)) = (T + 1) * (P * (Q * E))) :
    P * (Q * (P * E)) = Q * (P * (Q * E)) := by
  obtain ⟨h₁, h₂, h₃⟩ := inverse_slide hv hw hs hb hc hvw
  have h₄ : P * (Q * E) = S * T * E + S * V + T * W + V * W := by
    rw [expand_next hw (show Q * E * E = Q * E by rw [mul_assoc, he]) ha hp',
      expand_one hv hq, mul_add, add_mul, mul_assoc T, hw.support]
    noncomm_ring
  have h₅ : P * (Q * E) * (S * E) = T * (P * (Q * E)) := by
    rw [h₄, add_mul, add_mul, add_mul, mul_assoc (S * T), hs, mul_assoc S V,
      h₁, mul_assoc T W, h₂, h₃]
    linear_combination (norm := noncomm_ring) hst * E + hS * W - hT * W
  rw [mul_assoc P, mul_assoc Q, hs] at h₅
  rw [hp, hq', add_mul, one_mul, mul_add, mul_add, h₅, add_mul, one_mul]

/- Case 4. First expand the outside P across the middle T. The term
(P - S) P E is evaluated by (3.19). -/
private theorem outer_equal_word (hu : InvOn E a U) (hv : InvOn E b V)
    (he : E * E = E) (hS : S * S = 1) (ha : a * T = T * c + 1)
    (hp : (P - S) * (a * E) = E) (hc : c * (P * E) = P * E * b)
    (hq : Q * (P * E) = (T + 1) * (P * E))
    (hp' : (P - S) * (a * (Q * (P * E))) = Q * (P * E))
    (hpp : (P - S) * (a * (P * E)) = P * E)
    (hsq : P ^ 2 * E = E - U ^ 2) :
    P * (Q * (P * E)) =
      S * T * S * E + S * T * U + T * S * V + (S + T) * (U * V) +
        U * (U * V) + E - U ^ 2 := by
  have h₁ := expand_one hu hp
  have h₂ : (P - S) * (P * E) = -(P * E * U) := by
    rw [sub_mul, ← mul_assoc P, ← sq, hsq, h₁, mul_add, ← mul_assoc S, hS, one_mul,
      add_mul, mul_assoc S, hu.support]
    noncomm_ring
  have h₃ : (P - S) * (T * (P * E)) = T * (P * E) * V + P * E * (U * V) := by
    rw [hq, add_mul, one_mul, mul_add, mul_add, hpp, add_left_inj,
      ← mul_assoc a, ha, add_mul, one_mul, mul_assoc T, hc, mul_add, h₂] at hp'
    have H := congrArg (· * V) hp'
    simp only [mul_assoc, hv.right, he, add_mul, neg_mul] at H
    rw [← eq_sub_iff_add_eq] at H
    simpa only [mul_assoc, sub_neg_eq_add] using H
  rw [hq, add_mul, one_mul, mul_add, ← mul_assoc P P, ← sq, hsq,
    show P * (T * (P * E)) = S * (T * (P * E)) +
      (T * (P * E) * V + P * E * (U * V)) from sub_eq_iff_eq_add'.mp
        (by rw [← sub_mul, h₃]), h₁]
  have huv : E * (U * V) = U * V := by rw [← mul_assoc, hu.support]
  simp only [add_mul, mul_add, mul_assoc, hv.support, huv]
  noncomm_ring

private theorem outer_equal_finish (hu : InvOn E a U) (hv : InvOn E b V)
    (huv : Commute U V) (hst : S * T * S = T * S * T)
    (hl : P * (Q * (P * E)) =
      S * T * S * E + S * T * U + T * S * V + (S + T) * (U * V) +
        U * (U * V) + E - U ^ 2)
    (hr : Q * (P * (Q * E)) =
      T * S * T * E + T * S * V + S * T * U + (T + S) * (V * U) +
        V * (V * U) + E - V ^ 2) :
    P * (Q * (P * E)) = Q * (P * (Q * E)) + (U - V) * (U * V - U - V) * E := by
  rw [hl, hr, hst, ← huv.eq, mul_assoc (U - V), sub_mul, sub_mul, sub_mul,
    mul_assoc U, hv.support', hu.support']
  linear_combination (norm := noncomm_ring) huv.eq

private theorem all_equal (hS : S * S = 1) (hT : T * T = 1) (hst : S * T * S = T * S * T)
    (hp : P * E = (S + 1) * E) (hq : Q * E = (T + 1) * E)
    (hqp : Q * (P * E) = (T + 1) * (P * E)) (hpq : P * (Q * E) = (S + 1) * (Q * E))
    (hl : P * (Q * (P * E)) = (S + 1) * (Q * (P * E)))
    (hr : Q * (P * (Q * E)) = (T + 1) * (P * (Q * E))) :
    P * (Q * (P * E)) = Q * (P * (Q * E)) + P * E - Q * E := by
  have h : (S + 1) * (T + 1) * (S + 1) + T = (T + 1) * (S + 1) * (T + 1) + S := by
    linear_combination (norm := noncomm_ring) hst + hS - hT
  rw [hl, hr, hqp, hpq, hp, hq]
  linear_combination (norm := noncomm_ring) h * E

end Calculation

omit [CharP k (m + 2)] in
private theorem adjacent_relations (r : ℕ) (hr : r + 2 < d) :
    let a := D.x r - D.x (r + 1)
    let b := D.x (r + 1) - D.x (r + 2)
    let c := D.x r - D.x (r + 2)
    b * D.s r = D.s r * c + 1 ∧ c * D.s r = D.s r * b - 1 ∧
    a * D.s (r + 1) = D.s (r + 1) * c + 1 ∧ c * D.s (r + 1) = D.s (r + 1) * a - 1 ∧
    b * D.theta r = D.theta r * c ∧ c * D.theta r = D.theta r * b ∧
    a * D.theta (r + 1) = D.theta (r + 1) * c ∧ c * D.theta (r + 1) = D.theta (r + 1) * a := by
  have h : r + 1 < d := by omega
  have hs := D.s_x_comm r (r + 2) h hr (by omega) (by omega)
  have ht := D.s_x_comm (r + 1) r hr (by omega) (by omega) (by omega)
  have hs' := D.theta_x_comm r (r + 2) h hr (by omega) (by omega)
  have ht' := D.theta_x_comm (r + 1) r hr (by omega) (by omega) (by omega)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_mul, mul_sub, D.s_x _ h, hs]
    noncomm_ring
  · rw [sub_mul, mul_sub, D.s_x_succ _ h, hs]
    noncomm_ring
  · rw [sub_mul, mul_sub, ht, D.s_x_succ _ hr]
    noncomm_ring
  · rw [sub_mul, mul_sub, ht, D.s_x _ hr]
    noncomm_ring
  · rw [sub_mul, mul_sub, hs', D.theta_mul_x _ h]
  · rw [sub_mul, mul_sub, hs', D.theta_mul_x_succ _ h]
  · rw [sub_mul, mul_sub, ht', D.theta_mul_x_succ _ hr]
  · rw [sub_mul, mul_sub, ht', D.theta_mul_x _ hr]

private theorem inv_comm_diff (u v w z : Fin d) (i : Fin d → Fin (m + 2)) (h : i u ≠ i v) :
    Commute (D.xDiffInv u v i h) (D.x w - D.x z) :=
  move_inv (D.invOn u v i h)
    (Commute.sub_left (Commute.sub_right (D.x_comm _ _) (D.x_comm _ _))
      (Commute.sub_right (D.x_comm _ _) (D.x_comm _ _)))
    (Commute.sub_left (D.commute_weightIdem i w) (D.commute_weightIdem i z))

/-- BK09 Lemma 3.1, (3.20). The braid correction vanishes unless the outer labels agree.
When only the outer labels agree, both inverses already include the weight idempotent. -/
theorem phi_braid_mul_weightIdem (r : ℕ) (hr : r + 2 < d) (i : Fin d → Fin (m + 2)) :
    let u : Fin d := ⟨r, by omega⟩
    let v : Fin d := ⟨r + 1, by omega⟩
    let w : Fin d := ⟨r + 2, hr⟩
    let P := D.phi r (by omega)
    let Q := D.phi (r + 1) hr
    P * Q * P * D.weightIdem i =
      if h : i u = i w then
        if h' : i u = i v then (Q * P * Q + P - Q) * D.weightIdem i
        else
          let U := D.xDiffInv u v i h'
          let V := D.xDiffInv v w i (fun e => h' (h.trans e.symm))
          (Q * P * Q + (U - V) * (U * V - U - V)) * D.weightIdem i
      else Q * P * Q * D.weightIdem i := by
  intro u v w P Q
  have h : r + 1 < d := by omega
  have hu : Equiv.swap v w u = u :=
    Equiv.swap_apply_of_ne_of_ne (by simp [u, v]) (by simp [u, w])
  have hw : Equiv.swap u v w = w :=
    Equiv.swap_apply_of_ne_of_ne (by simp [u, w]) (by simp [v, w])
  have he := (D.completeOrthogonalIdempotents.idem i).eq
  have hp := D.step r h i _ he
  have hq := D.step (r + 1) hr i _ he
  have ep := D.next_weight r h i _ he
  have eq := D.next_weight (r + 1) hr i _ he
  have hqp := D.step (r + 1) hr _ _ ep
  have hpq := D.step r h _ _ eq
  have hl := D.step r h _ _ (D.next_weight (r + 1) hr _ _ ep)
  have hr' := D.step (r + 1) hr _ _ (D.next_weight r h _ _ eq)
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hqp hpq hl hr'
  rw [hw] at hqp
  rw [hu] at hpq
  rw [hu, hw, Equiv.swap_apply_left] at hl
  rw [hw, hu, Equiv.swap_apply_right] at hr'
  obtain ⟨hbs, hcs, hat, hct, hbθ, hcθ, haθ, hcθ'⟩ := D.adjacent_relations r hr
  have hS := D.s_mul_self r h
  have hT := D.s_mul_self (r + 1) hr
  have hst := D.braid r hr
  have hP (hne : i u ≠ i v) :
      (D.x v - D.x w) * (P * D.weightIdem i) = P * D.weightIdem i * (D.x u - D.x w) ∧
      (D.x u - D.x w) * (P * D.weightIdem i) = P * D.weightIdem i * (D.x v - D.x w) := by
    unfold P
    rw [D.phi_mul_weightIdem_of_ne _ _ _ hne]
    exact ⟨move_diff hbθ (D.inv_comm_diff u v u w i hne).symm.eq,
      move_diff hcθ (D.inv_comm_diff u v v w i hne).symm.eq⟩
  have hQ (hne : i v ≠ i w) :
      (D.x u - D.x v) * (Q * D.weightIdem i) = Q * D.weightIdem i * (D.x u - D.x w) ∧
      (D.x u - D.x w) * (Q * D.weightIdem i) = Q * D.weightIdem i * (D.x u - D.x v) := by
    unfold Q
    rw [D.phi_mul_weightIdem_of_ne _ _ _ hne]
    exact ⟨move_diff haθ (D.inv_comm_diff v w u w i hne).symm.eq,
      move_diff hcθ' (D.inv_comm_diff v w u v i hne).symm.eq⟩
  by_cases hik : i u = i w
  · rw [dite_eq_left hik]
    by_cases hij : i u = i v
    · -- Case 5
      have hjk := hij.symm.trans hik
      rw [dite_eq_left hij, sub_mul, add_mul]
      simp only [mul_assoc]
      exact all_equal hS hT hst (hp.1 hij) (hq.1 hjk) (hqp.1 hik) (hpq.1 hik)
        (hl.1 hjk) (hr'.1 hij)
    · -- Case 4
      have hjk : i v ≠ i w := fun e => hij (hik.trans e.symm)
      have hpp := D.step r h _ _ ep
      have hqq := D.step (r + 1) hr _ _ eq
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hpp hqq
      have hps := D.phi_sq_mul_weightIdem r h i
      have hqs := D.phi_sq_mul_weightIdem (r + 1) hr i
      rw [dite_eq_right hij] at hps
      rw [dite_eq_right hjk] at hqs
      rw [dite_eq_right hij]
      dsimp only
      rw [add_mul, mul_assoc (P * Q), mul_assoc P Q, mul_assoc (Q * P), mul_assoc Q P]
      have hi := D.invOn u v i hij
      have hj := D.invOn v w i hjk
      exact outer_equal_finish hi hj (D.inv_comm u v v w i hij hjk) hst
        (outer_equal_word hi hj he hS hat (hp.2 hij) (hP hij).2 (hqp.1 hik)
          (hl.2 hjk) (hpp.2 (Ne.symm hij)) hps)
        (outer_equal_word hj hi he hT hbs (hq.2 hjk) (hQ hjk).2 (hpq.1 hik)
          (hr'.2 hij) (hqq.2 (Ne.symm hjk)) hqs)
  rw [dite_eq_right hik]
  simp only [mul_assoc]
  have hinv := D.invOn u w i hik
  by_cases hij : i u = i v
  · -- Case 2
    have hjk : i v ≠ i w := fun e => hik (hij.trans e)
    exact equal_pair (D.invOn v w i hjk) hinv he (D.s_support r h i hij) hbs hcs
      (D.inv_comm v w u w i hjk hik) hS hT hst (hp.1 hij) (hq.2 hjk)
      (hQ hjk).1 (hpq.2 hik) (hr'.1 hij)
  by_cases hjk : i v = i w
  · -- Case 3
    exact (equal_pair (D.invOn u v i hij) hinv he (D.s_support (r + 1) hr i hjk) hat hct
      (D.inv_comm u v u w i hij hik) hT hS hst.symm (hq.1 hjk) (hp.2 hij)
      (hP hij).1 (hqp.2 hik) (hl.1 hjk)).symm
  -- Case 1
  have left := distinct_word (D.invOn v w i hjk) hinv he (D.inv_comm_diff u w v w i hik)
    (D.phi_mul_weightIdem_of_ne r h i hij) (hP hij).1 (hP hij).2 haθ
    (hqp.2 hik) (hl.2 hjk)
  have right := distinct_word (D.invOn u v i hij) hinv he (D.inv_comm_diff u w u v i hik)
    (D.phi_mul_weightIdem_of_ne (r + 1) hr i hjk) (hQ hjk).1 (hQ hjk).2 hbθ
    (hpq.2 hik) (hr'.2 hij)
  have ht := D.theta_braid r hr
  unfold theta at ht
  rw [left, right, ht, (D.inv_comm u v u w i hij hik).eq, mul_assoc _ _ (D.xDiffInv v w i hjk),
    (D.inv_comm u v v w i hij hjk).eq, ← mul_assoc (D.xDiffInv u w i hik),
    (D.inv_comm u w v w i hik hjk).eq]

end BrundanKleshchev.DegenerateData
