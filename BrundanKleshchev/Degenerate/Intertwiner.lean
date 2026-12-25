/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.Theta
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Degenerate intertwiners (BK09 §3.2)

All weights are taken together. The two sums in (3.9) are written as a single
sum with a case split. As in `DegenerateData`, strand indices start at zero.
-/

namespace BrundanKleshchev.DegenerateData

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (D : DegenerateData m k A d)

private theorem polynomial_commute {u v : A}
    (hu : u ∈ Algebra.adjoin k (D.x '' Set.Iio d))
    (hv : v ∈ Algebra.adjoin k (D.x '' Set.Iio d)) : Commute u v := by
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hv
  rintro _ ⟨s, _, rfl⟩
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hu
  rintro _ ⟨t, _, rfl⟩
  exact D.x_comm _ _

private theorem x_mem (r : Fin d) : D.x r ∈ Algebra.adjoin k (D.x '' Set.Iio d) :=
  Algebra.subset_adjoin ⟨r, r.isLt, rfl⟩

variable [CharP k (m + 2)]

section Inverse

variable (r s : Fin d) (i : Fin d → Fin (m + 2))

open scoped IsMulCommutative in
private theorem exists_xDiffInv (h : i r ≠ i s) :
    ∃ y ∈ Algebra.adjoin k (D.x '' Set.Iio d), y * D.weightIdem i = y ∧
      (D.x r - D.x s) * y = D.weightIdem i := by
  let B := Algebra.adjoin k (D.x '' Set.Iio d)
  have hc : (D.x '' Set.Iio d).Pairwise Commute := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ _
    exact D.x_comm a b
  have : IsMulCommutative B := Algebra.isMulCommutative_adjoin k hc
  let x (t : Fin d) : B := ⟨D.x t, D.x_mem t⟩
  let e : B := ⟨D.weightIdem i, D.weightIdem_mem i⟩
  have he : IsIdempotentElem e := Subtype.ext (D.completeOrthogonalIdempotents.idem i).eq
  let a (t : Fin d) : k := (i t).val
  let n (t : Fin d) := (x t - algebraMap k B (a t)) * e
  have hn (t) : IsNilpotent (n t) := by
    obtain ⟨N, hN⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero i t
    refine ⟨N + 1, ?_⟩
    unfold n
    rw [mul_pow, he.pow_succ_eq]
    exact Subtype.ext (pow_mul_eq_zero_of_le (Nat.le_succ N) hN)
  have hne : a r - a s ≠ 0 := sub_ne_zero.mpr (fun H => h (D.weightData.inj H))
  -- Invert the scalar plus its nilpotent perturbation in B, then multiply by e.
  have hu := ((Commute.all _ _).isNilpotent_sub (hn r) (hn s)).isUnit_add_left_of_commute
    (hne.isUnit.map (algebraMap k B)) (Commute.all _ _)
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  have hz' : (x r - x s) * (z * e) = e := by
    have he' := he.eq
    unfold n at hz
    rw [map_sub] at hz
    calc
      _ = ((algebraMap k B (a r) - algebraMap k B (a s)) +
          ((x r - algebraMap k B (a r)) * e - (x s - algebraMap k B (a s)) * e)) * z * e := by
        linear_combination -(x r - algebraMap k B (a r) - (x s - algebraMap k B (a s))) * z * he'
      _ = e := by rw [hz, one_mul]
  exact ⟨↑(z * e), (z * e).property, congrArg B.val (show z * e * e = z * e by
    rw [mul_assoc, he.eq]), congrArg B.val hz'⟩

/-- BK09 (3.8). The inverse of the difference in the weight corner, extended by zero. -/
noncomputable def xDiffInv (h : i r ≠ i s) : A := (D.exists_xDiffInv r s i h).choose

variable (h : i r ≠ i s)

/-- BK09 (3.8). The corner inverse is polynomial in the Jucys–Murphy elements. -/
theorem xDiffInv_mem : D.xDiffInv r s i h ∈ Algebra.adjoin k (D.x '' Set.Iio d) :=
  (D.exists_xDiffInv r s i h).choose_spec.1

/-- Right support of the inverse in BK09 (3.8). -/
theorem xDiffInv_mul_weightIdem : D.xDiffInv r s i h * D.weightIdem i = D.xDiffInv r s i h :=
  (D.exists_xDiffInv r s i h).choose_spec.2.1

/-- Left support of the inverse in BK09 (3.8). -/
theorem weightIdem_mul_xDiffInv : D.weightIdem i * D.xDiffInv r s i h = D.xDiffInv r s i h := by
  rw [(D.polynomial_commute (D.weightIdem_mem i) (D.xDiffInv_mem r s i h)).eq,
    D.xDiffInv_mul_weightIdem]

/-- BK09 (3.8), cancelling the difference on the left. -/
theorem xDiff_mul_xDiffInv : (D.x r - D.x s) * D.xDiffInv r s i h = D.weightIdem i :=
  (D.exists_xDiffInv r s i h).choose_spec.2.2

/-- BK09 (3.8), cancelling the difference on the right. -/
theorem xDiffInv_mul_xDiff : D.xDiffInv r s i h * (D.x r - D.x s) = D.weightIdem i := by
  rw [(D.polynomial_commute (D.xDiffInv_mem r s i h)
    (sub_mem (D.x_mem r) (D.x_mem s))).eq, D.xDiff_mul_xDiffInv]

end Inverse

private noncomputable def correction (r s : Fin d) : A :=
  ∑ i : Fin d → Fin (m + 2), if h : i r = i s then D.weightIdem i else D.xDiffInv r s i h

private theorem correction_mem (r s : Fin d) :
    D.correction r s ∈ Algebra.adjoin k (D.x '' Set.Iio d) := by
  apply Subalgebra.sum_mem
  intro i _
  split
  · exact D.weightIdem_mem i
  · exact D.xDiffInv_mem _ _ _ _

private theorem correction_mul (r s : Fin d) (i : Fin d → Fin (m + 2)) :
    D.correction r s * D.weightIdem i =
      if h : i r = i s then D.weightIdem i else D.xDiffInv r s i h := by
  unfold correction
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · split
    · exact (D.completeOrthogonalIdempotents.idem i).eq
    · exact D.xDiffInv_mul_weightIdem _ _ _ _
  · intro j _ hji
    have hj := D.completeOrthogonalIdempotents.ortho hji
    split
    · exact hj
    · rename_i h
      rw [← D.xDiffInv_mul_weightIdem r s j h, mul_assoc, hj, mul_zero]
  · simp

variable (r : ℕ) (hr : r + 1 < d)

/-- BK09 (3.9). The modified intertwiner, summing over all weight blocks. -/
noncomputable def phi : A :=
  D.s r + D.correction ⟨r, by omega⟩ ⟨r + 1, hr⟩

/-- BK09 (3.9) on a weight with equal adjacent labels. -/
theorem phi_mul_weightIdem_of_eq (i : Fin d → Fin (m + 2))
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩) :
    D.phi r hr * D.weightIdem i = (D.s r + 1) * D.weightIdem i := by
  rw [phi, add_mul, D.correction_mul, dite_eq_left h, add_mul, one_mul]

/-- BK09 (3.9) on a weight with distinct adjacent labels, as in the proof of (3.14). -/
theorem phi_mul_weightIdem_of_ne (i : Fin d → Fin (m + 2))
    (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩) :
    D.phi r hr * D.weightIdem i =
      D.theta r * D.xDiffInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h := by
  rw [phi, add_mul, D.correction_mul, dite_eq_right h, theta, add_mul, one_mul, mul_assoc]
  rw [D.xDiff_mul_xDiffInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h]

/-- BK09 (3.15). -/
theorem phi_x_comm (t : ℕ) (ht : t < d) (h : t ≠ r) (h' : t ≠ r + 1) :
    D.phi r hr * D.x t = D.x t * D.phi r hr :=
  Commute.add_left (D.s_x_comm r t hr ht h h')
    (D.polynomial_commute (D.correction_mem _ _) (D.x_mem ⟨t, ht⟩))

variable (i : Fin d → Fin (m + 2))

/-- BK09 (3.17). -/
theorem phi_mul_x_succ_mul_weightIdem :
    D.phi r hr * D.x (r + 1) * D.weightIdem i =
      if i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩ then
        (D.x r * D.phi r hr + 1 - (D.x r - D.x (r + 1))) * D.weightIdem i
      else D.x r * D.phi r hr * D.weightIdem i := by
  let v : Fin d := ⟨r + 1, hr⟩
  have he : D.x (r + 1) * D.weightIdem i = D.weightIdem i * D.x (r + 1) :=
    D.commute_weightIdem i v
  rw [mul_assoc, he, ← mul_assoc]
  split
  · rename_i h
    rw [sub_mul, add_mul, mul_assoc (D.x r), D.phi_mul_weightIdem_of_eq r hr i h,
      mul_assoc, ← he, ← mul_assoc, add_mul, D.s_x_succ r hr]
    noncomm_ring
  · rename_i h
    have hc := D.polynomial_commute (D.xDiffInv_mem _ v i h) (D.x_mem v)
    rw [mul_assoc (D.x r), D.phi_mul_weightIdem_of_ne r hr i h, mul_assoc, hc.eq,
      ← mul_assoc, D.theta_mul_x_succ r hr, mul_assoc]

/-- BK09 (3.18). -/
theorem x_succ_mul_phi_mul_weightIdem :
    D.x (r + 1) * D.phi r hr * D.weightIdem i =
      if i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩ then
        (D.phi r hr * D.x r + 1 - (D.x r - D.x (r + 1))) * D.weightIdem i
      else D.phi r hr * D.x r * D.weightIdem i := by
  let u : Fin d := ⟨r, by omega⟩
  have he : D.x r * D.weightIdem i = D.weightIdem i * D.x r := D.commute_weightIdem i u
  rw [mul_assoc]
  split
  · rename_i h
    rw [sub_mul, add_mul, mul_assoc (D.phi r hr), he, ← mul_assoc (D.phi r hr),
      D.phi_mul_weightIdem_of_eq r hr i h, mul_assoc (D.s r + 1), ← he,
      ← mul_assoc (D.s r + 1), add_mul (D.s r) 1 (D.x r), D.s_x r hr]
    noncomm_ring
  · rename_i h
    have hc := D.polynomial_commute (D.xDiffInv_mem u _ i h) (D.x_mem u)
    rw [mul_assoc (D.phi r hr), he, ← mul_assoc (D.phi r hr),
      D.phi_mul_weightIdem_of_ne r hr i h, mul_assoc (D.theta r), hc.eq,
      ← mul_assoc (D.theta r), D.theta_mul_x r hr, mul_assoc]

open Polynomial in
/- On distinct labels (3.12) forces the diagonal component to vanish.
The two powers annihilating it are coprime. -/
private theorem theta_diagonal_zero (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩) :
    D.weightIdem i * D.theta r * D.weightIdem i = 0 := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  let a : k := (i u).val
  let b : k := (i v).val
  have hab : a ≠ b := fun H => h (D.weightData.inj H)
  obtain ⟨p, hp⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero i u
  obtain ⟨q, hq⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero i v
  have hx : SemiconjBy (D.weightIdem i * D.theta r) (D.x v) (D.x u) :=
    SemiconjBy.mul_left (D.commute_weightIdem i u).symm (D.theta_mul_x_succ r hr)
  have hy := (hx.sub_right (Algebra.commute_algebraMap_right b _)).pow_right q
  obtain ⟨f, g, hfg⟩ := (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.mpr hab).isUnit).pow (m := p) (n := q)
  have hz := congrArg (aeval (D.x u)) hfg
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one] at hz
  rw [← one_mul (D.weightIdem i * D.theta r * D.weightIdem i), ← hz, add_mul,
    mul_assoc, ← mul_assoc _ (D.weightIdem i * D.theta r), ← mul_assoc _ (D.weightIdem i),
    hp, zero_mul, zero_mul, mul_zero, zero_add, mul_assoc,
    ← mul_assoc _ (D.weightIdem i * D.theta r), ← hy.eq, mul_assoc _ _ (D.weightIdem i),
    hq, mul_zero, mul_zero]

private theorem phi_off_weight (j : Fin d → Fin (m + 2))
    (hj : j ≠ i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) :
    D.weightIdem j * D.phi r hr * D.weightIdem i = 0 := by
  by_cases hji : j = i
  · subst j
    have h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩ := by
      intro H
      apply hj
      funext t
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h₁ h₂
      · exact h₁.symm ▸ H
      · exact h₂.symm ▸ H.symm
      · rfl
    rw [mul_assoc, D.phi_mul_weightIdem_of_ne r hr i h, ← mul_assoc,
      ← D.weightIdem_mul_xDiffInv _ _ i h, ← mul_assoc,
      D.theta_diagonal_zero r hr i h, zero_mul]
  · rw [phi, mul_add, add_mul, D.weightIdem_mul_s_mul_weightIdem_eq_zero r hr i j hji hj,
      (D.polynomial_commute (D.weightIdem_mem j) (D.correction_mem _ _)).eq, mul_assoc,
      D.completeOrthogonalIdempotents.ortho hji, mul_zero, zero_add]

/-- BK09 (3.14). The modified intertwiner exchanges the two adjacent labels. -/
theorem phi_mul_weightIdem :
    D.phi r hr * D.weightIdem i =
      D.weightIdem (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) * D.phi r hr := by
  let σ := Equiv.swap (⟨r, by omega⟩ : Fin d) ⟨r + 1, hr⟩
  have he := D.completeOrthogonalIdempotents.complete
  trans D.weightIdem (i ∘ σ) * D.phi r hr * D.weightIdem i
  · conv_lhs => rw [← one_mul (D.phi r hr * D.weightIdem i)]
    rw [← he, Finset.sum_mul, Finset.sum_eq_single (i ∘ σ), mul_assoc]
    · intro j _ hj
      rw [← mul_assoc]
      exact D.phi_off_weight r hr i j hj
    · simp
  · symm
    conv_lhs => rw [← mul_one (D.weightIdem (i ∘ σ) * D.phi r hr)]
    rw [← he, Finset.mul_sum, Finset.sum_eq_single i]
    · intro j _ hj
      apply D.phi_off_weight
      intro H
      apply hj
      funext t
      simpa [σ, Equiv.swap_apply_self] using (congrFun H (σ t)).symm
    · simp

/- Transport the inverse across a map between weight spaces. The difference
intertwines a with b, where b = a for distant crossings and b = -a for (3.19). -/
private theorem correction_transport (u v : Fin d) (j : Fin d → Fin (m + 2)) (a b : A)
    (hi : i u ≠ i v) (hj : j u ≠ j v) (hb : b * D.weightIdem i = D.weightIdem j * b)
    (hab : a * (D.x u - D.x v) * D.weightIdem i =
      (D.x u - D.x v) * b * D.weightIdem i) :
    D.correction u v * a * D.weightIdem i = b * (D.correction u v * D.weightIdem i) := by
  let y := D.xDiffInv u v i hi
  have hy : D.weightIdem i * y = y := D.weightIdem_mul_xDiffInv _ _ _ _
  have hz : D.correction u v * (D.x u - D.x v) * D.weightIdem j = D.weightIdem j := by
    rw [mul_assoc, (Commute.sub_left (D.commute_weightIdem j u)
      (D.commute_weightIdem j v)).eq, ← mul_assoc, D.correction_mul, dite_eq_right hj,
      D.xDiffInv_mul_xDiff]
  calc
    _ = D.correction u v * (a * (D.x u - D.x v) * D.weightIdem i) * y := by
      rw [mul_assoc _ _ y, mul_assoc _ (D.weightIdem i), hy, mul_assoc a,
        show (D.x u - D.x v) * y = D.weightIdem i from D.xDiff_mul_xDiffInv _ _ _ _, mul_assoc]
    _ = D.correction u v * (D.x u - D.x v) * D.weightIdem j * b * y := by
      rw [hab, mul_assoc _ b, hb]
      simp only [mul_assoc]
    _ = _ := by rw [hz, ← hb, mul_assoc, hy, D.correction_mul, dite_eq_right hi]

private theorem phi_correction_comm (u v : Fin d)
    (hu : u.val ≠ r) (hu' : u.val ≠ r + 1) (hv : v.val ≠ r) (hv' : v.val ≠ r + 1) :
    Commute (D.phi r hr) (D.correction u v) := by
  let σ := Equiv.swap (⟨r, by omega⟩ : Fin d) ⟨r + 1, hr⟩
  have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne
    (fun h => hu (congrArg Fin.val h)) (fun h => hu' (congrArg Fin.val h))
  have hσv : σ v = v := Equiv.swap_apply_of_ne_of_ne
    (fun h => hv (congrArg Fin.val h)) (fun h => hv' (congrArg Fin.val h))
  show D.phi r hr * D.correction u v = D.correction u v * D.phi r hr
  rw [← mul_one (D.phi r hr * D.correction u v), ← mul_one (D.correction u v * D.phi r hr),
    ← D.completeOrthogonalIdempotents.complete, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ht : D.phi r hr * D.weightIdem j = D.weightIdem (j ∘ σ) * D.phi r hr :=
    D.phi_mul_weightIdem r hr j
  rw [mul_assoc (D.phi r hr)]
  by_cases h : j u = j v
  · have hj : (j ∘ σ) u = (j ∘ σ) v := by simp [hσu, hσv, h]
    rw [D.correction_mul, dite_eq_left h, ht, mul_assoc, ht, ← mul_assoc,
      D.correction_mul, dite_eq_left hj]
  · symm
    apply D.correction_transport j u v (j ∘ σ) _ _ h _ ht
    · rw [(Commute.sub_right (D.phi_x_comm r hr u u.isLt hu hu')
        (D.phi_x_comm r hr v v.isLt hv hv')).eq]
    · simpa [hσu, hσv] using h

/-- BK09 (3.16). -/
theorem phi_comm (t : ℕ) (ht : t + 1 < d) (h : r + 1 < t ∨ t + 1 < r) :
    D.phi r hr * D.phi t ht = D.phi t ht * D.phi r hr := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  let w : Fin d := ⟨t, by omega⟩
  let z : Fin d := ⟨t + 1, ht⟩
  have hs : D.s r * D.s t = D.s t * D.s r := h.elim (fun a => D.s_comm r t a ht)
    (fun a => (D.s_comm t r a hr).symm)
  have h₁ := (D.phi_correction_comm r hr w z (by simp [w]; omega) (by simp [w]; omega)
    (by simp [z]; omega) (by simp [z]; omega)).eq
  have h₂ := (D.phi_correction_comm t ht u v (by simp [u]; omega) (by simp [u]; omega)
    (by simp [v]; omega) (by simp [v]; omega)).eq
  have h₃ := (D.polynomial_commute (D.correction_mem u v) (D.correction_mem w z)).eq
  unfold phi at h₁ h₂ ⊢
  linear_combination (norm := noncomm_ring) hs + h₁ - h₂ - h₃

/-- BK09 (3.19). For distinct labels the inverse already includes the weight projector. -/
theorem phi_sq_mul_weightIdem :
    D.phi r hr ^ 2 * D.weightIdem i =
      if h : i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩ then 2 * D.phi r hr * D.weightIdem i
      else D.weightIdem i - D.xDiffInv ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h ^ 2 := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  let j := i ∘ Equiv.swap u v
  have ht : D.phi r hr * D.weightIdem i = D.weightIdem j * D.phi r hr :=
    D.phi_mul_weightIdem r hr i
  split
  · rename_i h
    have hj : j u = j v := by simpa [j] using h.symm
    have ha : D.phi r hr ^ 2 * D.weightIdem i = (D.s r + 1) ^ 2 * D.weightIdem i := by
      rw [sq, mul_assoc, ht, ← mul_assoc, D.phi_mul_weightIdem_of_eq r hr j hj, mul_assoc,
        ← ht, D.phi_mul_weightIdem_of_eq r hr i h, ← mul_assoc, sq]
    rw [ha, mul_assoc 2, D.phi_mul_weightIdem_of_eq r hr i h]
    linear_combination (norm := noncomm_ring) D.s_mul_self r hr * D.weightIdem i
  · rename_i h
    have hj : j u ≠ j v := by simpa [j] using Ne.symm h
    have hn : -D.phi r hr * D.weightIdem i = D.weightIdem j * -D.phi r hr := by
      rw [neg_mul, ht, mul_neg]
    have hd : D.phi r hr * (D.x u - D.x v) * D.weightIdem i =
        (D.x u - D.x v) * -D.phi r hr * D.weightIdem i := by
      have h₁ := D.phi_mul_x_succ_mul_weightIdem r hr i
      have h₂ := D.x_succ_mul_phi_mul_weightIdem r hr i
      rw [ite_eq_right h] at h₁ h₂
      change D.phi r hr * (D.x r - D.x (r + 1)) * D.weightIdem i =
        (D.x r - D.x (r + 1)) * -D.phi r hr * D.weightIdem i
      linear_combination (norm := noncomm_ring) -h₁ - h₂
    have hp := D.correction_transport i u v j _ _ h hj hn hd
    calc
      _ = D.weightIdem i - D.correction u v * (D.correction u v * D.weightIdem i) := by
        unfold phi at hp ⊢
        unfold u v at hp ⊢
        linear_combination (norm := noncomm_ring) D.s_mul_self r hr * D.weightIdem i + hp
      _ = _ := by
        rw [D.correction_mul, dite_eq_right h, sq]
        conv_lhs => rhs; rhs; rw [← D.weightIdem_mul_xDiffInv u v i h]
        rw [← mul_assoc, D.correction_mul, dite_eq_right h]

end BrundanKleshchev.DegenerateData
