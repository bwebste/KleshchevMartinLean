/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.BraidB
import BrundanKleshchev.Hecke.Quadratic

/-!
# BK09 Theorem 4.2, relation (1.15), cases 1–3 and 5

Expand Φ as ψ times Q. In either braid word the two factors reaching the
rightmost crossing together are symmetric when its labels agree. In case 5
the middle crossing contributes a constant divided difference. Applying
(1.14) leaves exactly the linear correction in (4.20).
-/

noncomputable section

namespace BrundanKleshchev.HeckeData

open Categorification KLR TypeA IsIdempotentElem.Corner Hecke
open MvPowerSeries (C rename)
open MvPowerSeries renaming X → Xs

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}

-- E, F, G are successive weight projectors, reading the word from the right.
private theorem expand_phi_word {P H ψ χ E F G u v f w z : A} {t p : k}
    (he : F * (ψ * E) = ψ * E) (hj : G * (χ * F) = χ * F)
    (hu : ψ * E * u = P * E) (hv : χ * F * v = H * F) (hf : ψ * G * f = P * G)
    (hg : Commute G f) (hF : Commute F v)
    (hm : f * (χ * F) = χ * F * w + t • F)
    (hs : w * v * (ψ * E) = ψ * E * z)
    (hc : t • (ψ * (v * (ψ * E))) = p • (ψ * E)) :
    P * H * P * E = ψ * χ * ψ * E * (z * u) + p • (P * E) := by
  have h₁ : P * H * P * E = P * G * (χ * F) * v * (ψ * E) * u := by
    rw [mul_assoc P G, hj, mul_assoc P (χ * F), hv, mul_assoc P (H * F),
      mul_assoc H F, he, mul_assoc P (H * _), mul_assoc H (ψ * E), hu]
    simp only [mul_assoc]
  rw [h₁, ← hf, mul_assoc ψ G f, hg.eq, mul_assoc ψ, mul_assoc f G, hj, hm,
    mul_add, add_mul, add_mul, add_mul]
  congr 1
  · rw [mul_assoc ψ _ v, mul_assoc (χ * F), mul_assoc ψ, mul_assoc (χ * F), hs,
      mul_assoc χ F, ← mul_assoc F, he]
    simp only [mul_assoc]
  · rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc ψ F, hF.eq,
      mul_assoc ψ, mul_assoc v, he, hc, smul_mul_assoc, hu]

variable (ν : Multiset (Fin (m + 2))) (D : HeckeData m k q A ν.card)
  (hq : IsPrimitiveRoot q (m + 2))

local notation "n" => Multiset.card ν
local notation "S" => MvPowerSeries (Fin n) k

-- Specify a constant correction in (2.6) by checking its numerator in the series ring.
private theorem slide_const (r : ℕ) (hr : r + 1 < n) (i : Seq ν) (f : S) (t : k)
    (ht : if i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩ then
      rename (sadj n r) f - f = (Xs ⟨r, by omega⟩ - Xs ⟨r + 1, hr⟩) * C t
      else t = 0) :
    D.ev ν hq f * (D.ψ ν hq r * D.e ν hq i) =
      D.ψ ν hq r * D.e ν hq i * D.ev ν hq (rename (sadj n r) f) + t • D.e ν hq i := by
  obtain ⟨g, hg, hw⟩ := D.slide_ψ ν hq r hr i f
  rw [hw]
  congr 1
  split
  · next h =>
    rw [ite_eq_left h] at ht
    have hne := sub_X_ne_zero_of_ne (k := k) (⟨r, by omega⟩ : Fin n) ⟨r + 1, hr⟩
      (by simp [Fin.ext_iff])
    rw [mul_left_cancel₀ hne (hg.trans ht), ev_C, mul_smul_comm, mul_one]
  · next h =>
    rw [ite_eq_right h] at ht
    rw [ht, Algebra.smul_def, map_zero, zero_mul]

private theorem phi_word (r s : ℕ) (hr : r + 1 < n) (hs : s + 1 < n)
    (i : Seq ν) (t l : k) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    let c : Fin n := ⟨s, by omega⟩
    let d : Fin n := ⟨s + 1, hs⟩
    let j := sadj n r • i
    let o := sadj n s • j
    let u := Q q (i.lbl a) (i.lbl b) a b
    let v := Q q (j.lbl c) (j.lbl d) c d
    let f := Q q (o.lbl a) (o.lbl b) a b
    let R := rename (R := k) (sadj n r)
    let w := rename (sadj n s) f
    let P := D.blockPhi ν hq r hr
    let H := D.blockPhi ν hq s hs
    (if j.lbl c = j.lbl d then w - f = (Xs c - Xs d) * C t else t = 0) →
    (i.lbl a = i.lbl b → R (w * v) = w * v) →
    (t ≠ 0 → i.lbl a = i.lbl b ∧ R v - v = (Xs a - Xs b) * C l) →
    P * H * P * D.e ν hq i =
      D.ψ ν hq r * D.ψ ν hq s * D.ψ ν hq r * D.e ν hq i * D.ev ν hq (R (w * v) * u) +
      (t * l) • (P * D.e ν hq i) := by
  intro a b c d j o u v f R w P H ht hz hl
  have support (r : ℕ) (i : Seq ν) :
      D.e ν hq (sadj n r • i) * (D.ψ ν hq r * D.e ν hq i) = D.ψ ν hq r * D.e ν hq i := by
    rw [D.ψ_mul_e, ← mul_assoc, D.e_mul_e, ite_eq_left rfl]
  rw [map_mul (D.ev ν hq)]
  refine expand_phi_word (support r i) (support s j) (D.ψ_e_mul_ev_Q ν hq r hr i)
    (D.ψ_e_mul_ev_Q ν hq s hs j) (D.ψ_e_mul_ev_Q ν hq r hr o) (D.e_ev ν hq o f)
    (D.e_ev ν hq j v) (D.slide_const ν hq s hs j f t ht) ?_ ?_
  · have h := D.slide_const ν hq r hr i (w * v) 0 (by
      split
      · next he => rw [hz he, sub_self, map_zero, mul_zero]
      · rfl)
    rw [Algebra.smul_def, map_zero, zero_mul, add_zero] at h
    rw [← map_mul]
    exact h
  · by_cases h : t = 0
    · simp only [h, zero_mul, Algebra.smul_def, map_zero]
    obtain ⟨he, hv⟩ := hl h
    have hsq := D.ψ_sq ν hq r hr i
    dsimp only at hsq
    rw [ite_eq_left he, sq] at hsq
    rw [D.slide_const ν hq r hr i v l (by rw [ite_eq_left he]; exact hv), mul_add,
      ← mul_assoc, ← mul_assoc, hsq, zero_mul, zero_add, mul_smul_comm, mul_smul]

variable (r : ℕ) (hr : r + 2 < ν.card) (i : Seq ν)

include hr

local notation "a" => (Fin.mk r (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)) : Fin n)
local notation "b" => (Fin.mk (r + 1) (Nat.lt_of_succ_lt hr) : Fin n)
local notation "c" => (Fin.mk (r + 1 + 1) hr : Fin n)
local notation "P₁" => D.blockPhi ν hq r (Nat.lt_of_succ_lt hr)
local notation "P₂" => D.blockPhi ν hq (r + 1) hr
local notation "ψ₁" => D.ψ ν hq r
local notation "ψ₂" => D.ψ ν hq (r + 1)
local notation "E" => D.e ν hq i
local notation "U" => Q q (i.lbl a) (i.lbl b) a b
local notation "V" => Q q (i.lbl a) (i.lbl c) a c
local notation "W" => Q q (i.lbl b) (i.lbl c) b c

private theorem phi_left (h : ¬ (i.lbl a = i.lbl c ∧ i.lbl a ≠ i.lbl b)) :
    P₁ * P₂ * P₁ * E = ψ₁ * ψ₂ * ψ₁ * E * D.ev ν hq (W * V * U) +
      (if i.lbl a = i.lbl c then q else 0) • (P₁ * E) := by
  have hr' : r + 1 < n := by omega
  have ha : sadj n (r + 1) a = a := sadj_apply_of_ne _ (by dsimp; omega) (by dsimp; omega)
  have hc : sadj n r ⟨r + 1 + 1, hr⟩ = ⟨r + 1 + 1, hr⟩ :=
    sadj_apply_of_ne _ (by dsimp; omega) (by dsimp; omega)
  have hx := D.phi_word ν hq r (r + 1) hr' hr i (if i.lbl a = i.lbl c then -q else 0) (-1)
  simp only [Seq.lbl, KLRAlgebra.sadj_smul_apply, map_mul (rename _), rename_Q,
    sadj_apply_left hr', sadj_apply_right hr', sadj_apply_left hr,
    ha, hc] at hx
  have he (e : i.lbl a = i.lbl c) : i.lbl a = i.lbl b := by
    by_contra hn
    exact h ⟨e, hn⟩
  rw [show (if i.lbl a = i.lbl c then q else 0) =
      (if i.lbl a = i.lbl c then -q else 0) * -1 by split <;> simp]
  apply hx
  · split
    · next e =>
      have hb := (he e).symm.trans e
      simp only [Q, ite_eq_left hb, map_neg]
      ring
    · rfl
  · intro e
    rw [e, mul_comm]
  · intro ht
    have e : i.val a = i.val c := by
      by_contra hn
      exact ht (ite_eq_right hn)
    refine ⟨he e, ?_⟩
    simp only [Q, ite_eq_left e, map_neg, map_one]
    ring

private theorem phi_right (h : ¬ (i.lbl a = i.lbl c ∧ i.lbl a ≠ i.lbl b)) :
    P₂ * P₁ * P₂ * E = ψ₂ * ψ₁ * ψ₂ * E * D.ev ν hq (W * V * U) +
      (if i.lbl a = i.lbl c then q else 0) • (P₂ * E) := by
  have hr' : r + 1 < n := by omega
  have ha : sadj n (r + 1) a = a := sadj_apply_of_ne _ (by dsimp; omega) (by dsimp; omega)
  have hc : sadj n r ⟨r + 1 + 1, hr⟩ = ⟨r + 1 + 1, hr⟩ :=
    sadj_apply_of_ne _ (by dsimp; omega) (by dsimp; omega)
  have hx := D.phi_word ν hq (r + 1) r hr hr' i (if i.lbl a = i.lbl c then -1 else 0) (-q)
  simp only [Seq.lbl, KLRAlgebra.sadj_smul_apply, map_mul (rename _), rename_Q,
    sadj_apply_right hr', sadj_apply_left hr, sadj_apply_right hr,
    ha, hc] at hx
  have he (e : i.lbl a = i.lbl c) : i.lbl a = i.lbl b := by
    by_contra hn
    exact h ⟨e, hn⟩
  rw [show (if i.lbl a = i.lbl c then q else 0) =
      (if i.lbl a = i.lbl c then -1 else 0) * -q by split <;> simp,
    show W * V * U = U * V * W by ac_rfl]
  apply hx
  · split
    · next e =>
      have hb := he e
      simp only [Q, ite_eq_left hb, map_neg, map_one]
      ring
    · rfl
  · intro e
    rw [e, mul_comm]
  · intro ht
    have e : i.val a = i.val c := by
      by_contra hn
      exact ht (ite_eq_right hn)
    refine ⟨(he e).symm.trans e, ?_⟩
    simp only [Q, ite_eq_left e, map_neg]
    ring

-- BK09 (4.20), with the linear terms moved to the same side as their words.
private theorem phi_sub_braid (h : ¬ (i.lbl a = i.lbl c ∧ i.lbl a ≠ i.lbl b)) :
    P₁ * P₂ * P₁ * E - (if i.lbl a = i.lbl c then q else 0) • (P₁ * E) =
      P₂ * P₁ * P₂ * E - (if i.lbl a = i.lbl c then q else 0) • (P₂ * E) := by
  have hb := D.phi_braid_mul_weightIdem hq r hr i.val
  dsimp only at hb
  apply incl_injective
  simp only [map_sub, incl_smul, mul_assoc, incl_blockPhi_mul, incl_e]
  by_cases he : i.lbl a = i.lbl c
  · have he' : i.lbl a = i.lbl b := by
      by_contra hn
      exact h ⟨he, hn⟩
    rw [dite_eq_left he, dite_eq_left he', sub_mul, add_mul, smul_mul_assoc,
      smul_mul_assoc] at hb
    simp only [mul_assoc] at hb
    rw [ite_eq_left he, hb]
    abel
  · rw [dite_eq_right he] at hb
    simp only [mul_assoc] at hb
    simp only [hb, ite_eq_right he, zero_smul]

/-- BK09 Theorem 4.2, relation (1.15), cases 1–3 and 5. -/
theorem braid_zero (h : ¬ (i.lbl a = i.lbl c ∧ i.lbl a ≠ i.lbl b)) :
    (ψ₁ * ψ₂ * ψ₁ - ψ₂ * ψ₁ * ψ₂) * E = 0 := by
  have hu (x y : Fin n) : IsUnit (Q q (i.lbl x) (i.lbl y) x y) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (constantCoeff_Q _ _ x y hq))
  have hw := ((hu b c).mul (hu a c) |>.mul (hu a b)).map (D.ev ν hq)
  have hb := D.phi_sub_braid ν hq r hr i h
  rw [D.phi_left ν hq r hr i h, D.phi_right ν hq r hr i h,
    add_sub_cancel_right, add_sub_cancel_right] at hb
  rw [sub_mul, sub_eq_zero]
  exact hw.mul_right_cancel hb

/-- BK09 Theorem 4.2, relation (1.15), in the conventions of `BKFamily.braid`. -/
theorem ψ_braid :
    (ψ₁ * ψ₂ * ψ₁ - ψ₂ * ψ₁ * ψ₂) * E =
      (if i.lbl a = i.lbl c ∧ i.lbl a ≠ i.lbl b then
        BKFamily.braidCoeff (i.lbl a) (i.lbl b) (D.y ν hq a) (D.y ν hq b) (D.y ν hq c)
       else 0) * E := by
  split
  · next h => exact D.braid_case4 ν hq r hr i h.1 h.2
  · next h => rw [zero_mul, D.braid_zero ν hq r hr i h]

end BrundanKleshchev.HeckeData
