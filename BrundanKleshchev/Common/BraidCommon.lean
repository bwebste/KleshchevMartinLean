/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.KLR.LiftBK
import BrundanKleshchev.Common.PowerSeries

/-! # Common calculations for BK09 Theorems 3.2 and 4.2, (1.15) -/

noncomputable section

open Categorification.TypeA MvPowerSeries

namespace BrundanKleshchev.Braid

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The difference of the two factors in BK09 (1.14) gives the four cases of (1.15). -/
theorem arrow_difference {m d : ℕ} (k : Type*) [Field k] (a b c : Fin d) (i j : Fin (m + 2)) :
    ((X c - X b) ^ Quiver.arrows j i * (X b - X c) ^ Quiver.arrows i j -
      (X b - X a) ^ Quiver.arrows i j * (X a - X b) ^ Quiver.arrows j i : MvPowerSeries (Fin d) k) =
      (X a - X c) * BKFamily.braidCoeff i j (X a) (X b) (X c) := by
  have cases (u v : Fin (m + 2)) : Quiver.arrows u v = 0 ∨ Quiver.arrows u v = 1 := by
    unfold Quiver.arrows
    split <;> simp
  rcases cases i j with h | h <;> rcases cases j i with h' | h' <;>
    simp [BKFamily.braidCoeff, h, h']
  all_goals ring

/-- BK09 (2.6) from (1.12)–(1.13), with `p` the equality of the two labels. -/
theorem slide_series {n : ℕ} (r : ℕ) (hr : r + 1 < n) (p : Prop) [Decidable p]
    {y : Fin n → A} (hc : Pairwise fun i j => Commute (y i) (y j))
    (hn : ∀ t, IsNilpotent (y t)) {ψ e : A} (he : ∀ t, Commute e (y t))
    (hfar : ∀ t : Fin n, t.val ≠ r → t.val ≠ r + 1 → Commute ψ (y t))
    (hl : ψ * y ⟨r + 1, hr⟩ * e = (y ⟨r, by omega⟩ * ψ + if p then 1 else 0) * e)
    (hr' : y ⟨r + 1, hr⟩ * ψ * e = (ψ * y ⟨r, by omega⟩ + if p then 1 else 0) * e)
    (f : MvPowerSeries (Fin n) k) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    evalNil k y hc hn f * ψ * e = ψ * evalNil k y hc hn (swapSeriesAt a b f) * e +
      (if p then (1 : k) else 0) •
        evalNil k y hc hn (dividedDifferenceAt a b (by simp [a, b, Fin.ext_iff]) f) * e := by
  have hd : (if p then (1 : A) else 0) * e = (if p then (1 : k) else 0) • e := by
    split <;> simp
  exact evalNil_mul_psi_mul_nat r hr hc hn he hfar
    (by rw [sub_mul, hl, add_mul, add_sub_cancel_left, hd])
    (by rw [sub_mul, hr', add_mul, add_sub_cancel_left, hd]) f

/-- BK09 (2.6) on a weight, with the projector on the left of each evaluated series.
The numerator identifies the correction in the series ring by BK09 (2.1). -/
theorem slide_weight {n : ℕ} (r : ℕ) (hr : r + 1 < n) (p : Prop) [Decidable p]
    {E : MvPowerSeries (Fin n) k →ₐ[k] A} {ψ e : A} (he : ∀ z, Commute e (E z))
    (f : MvPowerSeries (Fin n) k)
    (h : E f * ψ * e =
      ψ * E (swapSeriesAt ⟨r, by omega⟩ ⟨r + 1, hr⟩ f) * e +
      (if p then (1 : k) else 0) • E (dividedDifferenceAt ⟨r, by omega⟩ ⟨r + 1, hr⟩
        (by simp [Fin.ext_iff]) f) * e) :
    ∃ g, (X ⟨r, by omega⟩ - X ⟨r + 1, hr⟩) * g = rename (sadj n r) f - f ∧
      E f * (ψ * e) = ψ * e * E (rename (sadj n r) f) + if p then e * E g else 0 := by
  rw [sadj, dite_eq_left hr]
  refine ⟨_, sub_mul_dividedDifferenceAt _ _ (by simp [Fin.ext_iff]) f, ?_⟩
  rw [← mul_assoc, h, mul_assoc ψ e, (he _).eq, ← mul_assoc ψ]
  split <;> simp only [one_smul, zero_smul, zero_mul, (he _).eq]

/-- BK09 Theorems 3.2 and 4.2, case 4. Move the three normalizers to the right,
retaining the correction from the middle crossing. `E` is the starting projector
and `F` is the projector after the first swap. -/
theorem expand_word {ψ χ P Q E F u v f w g t l : A}
    (hs : F * (ψ * E) = ψ * E) (hm : F * (χ * F) = χ * F)
    (hψ : ψ * E = P * E * u) (hχ : χ * F = Q * F * v) (hf : ψ * F = P * f * F)
    (hw : f * (χ * F) = χ * F * w + F * g)
    (ht : v * w * (ψ * E) = ψ * E * t) (hl : g * (ψ * E) = ψ * E * l) :
    ψ * χ * ψ * E = P * Q * P * E * (u * t) + P * P * E * (u * l) := by
  have he : ψ * χ * ψ * E = ψ * F * (χ * F) * (ψ * E) := by
    rw [mul_assoc ψ F, hm, mul_assoc ψ (χ * F), mul_assoc χ F, hs]
    simp only [mul_assoc]
  rw [he, hf, mul_assoc (P * f) F, hm, mul_assoc P f, hw, mul_add, add_mul,
    hχ, mul_assoc (Q * F) v, mul_assoc P (Q * F * _), mul_assoc (Q * F), ht,
    mul_assoc Q F, ← mul_assoc F, hs, mul_assoc P (F * g), mul_assoc F g, hl,
    ← mul_assoc F, hs, hψ]
  simp only [mul_assoc]

/-- BK09 Theorems 3.2 and 4.2, (1.15), case 4. Substitute the intertwiner braid
and squares into the two words. The leading terms have the same normalizer. -/
theorem subtract_words {S : Type*} [CommRing S] [Algebra k S]
    (E : S →ₐ[k] A) {e P Q : A} (he : ∀ f, Commute e (E f)) (u v t : S) {z x y : S} (g l : S)
    (hb : P * Q * P * e = Q * P * Q * e + e * E z)
    (hp : P * P * e = e * E x) (hq : Q * Q * e = e * E y) :
    (P * Q * P * e * E (u * (t * v)) + P * P * e * E (u * g)) -
      (Q * P * Q * e * E (v * (t * u)) + Q * Q * e * E (v * l)) =
      E (z * (u * (t * v)) + x * (u * g) - y * (v * l)) * e := by
  have ht : v * (t * u) = u * (t * v) := by ac_rfl
  rw [hb, hp, hq, ht, add_mul, ← (he _).eq, map_sub, map_add, mul_sub, mul_add]
  simp only [map_mul, mul_assoc]
  abel

/-- BK09 Theorems 3.2 and 4.2, (1.15), case 4. Combine the braid correction
with the two divided differences after multiplying by the outside difference `δ`. -/
theorem combine_terms {R : Type*} [CommRing R] {δ Z F G u v t u' v' g l : R}
    (ha : δ * Z * t = G - F) (hg : δ * g = v - u') (hl : δ * l = u - v') :
    δ * (Z * (u * (t * v)) + F * (u * g) - G * (v * l)) =
      G * v * v' - F * u * u' := by
  linear_combination u * v * ha + F * u * hg - G * v * hl

/-- Evaluation preserves the coefficient of BK09 (1.15), including the double edge. -/
theorem map_braidCoeff {m n : ℕ} (E : MvPowerSeries (Fin n) k →ₐ[k] A)
    (a b c : Fin n) (i j : Fin (m + 2)) :
    E (BKFamily.braidCoeff i j (X a) (X b) (X c)) =
      BKFamily.braidCoeff i j (E (X a)) (E (X b)) (E (X c)) := by
  unfold BKFamily.braidCoeff
  split_ifs <;> simp [map_ofNat]

end BrundanKleshchev.Braid
