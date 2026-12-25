/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.IntertwinerBraid
import BrundanKleshchev.Degenerate.Mixed
import BrundanKleshchev.Common.BraidCommon

/-!
# BK09 Theorem 3.2, relation (1.15), case 4

On the weight `iji` the middle crossing of each word sees equal labels. We keep
the two divided differences from (2.6) as series, characterized by (2.1), so that
the cancellation of the outside difference in (3.37)–(3.39) precedes evaluation.
-/

noncomputable section

open Categorification Categorification.KLR Categorification.TypeA MvPowerSeries

namespace BrundanKleshchev.DegenerateData

open BrundanKleshchev.Braid

variable {m : ℕ} {k : Type*} [Field k]

section Series

variable {d : ℕ} (k) [CharP k (m + 2)] (a b c : Fin d) (i j : Fin (m + 2))

local notation "S" => MvPowerSeries (Fin d) k

/-- BK09 (3.29) for inverse normalizers at arbitrary positions. -/
theorem rename_qSeries_inv (w : Equiv.Perm (Fin d)) :
    rename w (qSeries k a b i j)⁻¹ = (qSeries k (w a) (w b) i j)⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (qSeries_ne k _ _ i j),
    ← rename_qSeries, ← map_mul, MvPowerSeries.inv_mul_cancel _ (qSeries_ne k a b i j), map_one]

-- BK09 (3.36).
private theorem pSeries_add (h : i ≠ j) :
    pSeries k a b i j + pSeries k b c j i =
      (X a - X c) * pSeries k a b i j * pSeries k b c j i := by
  have hd : (X a - X c : S) = denominator k a b i j + denominator k b c j i := by
    simp only [denominator, map_sub]
    ring
  rw [hd]
  linear_combination
    -pSeries k b c j i * denominator_mul_p k a b i j h -
      pSeries k a b i j * denominator_mul_p k b c j i h.symm

-- BK09 (3.28) in the form used after (3.39).
private theorem square_div_q (h : i ≠ j) :
    (1 - pSeries k a b i j ^ 2) * (qSeries k a b i j)⁻¹ * (qSeries k b a j i)⁻¹ =
      (X b - X a) ^ Quiver.arrows i j * (X a - X b) ^ Quiver.arrows j i := by
  rw [← qSeries_product k a b i j h, mul_right_comm _ _ (qSeries k a b i j)⁻¹,
    mul_right_comm _ (qSeries k b a j i), MvPowerSeries.mul_inv_cancel _ (qSeries_ne k a b i j),
    one_mul, mul_right_comm, MvPowerSeries.mul_inv_cancel _ (qSeries_ne k b a j i), one_mul]

-- BK09 (3.36)–(3.39). The braid correction gives the difference of the square factors.
private theorem braidFactor_mul {R : Type*} [CommRing R] {x p q t : R}
    (hp : p + q = x * p * q) (ht : (1 - x) * t = 1) :
    x * ((p - q) * (p * q - p - q)) * t = (1 - q ^ 2) - (1 - p ^ 2) := by
  have he : p * q - p - q = p * q * (1 - x) := by linear_combination -hp
  rw [he]
  linear_combination (p - q) * (x * p * q * ht - hp)

private theorem braid_series (hac : a ≠ c) (h : i ≠ j) (g l : S)
    (hg : (X a - X c) * g = (qSeries k b c j i)⁻¹ - (qSeries k b a j i)⁻¹)
    (hl : (X a - X c) * l = (qSeries k a b i j)⁻¹ - (qSeries k c b i j)⁻¹) :
    let p := pSeries k a b i j
    let q := pSeries k b c j i
    let u := (qSeries k a b i j)⁻¹
    let v := (qSeries k b c j i)⁻¹
    (p - q) * (p * q - p - q) * (u * ((qSeries k a c i i)⁻¹ * v)) +
      (1 - p ^ 2) * (u * g) - (1 - q ^ 2) * (v * l) =
      BKFamily.braidCoeff i j (X a) (X b) (X c) := by
  have ht : (1 - (X a - X c)) * (qSeries k a c i i)⁻¹ = 1 := by
    have he : (1 - (X a - X c) : S) = qSeries k a c i i := by
      rw [qSeries_of_eq k a c i i rfl]
      ring
    rw [he, MvPowerSeries.mul_inv_cancel _ (qSeries_ne k a c i i)]
  apply mul_left_cancel₀ (sub_X_ne_zero_of_ne a c hac)
  rw [combine_terms (braidFactor_mul (pSeries_add k a b c i j h) ht) hg hl,
    square_div_q k b c j i h.symm, square_div_q k a b i j h, arrow_difference]

end Series

variable {A : Type*} [Ring A] [Algebra k A]

variable [CharP k (m + 2)] {ν : Multiset (Fin (m + 2))} (D : DegenerateData m k A ν.card)

local notation "n" => Multiset.card ν
local notation "S" => MvPowerSeries (Fin n) k

/-- BK09 (2.6) for the crossing `ψ_s` on a weight. -/
theorem evalY_mul_ψ_mul_e (s : ℕ) (hs : s + 1 < ν.card) (f : MvPowerSeries (Fin ν.card) k)
    (j : Seq ν) :
    D.evalY f * D.ψ s * D.e j =
      D.ψ s * D.evalY (swapSeriesAt (k := k) ⟨s, by omega⟩ ⟨s + 1, hs⟩ f) * D.e j +
        (if j.lbl ⟨s, by omega⟩ = j.lbl ⟨s + 1, hs⟩ then (1 : k) else 0) •
          D.evalY (dividedDifferenceAt (k := k) ⟨s, by omega⟩ ⟨s + 1, hs⟩
            (by simp [Fin.ext_iff]) f) * D.e j :=
  slide_series s hs (j.lbl ⟨s, by omega⟩ = j.lbl ⟨s + 1, hs⟩) (y := D.y)
    (fun u v _ => D.y_comm u v) D.y_nilpotent (fun t => (D.y_mul_e t j).symm)
    (D.ψ_mul_y s) (D.ψ_mul_y_succ s hs j) (D.y_succ_mul_ψ s hs j) f

private theorem slide_ψ (r : ℕ) (hr : r + 1 < n) (i : Seq ν) (f : S) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    ∃ g, (X a - X b) * g = rename (sadj n r) f - f ∧
      D.evalY f * (D.ψ r * D.e i) =
        D.ψ r * D.e i * D.evalY (rename (sadj n r) f) +
        if i.lbl a = i.lbl b then D.e i * D.evalY g else 0 := by
  intro a b
  exact slide_weight r hr (i.lbl a = i.lbl b) (E := D.evalY)
    (fun z => (D.evalY_e z i).symm) f (D.evalY_mul_ψ_mul_e r hr f i)

private theorem braid_word (r s : ℕ) (hr : r + 1 < n) (hs : s + 1 < n) (i : Seq ν)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, hr⟩)
    (h' : (sadj n r • i).lbl ⟨s, by omega⟩ = (sadj n r • i).lbl ⟨s + 1, hs⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    let c : Fin n := ⟨s, by omega⟩
    let d : Fin n := ⟨s + 1, hs⟩
    let j := sadj n r • i
    let u := (qSeries k a b (i.lbl a) (i.lbl b))⁻¹
    let v := (qSeries k c d (j.lbl c) (j.lbl d))⁻¹
    let f := (qSeries k a b (j.lbl a) (j.lbl b))⁻¹
    let R := rename (R := k) (sadj n r)
    let T := rename (R := k) (sadj n s)
    let P := D.blockPhi r hr
    let Q := D.blockPhi s hs
    ∃ g, (X (sadj n r c) - X (sadj n r d)) * g = R (T f) - R f ∧
      D.ψ r * D.ψ s * D.ψ r * D.e i =
        P * Q * P * D.e i * D.evalY (u * R (v * T f)) +
        P * P * D.e i * D.evalY (u * g) := by
  intro a b c d j u v f R T P Q
  have hj : sadj n s • j = j := KLRAlgebra.sadj_smul_eq_self hs h'
  have hi : D.e j * (D.ψ r * D.e i) = D.ψ r * D.e i := by
    rw [D.ψ_mul_e, ← mul_assoc, D.e_mul_e j j, ite_eq_left rfl]
  have hm : D.e j * (D.ψ s * D.e j) = D.ψ s * D.e j := by
    rw [D.ψ_mul_e, hj, ← mul_assoc, D.e_mul_e, ite_eq_left rfl]
  have hp : D.ψ r * D.e i = P * D.e i * D.evalY u := by
    rw [D.ψ_mul_e_eq i r hr, mul_assoc, qInv, D.evalY_e, ← mul_assoc]
  have hq : D.ψ s * D.e j = Q * D.e j * D.evalY v := by
    rw [D.ψ_mul_e_eq j s hs, mul_assoc, qInv, D.evalY_e, ← mul_assoc]
  obtain ⟨g, hg, hw⟩ := D.slide_ψ s hs j f
  rw [ite_eq_left h'] at hw
  have slide (z : S) : D.evalY z * (D.ψ r * D.e i) = D.ψ r * D.e i * D.evalY (R z) := by
    obtain ⟨_, _, hz⟩ := D.slide_ψ r hr i z
    rwa [ite_eq_right h, add_zero] at hz
  refine ⟨R g, ?_, ?_⟩
  · simpa only [map_mul, map_sub, rename_X, R] using congrArg R hg
  · rw [map_mul, map_mul D.evalY u]
    exact expand_word hi hm hp hq (D.ψ_mul_e_eq j r hr) hw
      (by rw [← map_mul]; exact slide (v * T f)) (slide g)

-- Evaluation followed by projection is multiplicative, with unit e(i).
private theorem val_project_mul (i : Seq ν) (f g : S) :
    (D.e i * D.evalY (f * g)).val =
      (D.e i * D.evalY f).val * (D.e i * D.evalY g).val := by
  rw [← Corner.val_mul, map_mul, ← mul_assoc, ← mul_assoc,
    mul_assoc (D.e i) (D.evalY f) (D.e i), D.evalY_e, ← mul_assoc, D.e_mul_e, ite_eq_left rfl]

private theorem val_project_sub (i : Seq ν) (f g : S) :
    (D.e i * D.evalY (f - g)).val =
      (D.e i * D.evalY f).val - (D.e i * D.evalY g).val := by
  rw [map_sub, mul_sub, Corner.val_sub]

private theorem val_project_p (i : Seq ν) (a b : Fin n) (h : i.lbl a ≠ i.lbl b) :
    (D.e i * D.evalY (pSeries k a b (i.lbl a) (i.lbl b))).val =
      D.xDiffInv a b i.val h := by
  rw [← D.evalY_e]
  exact D.p_mul_e_of_ne a b i h

private theorem blockPhi_square (r : ℕ) (hr : r + 1 < n) (i : Seq ν)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, hr⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    D.blockPhi r hr * D.blockPhi r hr * D.e i =
      D.e i * D.evalY (1 - pSeries k a b (i.lbl a) (i.lbl b) ^ 2) := by
  intro a b
  apply Corner.ext
  rw [mul_assoc, blockPhi_mul_val, blockPhi_mul_val, val_e, ← mul_assoc, ← pow_two,
    D.phi_sq_mul_weightIdem, dite_eq_right h, D.val_project_sub, map_one, mul_one, val_e,
    pow_two, pow_two, D.val_project_mul, D.val_project_p i a b h]

private theorem blockPhi_braid_outer (r : ℕ) (hr : r + 2 < n) (i : Seq ν)
    (he : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 2, hr⟩)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, by omega⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, by omega⟩
    let c : Fin n := ⟨r + 2, hr⟩
    let p := pSeries k a b (i.lbl a) (i.lbl b)
    let q := pSeries k b c (i.lbl b) (i.lbl c)
    let P := D.blockPhi r (by omega)
    let Q := D.blockPhi (r + 1) hr
    P * Q * P * D.e i = Q * P * Q * D.e i +
      D.e i * D.evalY ((p - q) * (p * q - p - q)) := by
  intro a b c p q P Q
  have h' : i.lbl b ≠ i.lbl c := fun e => h (he.trans e.symm)
  have hb := D.phi_braid_mul_weightIdem r hr i.val
  dsimp only at hb
  rw [dite_eq_left he, dite_eq_right h, add_mul] at hb
  apply Corner.ext
  rw [Corner.val_add]
  simp only [P, Q, mul_assoc, blockPhi_mul_val, val_e]
  simp only [mul_assoc, D.xDiffInv_mul_weightIdem, sub_mul, mul_sub] at hb
  simp only [p, q, D.val_project_mul, D.val_project_sub, D.val_project_p i a b h,
    D.val_project_p i b c h']
  simpa only [mul_assoc, sub_mul, mul_sub] using hb

/-- BK09 Theorem 3.2, relation (1.15), case 4. The outside labels coincide
and differ from the middle label, including the double edge in characteristic two. -/
theorem braid_case4 (r : ℕ) (hr : r + 2 < n) (i : Seq ν)
    (he : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 2, hr⟩)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, by omega⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, by omega⟩
    let c : Fin n := ⟨r + 2, hr⟩
    (D.ψ r * D.ψ (r + 1) * D.ψ r - D.ψ (r + 1) * D.ψ r * D.ψ (r + 1)) * D.e i =
      BKFamily.braidCoeff (i.lbl a) (i.lbl b) (D.y a) (D.y b) (D.y c) * D.e i := by
  intro a b c
  have hr' : r + 1 < n := by omega
  have h' : i.lbl b ≠ i.lbl c := fun e => h (he.trans e.symm)
  have ha : sadj n (r + 1) a = a :=
    sadj_apply_of_ne a (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hc : sadj n r ⟨r + 1 + 1, hr⟩ = ⟨r + 1 + 1, hr⟩ :=
    sadj_apply_of_ne c (by simp [c]) (by simp [c])
  have h₁ : (sadj n r • i).lbl b = (sadj n r • i).lbl c := by
    rw [Seq.lbl, Seq.lbl, KLRAlgebra.sadj_smul_apply, KLRAlgebra.sadj_smul_apply,
      sadj_apply_right hr', hc]
    exact he
  have h₂ : (sadj n (r + 1) • i).lbl a = (sadj n (r + 1) • i).lbl b := by
    rw [Seq.lbl, Seq.lbl, KLRAlgebra.sadj_smul_apply, KLRAlgebra.sadj_smul_apply,
      ha, sadj_apply_left hr]
    exact he
  obtain ⟨g, hg, hw⟩ := D.braid_word r (r + 1) hr' hr i h h₁
  obtain ⟨l, hl, hw'⟩ := D.braid_word (r + 1) r hr hr' i h' h₂
  have hb := D.blockPhi_braid_outer r hr i he h
  have hp := D.blockPhi_square r hr' i h
  have hq := D.blockPhi_square (r + 1) hr i h'
  have hi : i.val ⟨r + 1 + 1, hr⟩ = i.val ⟨r, by omega⟩ := he.symm
  dsimp only [a] at ha
  simp only [← he] at hb
  simp only [Seq.lbl, KLRAlgebra.sadj_smul_apply, map_mul (rename _), rename_qSeries_inv,
    sadj_apply_left hr', sadj_apply_right hr', sadj_apply_left hr, sadj_apply_right hr,
    ha, hc, hi] at hg hl hw hw' hq
  rw [sub_mul, hw, hw', subtract_words D.evalY (fun z => (D.evalY_e z i).symm)
      _ _ _ g l hb hp hq,
    braid_series k a b c _ _ (by simp [a, c]) h g l hg hl,
    map_braidCoeff, D.evalY_X, D.evalY_X, D.evalY_X]

end BrundanKleshchev.DegenerateData
