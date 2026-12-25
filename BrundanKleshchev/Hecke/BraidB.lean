/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.BraidCommon
import BrundanKleshchev.Hecke.IntertwinerBraid
import BrundanKleshchev.Hecke.KLGenerators

/-!
# BK09 Theorem 4.2, relation (1.15), case 4

On the weight iji, expand both words using (2.6). We compute A + B - C in
the series ring, where the outside dot difference can be cancelled. The
inclusion of the block identifies the coefficients with (4.19) and (4.20).
-/

noncomputable section

namespace BrundanKleshchev.HeckeData

open Categorification KLR TypeA IsIdempotentElem.Corner Hecke BrundanKleshchev.Braid
open MvPowerSeries (C constantCoeff rename rename_X)
open MvPowerSeries renaming X → Xs

variable {m : ℕ} {k : Type*} [Field k] {q : k}

section Series

variable {d : ℕ}
local notation "S" => MvPowerSeries (Fin d) k

-- The coefficients in (4.19) and (4.20), with x, y, z standing for (4.22).
private def squareFactor (q : k) (x y : S) : S :=
  (y - C q * x) * (x - C q * y) * (y - x)⁻¹ * (x - y)⁻¹

private def braidFactor (q : k) (x y z : S) : S :=
  (1 - C q) ^ 2 * ((x * z - y * y) * (x * y - C q * (y * z)) *
    ((x - y)⁻¹ * (x - y)⁻¹ * (y - z)⁻¹ * (y - z)⁻¹))

/-- BK09 Theorem 4.2, (1.15), case 4. The rational identity with denominators cleared. -/
private theorem rational_identity {R : Type*} [CommRing R] (q x y z : R) :
    (z - x) * ((1 - q) ^ 2 * (x * z - y * y) * y) =
      (y - q * x) * (x - q * y) * (y - z) ^ 2 -
      (z - q * y) * (y - q * z) * (x - y) ^ 2 := by
  ring

private theorem squareFactor_eq (x y : S) (h : constantCoeff (x - y) ≠ 0) :
    squareFactor q x y = -((y - C q * x) * (x - C q * y)) * ((x - y)⁻¹) ^ 2 := by
  have h' : constantCoeff (y - x) ≠ 0 := by rwa [← neg_sub, map_neg, neg_ne_zero]
  have hi : (y - x)⁻¹ = -(x - y)⁻¹ := by
    rw [MvPowerSeries.inv_eq_iff_mul_eq_one h', neg_mul, ← mul_neg, neg_sub,
      MvPowerSeries.inv_mul_cancel _ h]
  rw [squareFactor, hi]
  ring

private theorem braidFactor_mul {x y z t δ : S}
    (hx : constantCoeff (x - y) ≠ 0) (hy : constantCoeff (y - z) ≠ 0)
    (ht : δ * (x - C q * z) * t = z - x) :
    δ * braidFactor q x y z * t = squareFactor q y z - squareFactor q x y := by
  have cancel (f : S) (h : constantCoeff f ≠ 0) : f ^ 2 * (f⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, MvPowerSeries.mul_inv_cancel _ h, one_pow]
  rw [squareFactor_eq _ _ hx, squareFactor_eq _ _ hy]
  calc
    _ = δ * (x - C q * z) * t * ((1 - C q) ^ 2 * (x * z - y * y) * y) *
        (((x - y)⁻¹) ^ 2 * ((y - z)⁻¹) ^ 2) := by
      unfold braidFactor
      ring
    _ = _ := by
      rw [ht, rational_identity, sub_mul]
      rw [mul_assoc _ ((y - z) ^ 2), mul_left_comm ((y - z) ^ 2), cancel _ hy, mul_one,
        mul_assoc _ ((x - y) ^ 2), ← mul_assoc ((x - y) ^ 2), cancel _ hx, one_mul]
      ring

variable (hq : IsPrimitiveRoot q (m + 2)) (a b c : Fin d) (i j : Fin (m + 2))

include hq in
private theorem rename_Q_inv (w : Equiv.Perm (Fin d)) :
    rename w (Q q i j a b)⁻¹ = (Q q i j (w a) (w b))⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_Q i j _ _ hq),
    ← rename_Q, ← map_mul, MvPowerSeries.inv_mul_cancel _ (constantCoeff_Q i j a b hq), map_one]

include hq in
private theorem square_div_Q (h : i ≠ j) :
    squareFactor q (Y q i a) (Y q j b) * (Q q i j a b)⁻¹ * (Q q j i b a)⁻¹ =
      (Xs b - Xs a) ^ Quiver.arrows i j * (Xs a - Xs b) ^ Quiver.arrows j i := by
  rw [squareFactor, ← P_product i j a b hq h, ← Q_product i j a b hq h,
    mul_right_comm _ _ (Q q i j a b)⁻¹, mul_right_comm _ (Q q j i b a),
    MvPowerSeries.mul_inv_cancel _ (constantCoeff_Q i j a b hq), one_mul, mul_right_comm,
    MvPowerSeries.mul_inv_cancel _ (constantCoeff_Q j i b a hq), one_mul]

-- (4.22), (4.33): x - qz = q^i Q and z - x = q^i (y₁ - y₃).
include hq in
private theorem outside_factor :
    (Xs a - Xs c) * (Y q i a - C q * Y q i c) * (Q q i i a c)⁻¹ =
      Y q i c - Y q i a := by
  have he : Y q i a - C q * Y q i c = C (q ^ i.val) * Q q i i a c := by
    rw [Y, Y, Q, ite_eq_left rfl]
    ring
  rw [he, mul_assoc, mul_assoc, MvPowerSeries.mul_inv_cancel _ (constantCoeff_Q i i a c hq),
    mul_one, Y, Y]
  ring

include hq in
private theorem braid_series (hac : a ≠ c) (h : i ≠ j) (g l : S)
    (hg : (Xs a - Xs c) * g = (Q q j i b c)⁻¹ - (Q q j i b a)⁻¹)
    (hl : (Xs a - Xs c) * l = (Q q i j a b)⁻¹ - (Q q i j c b)⁻¹) :
    let x := Y q i a
    let y := Y q j b
    let z := Y q i c
    let u := (Q q i j a b)⁻¹
    let v := (Q q j i b c)⁻¹
    braidFactor q x y z * (u * ((Q q i i a c)⁻¹ * v)) +
      squareFactor q x y * (u * g) - squareFactor q y z * (v * l) =
      BKFamily.braidCoeff i j (Xs a) (Xs b) (Xs c) := by
  have ha := braidFactor_mul (constantCoeff_Y_sub i j a b hq h)
    (constantCoeff_Y_sub j i b c hq h.symm) (outside_factor hq a c i)
  apply mul_left_cancel₀ (sub_X_ne_zero_of_ne a c hac)
  rw [combine_terms ha hg hl,
    square_div_Q hq b c j i h.symm, square_div_Q hq a b i j h, arrow_difference]

end Series

variable {A : Type*} [Ring A] [Algebra k A]
  (ν : Multiset (Fin (m + 2))) (D : HeckeData m k q A ν.card) (hq : IsPrimitiveRoot q (m + 2))

local notation "n" => Multiset.card ν
local notation "S" => MvPowerSeries (Fin n) k

/-- BK09 (2.6) in the Hecke block, with the divided difference specified before evaluation. -/
theorem slide_ψ (r : ℕ) (hr : r + 1 < n) (i : Seq ν) (f : S) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    ∃ g, (Xs a - Xs b) * g = rename (sadj n r) f - f ∧
      D.ev ν hq f * (D.ψ ν hq r * D.e ν hq i) =
        D.ψ ν hq r * D.e ν hq i * D.ev ν hq (rename (sadj n r) f) +
        if i.lbl a = i.lbl b then D.e ν hq i * D.ev ν hq g else 0 := by
  intro a b
  apply slide_weight r hr (i.lbl a = i.lbl b) (D.e_ev ν hq i) f
  exact slide_series r hr (i.lbl a = i.lbl b) (y := D.y ν hq)
    (fun u v _ => D.y_comm ν hq u v) (D.y_nilpotent ν hq) (fun t => (D.y_mul_e ν hq t i).symm)
    (D.ψ_mul_y ν hq r) (D.ψ_mul_y_succ ν hq r hr i) (D.y_succ_mul_ψ ν hq r hr i) f

private theorem braid_word (r s : ℕ) (hr : r + 1 < n) (hs : s + 1 < n) (i : Seq ν)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, hr⟩)
    (h' : (sadj n r • i).lbl ⟨s, by omega⟩ = (sadj n r • i).lbl ⟨s + 1, hs⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    let c : Fin n := ⟨s, by omega⟩
    let d : Fin n := ⟨s + 1, hs⟩
    let j := sadj n r • i
    let u := (Q q (i.lbl a) (i.lbl b) a b)⁻¹
    let v := (Q q (j.lbl c) (j.lbl d) c d)⁻¹
    let f := (Q q (j.lbl a) (j.lbl b) a b)⁻¹
    let R := rename (R := k) (sadj n r)
    let T := rename (R := k) (sadj n s)
    let P := D.blockPhi ν hq r hr
    let Q := D.blockPhi ν hq s hs
    ∃ g, (Xs (sadj n r c) - Xs (sadj n r d)) * g = R (T f) - R f ∧
      D.ψ ν hq r * D.ψ ν hq s * D.ψ ν hq r * D.e ν hq i =
        P * Q * P * D.e ν hq i * D.ev ν hq (u * R (v * T f)) +
        P * P * D.e ν hq i * D.ev ν hq (u * g) := by
  intro a b c d j u v f R T P Q
  have hj : sadj n s • j = j := KLRAlgebra.sadj_smul_eq_self hs h'
  have hi : D.e ν hq j * (D.ψ ν hq r * D.e ν hq i) = D.ψ ν hq r * D.e ν hq i := by
    rw [D.ψ_mul_e ν hq, ← mul_assoc, D.e_mul_e ν hq j j, ite_eq_left rfl]
  have hm : D.e ν hq j * (D.ψ ν hq s * D.e ν hq j) = D.ψ ν hq s * D.e ν hq j := by
    rw [D.ψ_mul_e ν hq, hj, ← mul_assoc, D.e_mul_e ν hq, ite_eq_left rfl]
  have hp : D.ψ ν hq r * D.e ν hq i = P * D.e ν hq i * D.ev ν hq u := by
    rw [D.ψ_e ν hq r hr i, mul_assoc, ← (D.e_ev ν hq _ _).eq, ← mul_assoc]
  have hQ : D.ψ ν hq s * D.e ν hq j = Q * D.e ν hq j * D.ev ν hq v := by
    rw [D.ψ_e ν hq s hs j, mul_assoc, ← (D.e_ev ν hq _ _).eq, ← mul_assoc]
  obtain ⟨g, hg, hw⟩ := D.slide_ψ ν hq s hs j f
  rw [ite_eq_left h'] at hw
  have slide (z : S) : D.ev ν hq z * (D.ψ ν hq r * D.e ν hq i) =
      D.ψ ν hq r * D.e ν hq i * D.ev ν hq (R z) := by
    obtain ⟨_, _, hz⟩ := D.slide_ψ ν hq r hr i z
    rwa [ite_eq_right h, add_zero] at hz
  refine ⟨R g, ?_, ?_⟩
  · simpa only [map_mul, map_sub, rename_X, R] using congrArg R hg
  · rw [map_mul, map_mul (D.ev ν hq) u]
    exact expand_word hi hm hp hQ (D.ψ_e ν hq r hr j) hw
      (by rw [← map_mul]; exact slide (v * T f)) (slide g)

-- Evaluation on a single weight. In particular a series inverse with
-- invertible constant term acts as an inverse on this weight.
private def project (i : Seq ν) (f : S) : A :=
  cornerVal _ (D.e ν hq i * D.ev ν hq f)

private theorem project_mul (i : Seq ν) (f g : S) :
    D.project ν hq i (f * g) = D.project ν hq i f * D.project ν hq i g := by
  unfold project
  rw [← map_mul, map_mul (D.ev ν hq), ← mul_assoc, ← mul_assoc,
    mul_assoc (D.e ν hq i) (D.ev ν hq f) (D.e ν hq i), ← (D.e_ev ν hq i f).eq,
    ← mul_assoc, D.e_mul_e, ite_eq_left rfl]

private theorem project_sub_mul (i : Seq ν) (f g t : S) :
    D.project ν hq i ((f - g) * t) = D.project ν hq i (f * t) - D.project ν hq i (g * t) := by
  unfold project
  rw [sub_mul, map_sub, mul_sub, map_sub]

private theorem project_C_mul (i : Seq ν) (c : k) (f : S) :
    D.project ν hq i (C c * f) = c • D.project ν hq i f := by
  unfold project
  rw [map_mul (D.ev ν hq), ev_C, smul_mul_assoc, one_mul, mul_smul_comm, incl_smul]

private theorem project_Y_mul (i : Seq ν) (a : Fin n) (f : S) :
    D.project ν hq i (Y q (i.lbl a) a * f) = D.X a * D.project ν hq i f := by
  unfold project
  rw [map_mul (D.ev ν hq), ← mul_assoc, (D.e_ev ν hq i _).eq, D.ev_Y_mul_e, mul_assoc,
    incl_blockX_mul]

private theorem project_inv (i : Seq ν) (a b : Fin n) (h : i.lbl a ≠ i.lbl b) :
    D.project ν hq i (Y q (i.lbl a) a - Y q (i.lbl b) b)⁻¹ =
      D.XDiffInv hq a b i.val h := by
  let f := Y q (i.lbl a) a - Y q (i.lbl b) b
  have he : (D.X a - D.X b) * D.project ν hq i f⁻¹ = D.weightIdem hq i.val := by
    rw [sub_mul, ← D.project_Y_mul ν hq i a, ← D.project_Y_mul ν hq i b,
      ← D.project_sub_mul, MvPowerSeries.mul_inv_cancel _ (constantCoeff_Y_sub _ _ a b hq h),
      project, map_one, mul_one, incl_e]
  obtain ⟨hu, _, _, hv⟩ := D.XDiffInv_spec hq a b i.val h
  have hh := congrArg (D.XDiffInv hq a b i.val h * ·) he
  rw [← mul_assoc, hv, hu, project, ← D.incl_e ν hq i, ← map_mul, ← mul_assoc,
    D.e_mul_e, ite_eq_left rfl] at hh
  exact hh

private theorem blockPhi_square (r : ℕ) (hr : r + 1 < n) (i : Seq ν)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, hr⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, hr⟩
    D.blockPhi ν hq r hr * D.blockPhi ν hq r hr * D.e ν hq i =
      D.e ν hq i * D.ev ν hq (squareFactor q (Y q (i.lbl a) a) (Y q (i.lbl b) b)) := by
  intro a b
  apply incl_injective
  rw [mul_assoc, incl_blockPhi_mul, incl_blockPhi_mul, incl_e, ← mul_assoc, ← pow_two,
    D.phi_sq_mul_weightIdem, dite_eq_right h]
  change _ = D.project ν hq i _
  rw [squareFactor, mul_right_comm (_ - _) (_ - _), mul_assoc (_ * _),
    D.project_mul, D.project_sub_mul, D.project_sub_mul]
  simp only [mul_assoc, project_C_mul, project_Y_mul, project_inv ν D hq i a b h,
    project_inv ν D hq i b a h.symm, sub_mul, smul_mul_assoc, a, b]

private theorem blockPhi_braid_outer (r : ℕ) (hr : r + 2 < n) (i : Seq ν)
    (he : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 2, hr⟩)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, by omega⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, by omega⟩
    let c : Fin n := ⟨r + 2, hr⟩
    let P := D.blockPhi ν hq r (by omega)
    let Q := D.blockPhi ν hq (r + 1) hr
    P * Q * P * D.e ν hq i = Q * P * Q * D.e ν hq i +
      D.e ν hq i * D.ev ν hq
        (braidFactor q (Y q (i.lbl a) a) (Y q (i.lbl b) b) (Y q (i.lbl c) c)) := by
  intro a b c P Q
  have h' : i.lbl b ≠ i.lbl c := fun e => h (he.trans e.symm)
  have hb := D.phi_braid_mul_weightIdem hq r hr i.val
  dsimp only at hb
  rw [dite_eq_left he, dite_eq_right h, add_mul] at hb
  apply incl_injective
  rw [map_add]
  simp only [P, Q, mul_assoc, incl_blockPhi_mul, incl_e]
  rw [← mul_assoc, ← mul_assoc, hb, mul_assoc, mul_assoc]
  congr 1
  change _ = D.project ν hq i _
  rw [braidFactor, show (1 - C q : S) ^ 2 = C ((1 - q) ^ 2) by rw [map_pow, map_sub, map_one],
    D.project_C_mul]
  have hv := (D.XDiffInv_spec hq b c i.val h').1
  simp only [mul_assoc, project_sub_mul, project_Y_mul, project_C_mul, smul_mul_assoc]
  rw [hv]
  simp only [project_mul, D.project_inv ν hq i a b h, D.project_inv ν hq i b c h',
    sub_mul, smul_mul_assoc, mul_assoc]
  rfl

/-- BK09 Theorem 4.2, relation (1.15), case 4. The outside labels coincide
and differ from the middle label, including the double edge at order two. -/
theorem braid_case4 (r : ℕ) (hr : r + 2 < n) (i : Seq ν)
    (he : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 2, hr⟩)
    (h : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, by omega⟩) :
    let a : Fin n := ⟨r, by omega⟩
    let b : Fin n := ⟨r + 1, by omega⟩
    let c : Fin n := ⟨r + 2, hr⟩
    (D.ψ ν hq r * D.ψ ν hq (r + 1) * D.ψ ν hq r -
      D.ψ ν hq (r + 1) * D.ψ ν hq r * D.ψ ν hq (r + 1)) * D.e ν hq i =
      BKFamily.braidCoeff (i.lbl a) (i.lbl b) (D.y ν hq a) (D.y ν hq b) (D.y ν hq c) * D.e ν hq i := by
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
  obtain ⟨g, hg, hw⟩ := D.braid_word ν hq r (r + 1) hr' hr i h h₁
  obtain ⟨l, hl, hw'⟩ := D.braid_word ν hq (r + 1) r hr hr' i h' h₂
  have hb := D.blockPhi_braid_outer ν hq r hr i he h
  have hp := D.blockPhi_square ν hq r hr' i h
  have hQ := D.blockPhi_square ν hq (r + 1) hr i h'
  have hi : i.val ⟨r + 1 + 1, hr⟩ = i.val ⟨r, by omega⟩ := he.symm
  dsimp only [a] at ha
  simp only [← he] at hb
  simp only [Seq.lbl, KLRAlgebra.sadj_smul_apply, map_mul (rename _), rename_Q_inv hq,
    sadj_apply_left hr', sadj_apply_right hr', sadj_apply_left hr, sadj_apply_right hr,
    ha, hc, hi] at hg hl hw hw' hQ
  rw [sub_mul, hw, hw', subtract_words (D.ev ν hq) (D.e_ev ν hq i) _ _ _ g l hb hp hQ,
    braid_series hq a b c _ _ (by simp [a, c]) h g l hg hl,
    map_braidCoeff, D.ev_X, D.ev_X, D.ev_X]

end BrundanKleshchev.HeckeData
