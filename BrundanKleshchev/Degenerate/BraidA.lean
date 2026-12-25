/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.BraidB
import BrundanKleshchev.Degenerate.Quadratic

/-!
# The braid relation (1.15) for degenerate generators, cases 1, 2, 3 and 5

BK09 Theorem 3.2, relation (1.15).  We push the normalizing series to the right through the
crossings by BK09 (2.6), and compare with the modified braid relation (3.20).
-/

noncomputable section

open Categorification Categorification.KLR Categorification.TypeA MvPowerSeries

namespace BrundanKleshchev.DegenerateData

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] [CharP k (m + 2)]
  {ν : Multiset (Fin (m + 2))} (D : DegenerateData m k A ν.card)

/-- BK09 (1.8). The adjacent transposition swaps the labels of a weight. -/
theorem lbl_sadj (s : ℕ) (i : Seq ν) (t : Fin ν.card) :
    (sadj ν.card s • i).lbl t = i.lbl (sadj ν.card s t) :=
  KLRAlgebra.sadj_smul_apply s i t

variable (k) in
/-- The inverse of the normalizing series of BK09 (3.30), at arbitrary positions. -/
def qInvSeries {n : ℕ} (a b : Fin n) (x y : Fin (m + 2)) : MvPowerSeries (Fin n) k :=
  (qSeries k a b x y)⁻¹

omit [CharP k (m + 2)] in
/-- The swap in BK09 (2.1) is the action of the adjacent transposition. -/
theorem swapSeriesAt_eq_rename (s : ℕ) (hs : s + 1 < ν.card) :
    swapSeriesAt (k := k) (⟨s, by omega⟩ : Fin ν.card) ⟨s + 1, hs⟩ = rename (sadj ν.card s) := by
  rw [swapSeriesAt, sadj, dite_eq_left hs]

/-- BK09 (3.29) for the inverse normalizer under an adjacent swap. -/
theorem swapSeries_qInvSeries (s : ℕ) (hs : s + 1 < ν.card) (p q : Fin ν.card)
    (x y : Fin (m + 2)) :
    swapSeriesAt (k := k) (⟨s, by omega⟩ : Fin ν.card) ⟨s + 1, hs⟩ (qInvSeries k p q x y) =
      qInvSeries k (sadj ν.card s p) (sadj ν.card s q) x y := by
  unfold qInvSeries
  rw [swapSeriesAt_eq_rename, rename_qSeries_inv]

/-- BK09 (1.8). A crossing carries weight `j` to the transposed weight. -/
theorem e_mul_ψ_support (s : ℕ) (j : Seq ν) {y : D.Block} (hy : D.e j * y = y) :
    D.e (sadj ν.card s • j) * (D.ψ s * y) = D.ψ s * y := by
  rw [← mul_assoc, ← D.ψ_mul_e s j, mul_assoc, hy]

/-- BK09 (2.6) on a weight with distinct adjacent labels. -/
theorem push_ne (s : ℕ) (hs : s + 1 < ν.card) (f : MvPowerSeries (Fin ν.card) k) (j : Seq ν)
    {x : D.Block} (hx : D.e j * x = x) (h : j.lbl ⟨s, by omega⟩ ≠ j.lbl ⟨s + 1, hs⟩) :
    D.evalY f * D.ψ s * x =
      D.ψ s * D.evalY (swapSeriesAt (k := k) ⟨s, by omega⟩ ⟨s + 1, hs⟩ f) * x := by
  have h1 := D.evalY_mul_ψ_mul_e s hs f j
  have z (y : D.Block) : (0 : k) • y = 0 := zero_smul k y
  rw [ite_eq_right h, z, zero_mul, add_zero] at h1
  calc _ = D.evalY f * D.ψ s * (D.e j * x) := by rw [hx]
    _ = _ := by rw [← mul_assoc, h1, mul_assoc, hx]

/-- BK09 (2.6) on a weight with equal adjacent labels. -/
theorem push_eq (s : ℕ) (hs : s + 1 < ν.card) (f : MvPowerSeries (Fin ν.card) k) (j : Seq ν)
    {x : D.Block} (hx : D.e j * x = x) (h : j.lbl ⟨s, by omega⟩ = j.lbl ⟨s + 1, hs⟩) :
    D.evalY f * D.ψ s * x =
      D.ψ s * D.evalY (swapSeriesAt (k := k) ⟨s, by omega⟩ ⟨s + 1, hs⟩ f) * x +
        D.evalY (dividedDifferenceAt (k := k) ⟨s, by omega⟩ ⟨s + 1, hs⟩
          (by simp [Fin.ext_iff]) f) * x := by
  have h1 := D.evalY_mul_ψ_mul_e s hs f j
  rw [ite_eq_left h, one_smul] at h1
  calc _ = D.evalY f * D.ψ s * (D.e j * x) := by rw [hx]
    _ = _ := by rw [← mul_assoc, h1]; simp only [add_mul, mul_assoc, hx]

/-- BK09 (3.32) on an element supported on weight `j`. -/
theorem ψ_mul_support (s : ℕ) (hs : s + 1 < ν.card) (j : Seq ν) {x : D.Block}
    (hx : D.e j * x = x) :
    D.ψ s * x = D.blockPhi s hs * D.evalY (qInvSeries k ⟨s, by omega⟩ ⟨s + 1, hs⟩
      (j.lbl ⟨s, by omega⟩) (j.lbl ⟨s + 1, hs⟩)) * x := by
  have h := D.ψ_mul_e_eq j s hs
  calc _ = D.ψ s * (D.e j * x) := by rw [hx]
    _ = _ := by
      rw [← mul_assoc, h]
      simp only [qInv, qInvSeries, mul_assoc, hx]

/-- Idempotence of the weight projector in BK09 (1.7). -/
theorem e_mul_e_self (i : Seq ν) : D.e i * D.e i = D.e i := by
  rw [D.e_mul_e, ite_eq_left rfl]

/-- Series in the dots preserve each weight by BK09 (1.8) and (2.3). -/
theorem e_mul_evalY (i : Seq ν) (f : MvPowerSeries (Fin ν.card) k) {x : D.Block}
    (hx : D.e i * x = x) : D.e i * (D.evalY f * x) = D.evalY f * x := by
  rw [← mul_assoc, ← D.evalY_e f i, mul_assoc, hx]

section Perm

variable (r : ℕ) (hr : r + 2 < ν.card)

private theorem sadj_r_a : sadj ν.card r ⟨r, by omega⟩ = ⟨r + 1, by omega⟩ := sadj_apply_left (by omega)
private theorem sadj_r_b : sadj ν.card r ⟨r + 1, by omega⟩ = ⟨r, by omega⟩ := sadj_apply_right (by omega)
private theorem sadj_r_c : sadj ν.card r ⟨r + 1 + 1, hr⟩ = ⟨r + 1 + 1, hr⟩ :=
  sadj_apply_of_ne _ (by show r + 1 + 1 ≠ r; omega) (by show r + 1 + 1 ≠ r + 1; omega)
private theorem sadj_s_a : sadj ν.card (r + 1) ⟨r, by omega⟩ = ⟨r, by omega⟩ :=
  sadj_apply_of_ne _ (by show r ≠ r + 1; omega) (by show r ≠ r + 1 + 1; omega)
private theorem sadj_s_b : sadj ν.card (r + 1) ⟨r + 1, by omega⟩ = ⟨r + 1 + 1, hr⟩ :=
  sadj_apply_left (k := r + 1) hr
private theorem sadj_s_c : sadj ν.card (r + 1) ⟨r + 1 + 1, hr⟩ = ⟨r + 1, by omega⟩ :=
  sadj_apply_right (k := r + 1) hr

variable (i : Seq ν)

private theorem lbl_j_a : (sadj ν.card r • i).lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, by omega⟩ := by
  rw [lbl_sadj, sadj_r_a r hr]
private theorem lbl_j_b : (sadj ν.card r • i).lbl ⟨r + 1, by omega⟩ = i.lbl ⟨r, by omega⟩ := by
  rw [lbl_sadj, sadj_r_b r hr]
private theorem lbl_j_c : (sadj ν.card r • i).lbl ⟨r + 1 + 1, hr⟩ = i.lbl ⟨r + 1 + 1, hr⟩ := by
  rw [lbl_sadj, sadj_r_c r hr]
private theorem lbl_l_a : (sadj ν.card (r + 1) • sadj ν.card r • i).lbl ⟨r, by omega⟩ =
    i.lbl ⟨r + 1, by omega⟩ := by
  rw [lbl_sadj, sadj_s_a r hr, lbl_j_a r hr]
private theorem lbl_l_b : (sadj ν.card (r + 1) • sadj ν.card r • i).lbl ⟨r + 1, by omega⟩ =
    i.lbl ⟨r + 1 + 1, hr⟩ := by
  rw [lbl_sadj, sadj_s_b r hr, lbl_j_c r hr]
private theorem lbl_j'_a : (sadj ν.card (r + 1) • i).lbl ⟨r, by omega⟩ = i.lbl ⟨r, by omega⟩ := by
  rw [lbl_sadj, sadj_s_a r hr]
private theorem lbl_j'_b : (sadj ν.card (r + 1) • i).lbl ⟨r + 1, by omega⟩ = i.lbl ⟨r + 1 + 1, hr⟩ := by
  rw [lbl_sadj, sadj_s_b r hr]
private theorem lbl_j'_c : (sadj ν.card (r + 1) • i).lbl ⟨r + 1 + 1, hr⟩ = i.lbl ⟨r + 1, by omega⟩ := by
  rw [lbl_sadj, sadj_s_c r hr]
private theorem lbl_l'_b : (sadj ν.card r • sadj ν.card (r + 1) • i).lbl ⟨r + 1, by omega⟩ =
    i.lbl ⟨r, by omega⟩ := by
  rw [lbl_sadj, sadj_r_b r hr, lbl_j'_a r hr]
private theorem lbl_l'_c : (sadj ν.card r • sadj ν.card (r + 1) • i).lbl ⟨r + 1 + 1, hr⟩ =
    i.lbl ⟨r + 1, by omega⟩ := by
  rw [lbl_sadj, sadj_r_c r hr, lbl_j'_c r hr]

end Perm

section Equal

local notation "n" => Multiset.card ν
local notation "S" => MvPowerSeries (Fin n) k

-- BK09 (3.27), (3.32) on any vector supported on an equal-label weight.
private theorem blockPhi_mul_support (r : ℕ) (hr : r + 1 < n) (i : Seq ν)
    (he : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, hr⟩) {z : D.Block} (hz : D.e i * z = z) :
    D.blockPhi r hr * z =
      D.ψ r * (D.evalY (1 + X ⟨r + 1, hr⟩ - X ⟨r, by omega⟩) * z) := by
  rw [← qSeries_of_eq k _ _ _ _ he, D.ψ_mul_support r hr i (D.e_mul_evalY i _ hz)]
  rw [mul_assoc, ← mul_assoc (D.evalY _), ← map_mul, qInvSeries,
    MvPowerSeries.inv_mul_cancel _ (qSeries_ne k _ _ _ _), map_one, one_mul]

-- In either orientation the middle slide contributes -1. Sliding the other
-- normalizer through the repeated crossing gives -1 again, since ψ² e(i) = 0.
private theorem phi_word_eq (r s : ℕ) (hr : r + 1 < n) (hs : s + 1 < n)
    (i : Seq ν) (w : S) :
    let x : Fin n := ⟨r, by omega⟩
    let y : Fin n := ⟨r + 1, hr⟩
    let z : Fin n := ⟨s, by omega⟩
    let t : Fin n := ⟨s + 1, hs⟩
    let u : S := 1 + X y - X x
    let v : S := 1 + X t - X z
    i.lbl x = i.lbl y → i.lbl z = i.lbl t →
    swapSeriesAt z t u = w → swapSeriesAt x y (w * v) = w * v →
    dividedDifferenceAt z t (by simp [z, t, Fin.ext_iff]) u = -1 →
    dividedDifferenceAt x y (by simp [x, y, Fin.ext_iff]) v = -1 →
    D.blockPhi r hr * D.blockPhi s hs * D.blockPhi r hr * D.e i =
      D.ψ r * D.ψ s * D.ψ r * D.e i * D.evalY (w * v * u) + D.blockPhi r hr * D.e i := by
  intro x y z t u v h1 h2 hu hv du dv
  have he := D.e_mul_e_self i
  have hψ := D.e_mul_ψ_support r i (D.e_mul_evalY i u he)
  rw [KLRAlgebra.sadj_smul_eq_self hr h1] at hψ
  have hχ := D.e_mul_ψ_support s i (D.e_mul_evalY i v hψ)
  rw [KLRAlgebra.sadj_smul_eq_self hs h2] at hχ
  have hsq := D.ψ_sq r hr i
  dsimp only at hsq
  rw [ite_eq_left h1, sq] at hsq
  have hz (g : S) : D.ψ r * (D.ψ r * D.evalY g * (D.evalY u * D.e i)) = 0 := by
    rw [mul_assoc (D.ψ r) (D.evalY g), ← mul_assoc (D.evalY g), ← map_mul, D.evalY_e]
    simp only [← mul_assoc, hsq, zero_mul]
  have hn (z : D.Block) : D.evalY (-1) * z = -z := by
    rw [map_neg, map_one]
    exact neg_one_mul z
  have hm (z : D.Block) : D.ψ r * -z = -(D.ψ r * z) := mul_neg (D.ψ r) z
  have hnn (z : D.Block) : - -z = z := neg_neg z
  have hc : D.ψ r * (D.evalY v * (D.ψ r * (D.evalY u * D.e i))) =
      -(D.ψ r * (D.evalY u * D.e i)) := by
    rw [← mul_assoc (D.evalY v), D.push_eq r hr v i (D.e_mul_evalY i u he) h1, dv,
      hn, mul_add, hz, zero_add, hm]
  rw [mul_assoc, mul_assoc, D.blockPhi_mul_support r hr i h1 he,
    D.blockPhi_mul_support s hs i h2 hψ, D.blockPhi_mul_support r hr i h1 hχ,
    ← mul_assoc (D.evalY u), D.push_eq s hs u i (D.e_mul_evalY i v hψ) h2,
    hu, du, hn, mul_add, hm, hc, hnn,
    mul_assoc (D.ψ s), ← mul_assoc (D.evalY w), ← map_mul, ← mul_assoc (D.evalY _),
    D.push_eq r hr (w * v) i (D.e_mul_evalY i u he) h1,
    dividedDifferenceAt_eq_zero_of_swap _ _ _ hv, hv, map_zero, zero_mul, add_zero,
    mul_assoc _ (D.e i) (D.evalY _), ← D.evalY_e (w * v * u) i]
  simp only [map_mul, mul_assoc]
  rfl

end Equal

section Words

variable (r : ℕ) (hr : r + 2 < ν.card) (i : Seq ν)

/-- The word `ψ_r ψ_{r+1} ψ_r e(i)` when the pairs `(i_r, i_{r+1})` and `(i_r, i_{r+2})`
have distinct labels. Push the normalizing series to the right by BK09 (2.6). -/
theorem wordA_of_ne (h12 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, by omega⟩)
    (h13 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩) :
    D.ψ r * D.ψ (r + 1) * D.ψ r * D.e i =
      D.blockPhi r (by omega) * (D.blockPhi (r + 1) hr * (D.blockPhi r (by omega) *
        (D.evalY (qInvSeries k (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1, by omega⟩
            (i.lbl ⟨r, by omega⟩) (i.lbl ⟨r + 1, by omega⟩) *
          qInvSeries k (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
            (i.lbl ⟨r, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩) *
          qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
            (i.lbl ⟨r + 1, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩)) * D.e i))) := by
  have hy := D.e_mul_e_self i
  have hx1 : D.e (sadj ν.card r • i) * (D.ψ r * D.e i) = D.ψ r * D.e i :=
    D.e_mul_ψ_support r i hy
  have hx2 := D.e_mul_ψ_support (r + 1) _ hx1
  have hne : (sadj ν.card r • i).lbl ⟨r + 1, by omega⟩ ≠
      (sadj ν.card r • i).lbl ⟨r + 1 + 1, hr⟩ := by
    rw [lbl_j_b r hr, lbl_j_c r hr]; exact h13
  have inner (G : MvPowerSeries (Fin ν.card) k) (x : D.Block) (hx : D.e i * x = x) :
      D.evalY G * (D.ψ r * x) =
        D.ψ r * (D.evalY (swapSeriesAt (k := k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩ G) * x) := by
    rw [← mul_assoc, D.push_ne r (by omega) G i hx h12, mul_assoc]
  have key (F : MvPowerSeries (Fin ν.card) k) :
      D.evalY F * (D.ψ (r + 1) * (D.ψ r * D.e i)) =
        D.ψ (r + 1) * (D.ψ r * (D.evalY (swapSeriesAt (k := k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩
          (swapSeriesAt (k := k) ⟨r + 1, by omega⟩ ⟨r + 1 + 1, hr⟩ F)) * D.e i)) := by
    rw [← mul_assoc, D.push_ne (r + 1) hr F _ hx1 hne, mul_assoc, inner _ _ hy]
  rw [mul_assoc, mul_assoc, D.ψ_mul_support r (by omega) _ hx2, lbl_l_a r hr, lbl_l_b r hr,
    mul_assoc (D.blockPhi r _), key]
  have hz (G : MvPowerSeries (Fin ν.card) k) :
      D.e (sadj ν.card r • i) * (D.ψ r * (D.evalY G * D.e i)) =
      D.ψ r * (D.evalY G * D.e i) := D.e_mul_ψ_support r i (D.e_mul_evalY i G hy)
  rw [D.ψ_mul_support (r + 1) hr _ (hz _), lbl_j_b r hr, lbl_j_c r hr,
    mul_assoc (D.blockPhi (r + 1) hr),
    inner _ _ (D.e_mul_evalY i _ hy),
    D.ψ_mul_support r (by omega) i (D.e_mul_evalY i _ (D.e_mul_evalY i _ hy))]
  simp only [swapSeries_qInvSeries, sadj_r_a r hr, sadj_r_b r hr, sadj_r_c r hr, sadj_s_a r hr,
    sadj_s_b r hr, map_mul, mul_assoc]

/-- The word `ψ_{r+1} ψ_r ψ_{r+1} e(i)` when the pairs `(i_r, i_{r+2})` and `(i_{r+1}, i_{r+2})`
have distinct labels, by BK09 (2.6). -/
theorem wordB_of_ne (h13 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩)
    (h23 : i.lbl ⟨r + 1, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩) :
    D.ψ (r + 1) * D.ψ r * D.ψ (r + 1) * D.e i =
      D.blockPhi (r + 1) hr * (D.blockPhi r (by omega) * (D.blockPhi (r + 1) hr *
        (D.evalY (qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
            (i.lbl ⟨r + 1, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩) *
          qInvSeries k (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
            (i.lbl ⟨r, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩) *
          qInvSeries k (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1, by omega⟩
            (i.lbl ⟨r, by omega⟩) (i.lbl ⟨r + 1, by omega⟩)) * D.e i))) := by
  have hy := D.e_mul_e_self i
  have hx1 : D.e (sadj ν.card (r + 1) • i) * (D.ψ (r + 1) * D.e i) = D.ψ (r + 1) * D.e i :=
    D.e_mul_ψ_support (r + 1) i hy
  have hx2 := D.e_mul_ψ_support r _ hx1
  have hne : (sadj ν.card (r + 1) • i).lbl ⟨r, by omega⟩ ≠
      (sadj ν.card (r + 1) • i).lbl ⟨r + 1, by omega⟩ := by
    rw [lbl_j'_a r hr, lbl_j'_b r hr]; exact h13
  have inner (G : MvPowerSeries (Fin ν.card) k) (x : D.Block) (hx : D.e i * x = x) :
      D.evalY G * (D.ψ (r + 1) * x) =
        D.ψ (r + 1) * (D.evalY (swapSeriesAt (k := k) ⟨r + 1, by omega⟩ ⟨r + 1 + 1, hr⟩ G) * x) := by
    rw [← mul_assoc, D.push_ne (r + 1) hr G i hx h23, mul_assoc]
  have key (F : MvPowerSeries (Fin ν.card) k) :
      D.evalY F * (D.ψ r * (D.ψ (r + 1) * D.e i)) =
        D.ψ r * (D.ψ (r + 1) * (D.evalY (swapSeriesAt (k := k) ⟨r + 1, by omega⟩ ⟨r + 1 + 1, hr⟩
          (swapSeriesAt (k := k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩ F)) * D.e i)) := by
    rw [← mul_assoc, D.push_ne r (by omega) F _ hx1 hne, mul_assoc, inner _ _ hy]
  rw [mul_assoc, mul_assoc, D.ψ_mul_support (r + 1) hr _ hx2, lbl_l'_b r hr, lbl_l'_c r hr,
    mul_assoc (D.blockPhi (r + 1) hr), key]
  have hz (G : MvPowerSeries (Fin ν.card) k) :
      D.e (sadj ν.card (r + 1) • i) * (D.ψ (r + 1) * (D.evalY G * D.e i)) =
      D.ψ (r + 1) * (D.evalY G * D.e i) := D.e_mul_ψ_support (r + 1) i (D.e_mul_evalY i G hy)
  rw [D.ψ_mul_support r (by omega) _ (hz _), lbl_j'_a r hr, lbl_j'_b r hr,
    mul_assoc (D.blockPhi r _),
    inner _ _ (D.e_mul_evalY i _ hy),
    D.ψ_mul_support (r + 1) hr i (D.e_mul_evalY i _ (D.e_mul_evalY i _ hy))]
  simp only [swapSeries_qInvSeries, sadj_r_b r hr, sadj_r_c r hr, sadj_s_a r hr,
    sadj_s_b r hr, sadj_s_c r hr, map_mul, mul_assoc]

/-- BK09 (3.20) in the block, when the outside labels differ. -/
theorem blockPhi_braid_of_ne (h13 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩) :
    D.blockPhi r (by omega) * (D.blockPhi (r + 1) hr * (D.blockPhi r (by omega) * D.e i)) =
      D.blockPhi (r + 1) hr * (D.blockPhi r (by omega) * (D.blockPhi (r + 1) hr * D.e i)) := by
  apply Corner.ext
  have h := D.phi_braid_mul_weightIdem r hr i.val
  dsimp only at h
  rw [dite_eq_right h13] at h
  simp only [blockPhi_mul_val, val_e]
  simpa only [mul_assoc] using h

/-- Move the normalizer past the projector in BK09 Theorem 3.2, (1.15). -/
theorem braid_mul_evalY (P Q Y : D.Block) (hY : Y * D.e i = D.e i * Y) :
    P * (Q * (P * (Y * D.e i))) = (P * (Q * (P * D.e i))) * Y := by
  rw [hY]
  simp only [mul_assoc]

/-- BK09 (1.15), case 1, `i_r, i_{r+1}, i_{r+2}` pairwise distinct. -/
theorem braid_case1 (h12 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1, by omega⟩)
    (h13 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩)
    (h23 : i.lbl ⟨r + 1, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩) :
    (D.ψ r * D.ψ (r + 1) * D.ψ r - D.ψ (r + 1) * D.ψ r * D.ψ (r + 1)) * D.e i = 0 := by
  rw [sub_mul, D.wordA_of_ne r hr i h12 h13, D.wordB_of_ne r hr i h13 h23, sub_eq_zero,
    D.braid_mul_evalY i _ _ _ (D.evalY_e _ i), D.braid_mul_evalY i _ _ _ (D.evalY_e _ i)]
  have hG : ∀ a b c : MvPowerSeries (Fin ν.card) k, a * b * c = c * b * a := fun a b c => by ring
  rw [hG, D.blockPhi_braid_of_ne r hr i h13]

/-- The correction terms of BK09 (1.15), case 2, cancel since `∂₁ f = 0` for `s₁`-symmetric `f`. -/
theorem corr_zero (x y : Fin (m + 2)) :
    dividedDifferenceAt (k := k) (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1, by omega⟩
        (by simp [Fin.ext_iff]) (qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card)
          ⟨r + 1 + 1, hr⟩ x y) *
        qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩ x y +
      qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩ x y *
        dividedDifferenceAt (k := k) (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1, by omega⟩
          (by simp [Fin.ext_iff]) (qInvSeries k (⟨r, by omega⟩ : Fin ν.card)
            ⟨r + 1 + 1, hr⟩ x y) = 0 := by
  have e1 := swapSeries_qInvSeries (k := k) r (by omega) (⟨r + 1, by omega⟩ : Fin ν.card)
    ⟨r + 1 + 1, hr⟩ x y
  have e2 := swapSeries_qInvSeries (k := k) r (by omega) (⟨r, by omega⟩ : Fin ν.card)
    ⟨r + 1 + 1, hr⟩ x y
  rw [sadj_r_b r hr, sadj_r_c r hr] at e1
  rw [sadj_r_a r hr, sadj_r_c r hr] at e2
  have hz := dividedDifferenceAt_eq_zero_of_swap (k := k) (⟨r, by omega⟩ : Fin ν.card)
    ⟨r + 1, by omega⟩ (by simp [Fin.ext_iff]) (f := qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card)
          ⟨r + 1 + 1, hr⟩ x y + qInvSeries k (⟨r, by omega⟩ : Fin ν.card)
            ⟨r + 1 + 1, hr⟩ x y) (by rw [map_add, e1, e2]; exact add_comm _ _)
  rw [map_add] at hz
  linear_combination (qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card)
          ⟨r + 1 + 1, hr⟩ x y) * hz

/-- The word `ψ_r ψ_{r+1} ψ_r e(i)` for `i_r = i_{r+1} ≠ i_{r+2}`. The correction of BK09 (2.6)
cancels (BK09 Theorem 3.2, (1.15), case 2). -/
theorem wordA_of_eq (h12 : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, by omega⟩)
    (h13 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩) :
    D.ψ r * D.ψ (r + 1) * D.ψ r * D.e i =
      D.blockPhi r (by omega) * (D.blockPhi (r + 1) hr * (D.blockPhi r (by omega) *
        (D.evalY (qInvSeries k (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1, by omega⟩
            (i.lbl ⟨r, by omega⟩) (i.lbl ⟨r + 1, by omega⟩) *
          qInvSeries k (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
            (i.lbl ⟨r, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩) *
          qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
            (i.lbl ⟨r + 1, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩)) * D.e i))) := by
  have hy := D.e_mul_e_self i
  have hx1 : D.e (sadj ν.card r • i) * (D.ψ r * D.e i) = D.ψ r * D.e i :=
    D.e_mul_ψ_support r i hy
  have hx2 := D.e_mul_ψ_support (r + 1) _ hx1
  have hne : (sadj ν.card r • i).lbl ⟨r + 1, by omega⟩ ≠
      (sadj ν.card r • i).lbl ⟨r + 1 + 1, hr⟩ := by
    rw [lbl_j_b r hr, lbl_j_c r hr]; exact h13
  have inner (G : MvPowerSeries (Fin ν.card) k) (x : D.Block) (hx : D.e i * x = x) :
      D.evalY G * (D.ψ r * x) =
        D.ψ r * (D.evalY (swapSeriesAt (k := k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩ G) * x) +
          D.evalY (dividedDifferenceAt (k := k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩
            (by simp [Fin.ext_iff]) G) * x := by
    rw [← mul_assoc, D.push_eq r (by omega) G i hx h12]
    simp only [mul_assoc]
  have key (F : MvPowerSeries (Fin ν.card) k) :
      D.evalY F * (D.ψ (r + 1) * (D.ψ r * D.e i)) =
        D.ψ (r + 1) * (D.ψ r * (D.evalY (swapSeriesAt (k := k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩
          (swapSeriesAt (k := k) ⟨r + 1, by omega⟩ ⟨r + 1 + 1, hr⟩ F)) * D.e i)) +
        D.ψ (r + 1) * (D.evalY (dividedDifferenceAt (k := k) ⟨r, by omega⟩ ⟨r + 1, by omega⟩
            (by simp [Fin.ext_iff]) (swapSeriesAt (k := k) ⟨r + 1, by omega⟩ ⟨r + 1 + 1, hr⟩ F)) *
          D.e i) := by
    rw [← mul_assoc, D.push_ne (r + 1) hr F _ hx1 hne, mul_assoc, inner _ _ hy, mul_add]
  have hz (G : MvPowerSeries (Fin ν.card) k) :
      D.e (sadj ν.card r • i) * (D.ψ r * (D.evalY G * D.e i)) =
      D.ψ r * (D.evalY G * D.e i) := D.e_mul_ψ_support r i (D.e_mul_evalY i G hy)
  rw [mul_assoc, mul_assoc, D.ψ_mul_support r (by omega) _ hx2, lbl_l_a r hr, lbl_l_b r hr,
    mul_assoc (D.blockPhi r _), key, mul_add]
  rw [D.ψ_mul_support (r + 1) hr _ (hz _), lbl_j_b r hr, lbl_j_c r hr,
    mul_assoc (D.blockPhi (r + 1) hr),
    inner _ _ (D.e_mul_evalY i _ hy),
    D.ψ_mul_support r (by omega) i (D.e_mul_evalY i _ (D.e_mul_evalY i _ hy)),
    D.ψ_mul_support (r + 1) hr i (D.e_mul_evalY i _ hy)]
  simp only [swapSeries_qInvSeries, sadj_r_a r hr, sadj_r_b r hr, sadj_r_c r hr, sadj_s_a r hr,
    sadj_s_b r hr, map_mul, mul_assoc]
  have hc : D.evalY (dividedDifferenceAt (k := k) (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1, by omega⟩
        (by simp [Fin.ext_iff]) (qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
          (i.lbl ⟨r, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩))) *
        (D.evalY (qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
          (i.lbl ⟨r + 1, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩)) * D.e i) +
      D.evalY (qInvSeries k (⟨r + 1, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
          (i.lbl ⟨r + 1, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩)) *
        (D.evalY (dividedDifferenceAt (k := k) (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1, by omega⟩
          (by simp [Fin.ext_iff]) (qInvSeries k (⟨r, by omega⟩ : Fin ν.card) ⟨r + 1 + 1, hr⟩
            (i.lbl ⟨r + 1, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩))) * D.e i) = 0 := by
    rw [h12]
    have h0 := corr_zero (k := k) r hr (i.lbl ⟨r + 1, by omega⟩) (i.lbl ⟨r + 1 + 1, hr⟩)
    have h1 := congrArg (fun s => D.evalY s * D.e i) h0
    simp only [map_add, map_mul, add_mul, mul_assoc, map_zero, zero_mul] at h1
    exact h1
  rw [mul_add (D.blockPhi (r + 1) hr), mul_add (D.blockPhi r _), add_assoc, ← mul_add,
    ← mul_add, ← mul_add, hc, mul_zero, add_zero]

/-- BK09 (1.15), case 2, `i_r = i_{r+1} ≠ i_{r+2}`. -/
theorem braid_case2 (h12 : i.lbl ⟨r, by omega⟩ = i.lbl ⟨r + 1, by omega⟩)
    (h13 : i.lbl ⟨r, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩) :
    (D.ψ r * D.ψ (r + 1) * D.ψ r - D.ψ (r + 1) * D.ψ r * D.ψ (r + 1)) * D.e i = 0 := by
  have h23 : i.lbl ⟨r + 1, by omega⟩ ≠ i.lbl ⟨r + 1 + 1, hr⟩ := fun h => h13 (h12.trans h)
  rw [sub_mul, D.wordA_of_eq r hr i h12 h13, D.wordB_of_ne r hr i h13 h23, sub_eq_zero,
    D.braid_mul_evalY i _ _ _ (D.evalY_e _ i), D.braid_mul_evalY i _ _ _ (D.evalY_e _ i)]
  have hG : ∀ a b c : MvPowerSeries (Fin ν.card) k, a * b * c = c * b * a := fun a b c => by ring
  rw [hG, D.blockPhi_braid_of_ne r hr i h13]

local notation "n" => Multiset.card ν
local notation "a" => (Fin.mk r (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hr)) : Fin n)
local notation "b" => (Fin.mk (r + 1) (Nat.lt_of_succ_lt hr) : Fin n)
local notation "c" => (Fin.mk (r + 1 + 1) hr : Fin n)
local notation "P₁" => D.blockPhi r (Nat.lt_of_succ_lt hr)
local notation "P₂" => D.blockPhi (r + 1) hr
local notation "ψ₁" => D.ψ r
local notation "ψ₂" => D.ψ (r + 1)
local notation "E" => D.e i

/-- BK09 Theorem 3.2, (1.15), case 3. Combine the two inverse normalizers
before the last application of (2.6). Their product is symmetric in positions
`r + 1` and `r + 2`, so its divided difference vanishes. -/
theorem wordB_of_eq (h13 : i.lbl a ≠ i.lbl c) (h23 : i.lbl b = i.lbl c) :
    ψ₂ * ψ₁ * ψ₂ * E =
      P₂ * (P₁ * (P₂ * (D.evalY (qInvSeries k b c (i.lbl b) (i.lbl c) *
        qInvSeries k a c (i.lbl a) (i.lbl c) *
        qInvSeries k a b (i.lbl a) (i.lbl b)) * E))) := by
  have he := D.e_mul_e_self i
  have hψ := D.e_mul_ψ_support (r + 1) i he
  rw [KLRAlgebra.sadj_smul_eq_self hr h23] at hψ
  have h12 : i.lbl a ≠ i.lbl b := fun h => h13 (h.trans h23)
  let u := qInvSeries k a b (i.lbl a) (i.lbl b)
  let v := qInvSeries k a c (i.lbl a) (i.lbl c)
  have hs : swapSeriesAt b c (u * v) = u * v := by
    unfold u v
    rw [map_mul, swapSeries_qInvSeries, swapSeries_qInvSeries, sadj_s_a r hr,
      sadj_s_b r hr, sadj_s_c r hr, h23, mul_comm]
  have hslide : D.evalY (u * v) * ψ₂ * E = ψ₂ * D.evalY (u * v) * E := by
    rw [D.push_eq (r + 1) hr _ i he h23, dividedDifferenceAt_eq_zero_of_swap _ _ _ hs,
      hs, map_zero, zero_mul, add_zero]
  have hsup := D.e_mul_ψ_support r i hψ
  rw [mul_assoc, mul_assoc, D.ψ_mul_support (r + 1) hr _ hsup, lbl_j_b r hr, lbl_j_c r hr,
    mul_assoc P₂, ← mul_assoc (D.evalY _), D.push_ne r (by omega) _ i hψ h12,
    swapSeries_qInvSeries, sadj_r_b r hr, sadj_r_c r hr]
  have hv : E * (D.evalY v * (ψ₂ * E)) = D.evalY v * (ψ₂ * E) := D.e_mul_evalY i v hψ
  rw [mul_assoc ψ₁, D.ψ_mul_support r (by omega) i hv, mul_assoc P₁, ← mul_assoc (D.evalY _),
    ← map_mul, ← mul_assoc (D.evalY _), hslide, mul_assoc ψ₂,
    D.ψ_mul_support (r + 1) hr i (D.e_mul_evalY i _ he)]
  rw [mul_comm u v]
  simp only [u, v, map_mul, mul_assoc]

/-- BK09 Theorem 3.2, (1.15), case 3, with `i_r ≠ i_{r+1} = i_{r+2}`. -/
theorem braid_case3 (h13 : i.lbl a ≠ i.lbl c) (h23 : i.lbl b = i.lbl c) :
    (ψ₁ * ψ₂ * ψ₁ - ψ₂ * ψ₁ * ψ₂) * E = 0 := by
  have h12 : i.lbl a ≠ i.lbl b := fun h => h13 (h.trans h23)
  rw [sub_mul, D.wordA_of_ne r hr i h12 h13, D.wordB_of_eq r hr i h13 h23, sub_eq_zero,
    D.braid_mul_evalY i _ _ _ (D.evalY_e _ i), D.braid_mul_evalY i _ _ _ (D.evalY_e _ i),
    D.blockPhi_braid_of_ne r hr i h13]
  congr 2
  ac_rfl

include hr

local notation "S" => MvPowerSeries (Fin n) k

/-- BK09 Theorem 3.2, (1.15), case 5. For three equal labels the two
linear terms of (3.20) cancel the corrections to the two words. -/
theorem braid_case5 (h12 : i.lbl a = i.lbl b) (h23 : i.lbl b = i.lbl c) :
    (ψ₁ * ψ₂ * ψ₁ - ψ₂ * ψ₁ * ψ₂) * E = 0 := by
  let u : S := 1 + X b - X a
  let v : S := 1 + X c - X b
  let w : S := 1 + X c - X a
  have hr' : r + 1 < n := by omega
  have su : swapSeriesAt b c u = w := by
    simp only [u, w, swapSeriesAt_eq_rename (r + 1) hr, map_sub, map_add, map_one, rename_X,
      sadj_s_a r hr, sadj_s_b r hr]
  have sv : swapSeriesAt a b v = w := by
    simp only [v, w, swapSeriesAt_eq_rename r hr', map_sub, map_add, map_one, rename_X,
      sadj_r_c r hr, sadj_r_b r hr]
  have sw₁ : swapSeriesAt a b w = v := by
    simp only [v, w, swapSeriesAt_eq_rename r hr', map_sub, map_add, map_one, rename_X,
      sadj_r_c r hr, sadj_r_a r hr]
  have sw₂ : swapSeriesAt b c w = u := by
    simp only [u, w, swapSeriesAt_eq_rename (r + 1) hr, map_sub, map_add, map_one, rename_X,
      sadj_s_a r hr, sadj_s_c r hr]
  have hac : a ≠ c := by simp [Fin.ext_iff]; omega
  have du : dividedDifferenceAt b c (by simp [Fin.ext_iff]) u = -1 := by
    rw [show u = 1 + X b - X a by rfl, map_sub, map_add,
      dividedDifferenceAt_eq_zero_of_swap _ _ _ (map_one _), dividedDifferenceAt_X_left,
      dividedDifferenceAt_X_of_ne _ _ _ (by simp [Fin.ext_iff]) hac, zero_add, sub_zero]
  have dv : dividedDifferenceAt a b (by simp [Fin.ext_iff]) v = -1 := by
    rw [show v = 1 + X c - X b by rfl, map_sub, map_add,
      dividedDifferenceAt_eq_zero_of_swap _ _ _ (map_one _), dividedDifferenceAt_X_right,
      dividedDifferenceAt_X_of_ne _ _ _ hac.symm (by simp [Fin.ext_iff]), zero_add, zero_sub]
  have hL := D.phi_word_eq r (r + 1) hr' hr i w h12 h23 su
    (by rw [map_mul, sw₁, sv, mul_comm]) du dv
  have hR := D.phi_word_eq (r + 1) r hr hr' i w h23 h12 sv
    (by rw [map_mul, sw₂, su, mul_comm]) dv du
  have hb : P₁ * P₂ * P₁ * E = P₂ * P₁ * P₂ * E + P₁ * E - P₂ * E := by
    have h := D.phi_braid_mul_weightIdem r hr i.val
    dsimp only at h
    rw [dite_eq_left (h12.trans h23), dite_eq_left h12, sub_mul, add_mul] at h
    apply Corner.ext
    simp only [mul_assoc, Corner.val_sub, Corner.val_add, blockPhi_mul_val, val_e]
    simpa only [mul_assoc] using h
  change P₁ * P₂ * P₁ * E = ψ₁ * ψ₂ * ψ₁ * E * D.evalY (w * v * u) + P₁ * E at hL
  change P₂ * P₁ * P₂ * E = ψ₂ * ψ₁ * ψ₂ * E * D.evalY (w * u * v) + P₂ * E at hR
  rw [hL, hR, mul_right_comm w u v, add_right_comm _ (P₂ * E), add_sub_cancel_right] at hb
  have unit (x y : Fin n) : IsUnit (1 + X y - X x : S) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    simp
  have hw := (((unit a c).mul (unit b c)).mul (unit a b)).map D.evalY
  rw [sub_mul, sub_eq_zero]
  exact hw.mul_right_cancel (add_right_cancel hb)

end Words

/-- BK09 Theorem 3.2, relation (1.15), in the conventions of `BKFamily.braid`. -/
theorem ψ_braid (r : ℕ) (hr : r + 2 < ν.card) (i : Seq ν) :
    let a : Fin ν.card := ⟨r, by omega⟩
    let b : Fin ν.card := ⟨r + 1, by omega⟩
    let c : Fin ν.card := ⟨r + 2, hr⟩
    (D.ψ r * D.ψ (r + 1) * D.ψ r - D.ψ (r + 1) * D.ψ r * D.ψ (r + 1)) * D.e i =
      (if i.lbl a = i.lbl c ∧ i.lbl a ≠ i.lbl b then
        BKFamily.braidCoeff (i.lbl a) (i.lbl b) (D.y a) (D.y b) (D.y c) else 0) * D.e i := by
  intro a b c
  split
  · next h => exact D.braid_case4 r hr i h.1 h.2
  · next h =>
    rw [zero_mul]
    by_cases h12 : i.lbl a = i.lbl b
    · by_cases h23 : i.lbl b = i.lbl c
      · exact D.braid_case5 r hr i h12 h23
      · exact D.braid_case2 r hr i h12 (fun e => h23 (h12.symm.trans e))
    · have h13 : i.lbl a ≠ i.lbl c := fun e => h ⟨e, h12⟩
      by_cases h23 : i.lbl b = i.lbl c
      · exact D.braid_case3 r hr i h13 h23
      · exact D.braid_case1 r hr i h12 h13 h23

end BrundanKleshchev.DegenerateData
