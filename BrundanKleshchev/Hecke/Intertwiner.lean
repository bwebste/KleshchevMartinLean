/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.Ratio
import Mathlib.Tactic.NoncommRing

/-!
# The intertwiner of the affine Hecke algebra

In a `k`-algebra `A` with elements `T, X, Y` (`Y = q⁻¹ T X T`, i.e. `T X T = q Y`, `X Y = Y X`) and
`T² = (q - 1) T + q`, the element
`Θ = T (1 - X Y⁻¹) + 1 - q = (1 - Y X⁻¹) T + (q - 1) Y X⁻¹`
satisfies `Θ Y = X Θ` (BK09 (4.12)) and `Θ² = (1 - q Y X⁻¹)(1 - q X Y⁻¹)` (BK09 (4.11)).
Here `X⁻¹`, `Y⁻¹` are given as elements `Xi`, `Yi` with the inverse relations.

For `HeckeData`, we identify this element with `theta` in BK09 (4.10) and prove the square
(4.11), the mixed relations (4.12) and the adjacent braid in (4.13).
The modified intertwiner `phi` of (4.9) uses a single sum over all weights, split by equality
of the two adjacent labels. We prove Lemma 4.1 through (4.19) with zero-based indices.
-/

namespace BrundanKleshchev.Hecke

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The intertwiner `Θ = (1 - Y X⁻¹) T + (q - 1) Y X⁻¹` (BK09 (4.10), rewritten using
`T X Y⁻¹ = Y X⁻¹ T - (q - 1) (1 + Y X⁻¹)`). -/
def intertwiner (q : k) (T Y Xi : A) : A := (1 - Y * Xi) * T + (q - 1) • (Y * Xi)

/-- BK09 (4.11) in terms of the mutually inverse ratios `W = Y X⁻¹` and `W' = X Y⁻¹`. -/
theorem sq_aux (q : k) {T W W' : A} (hT : T * T = (q - 1) • T + q • (1 : A))
    (hW : W * W' = 1) (hW' : W' * W = 1) (hTW : T * W = W' * T + (q - 1) • (1 + W)) :
    ((1 - W) * T + (q - 1) • W) * ((1 - W) * T + (q - 1) • W)
      = (1 - q • W) * (1 - q • W') := by
  have rTW : ∀ z, T * (W * z) = W' * (T * z) + (q - 1) • (z + W * z) := fun z => by
    rw [show T * (W * z) = (T * W) * z from (mul_assoc _ _ _).symm, hTW]
    simp only [add_mul, smul_mul_assoc, mul_assoc, one_mul]
  have rTT : ∀ z, T * (T * z) = (q - 1) • (T * z) + q • z := fun z => by
    rw [show T * (T * z) = (T * T) * z from (mul_assoc _ _ _).symm, hT]
    simp only [add_mul, smul_mul_assoc, one_mul]
  have rWW : ∀ z, W * (W' * z) = z := fun z => by
    rw [show W * (W' * z) = (W * W') * z from (mul_assoc _ _ _).symm, hW, one_mul]
  have rW'W : ∀ z, W' * (W * z) = z := fun z => by
    rw [show W' * (W * z) = (W' * W) * z from (mul_assoc _ _ _).symm, hW', one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, mul_one, one_mul, mul_assoc, rTW, hT, hTW, hW, rWW]
  module

variable {q : k} (hq : q ≠ 0) {T X Y Xi Yi : A}

section
variable (hT : T * T = (q - 1) • T + algebraMap k A q)
  (hTXT : T * X * T = algebraMap k A q * Y) (hXY : X * Y = Y * X) (hXXi : X * Xi = 1)
  (hXiX : Xi * X = 1) (hYYi : Y * Yi = 1) (hYiY : Yi * Y = 1)

include hq hT hTXT in
/-- The mixed relation for `T Y` following BK09 (4.5). -/
theorem rel_TY : T * Y = X * T + (q - 1) • Y := by
  have hT' : T * T = (q - 1) • T + q • (1 : A) := by
    rw [hT, Algebra.algebraMap_eq_smul_one]
  have hTXT' : T * (X * T) = q • Y := by
    rw [← mul_assoc, hTXT, Algebra.smul_def]
  apply smul_right_injective A hq
  have h : q • (T * Y) = (q - 1) • (q • Y) + q • (X * T) := by
    calc q • (T * Y) = T * (q • Y) := (mul_smul_comm q T Y).symm
      _ = T * (T * (X * T)) := by rw [hTXT']
      _ = (T * T) * (X * T) := (mul_assoc _ _ _).symm
      _ = (q - 1) • (q • Y) + q • (X * T) := by
        rw [hT', add_mul, smul_mul_assoc, hTXT', smul_mul_assoc, one_mul]
  show q • (T * Y) = q • (X * T + (q - 1) • Y)
  rw [h]
  module

include hq hT hTXT in
/-- The mixed relation for `Y T` following BK09 (4.5). -/
theorem rel_YT : Y * T = T * X + (q - 1) • Y := by
  have hT' : T * T = (q - 1) • T + q • (1 : A) := by
    rw [hT, Algebra.algebraMap_eq_smul_one]
  have hTXT' : T * X * T = q • Y := by
    rw [hTXT, Algebra.smul_def]
  apply smul_right_injective A hq
  have h : q • (Y * T) = (q - 1) • (q • Y) + q • (T * X) := by
    calc q • (Y * T) = (q • Y) * T := (smul_mul_assoc q Y T).symm
      _ = (T * X * T) * T := by rw [hTXT']
      _ = (T * X) * (T * T) := by simp only [mul_assoc]
      _ = (q - 1) • (q • Y) + q • (T * X) := by
        rw [hT', mul_add, mul_smul_comm, mul_smul_comm, mul_one, hTXT']
  show q • (Y * T) = q • (T * X + (q - 1) • Y)
  rw [h]
  module

include hq hT hTXT hXXi hYiY in
/-- The mixed relation for `T X⁻¹` following BK09 (4.5). -/
theorem rel_TXi : T * Xi = Yi * T + (q - 1) • Xi := by
  have h4 := rel_YT hq hT hTXT
  have hYi' : ∀ z, Yi * (Y * z) = z := fun z => by rw [← mul_assoc, hYiY, one_mul]
  calc T * Xi = Yi * (Y * T) * Xi := by rw [hYi']
    _ = Yi * (T * X + (q - 1) • Y) * Xi := by rw [h4]
    _ = Yi * T + (q - 1) • Xi := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hXXi, mul_one, hYi']

include hq hT hTXT hXXi hYiY in
/-- Moving `T` past the ratio `Y X⁻¹` of BK09 (4.8) using the relations after (4.5). -/
theorem rel_TW : T * (Y * Xi) = (X * Yi) * T + (q - 1) • (1 + Y * Xi) := by
  have h3 := rel_TY hq hT hTXT
  have h5 := rel_TXi hq hT hTXT hXXi hYiY
  calc T * (Y * Xi) = (T * Y) * Xi := (mul_assoc _ _ _).symm
    _ = (X * T + (q - 1) • Y) * Xi := by rw [h3]
    _ = X * (T * Xi) + (q - 1) • (Y * Xi) := by
      simp only [add_mul, smul_mul_assoc, mul_assoc]
    _ = X * (Yi * T + (q - 1) • Xi) + (q - 1) • (Y * Xi) := by rw [h5]
    _ = (X * Yi) * T + (q - 1) • (1 + Y * Xi) := by
      simp only [mul_add, mul_smul_comm, hXXi, mul_assoc, smul_add]
      abel

include hq hT hTXT hXY hXXi hXiX in
/-- BK09 (4.12). The intertwiner carries `Y` to `X` across the crossing. -/
theorem intertwiner_mul_Y :
    intertwiner q T Y Xi * Y = X * intertwiner q T Y Xi := by
  have h3 := rel_TY hq hT hTXT
  have hXW : X * (Y * Xi) = Y := by rw [← mul_assoc, hXY, mul_assoc, hXXi, mul_one]
  have hWX : (Y * Xi) * X = Y := by rw [mul_assoc, hXiX, mul_one]
  have e0 : X * (1 - Y * Xi) = (1 - Y * Xi) * X := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hXW, hWX]
  have e2 : X * ((1 - Y * Xi) * T) = (1 - Y * Xi) * (X * T) :=
    calc X * ((1 - Y * Xi) * T) = (X * (1 - Y * Xi)) * T := (mul_assoc _ _ _).symm
      _ = ((1 - Y * Xi) * X) * T := by rw [e0]
      _ = (1 - Y * Xi) * (X * T) := mul_assoc _ _ _
  have e3 : (1 - Y * Xi) * Y = Y - (Y * Xi) * Y := by rw [sub_mul, one_mul]
  unfold intertwiner
  rw [add_mul, mul_add, mul_assoc, h3, e2, mul_smul_comm, hXW, smul_mul_assoc, mul_add,
    mul_smul_comm, e3]
  module

include hq hT hTXT hXXi hYYi hXiX hYiY in
/-- BK09 (4.11). The square of the intertwiner factors into two Laurent polynomials. -/
theorem intertwiner_sq :
    intertwiner q T Y Xi * intertwiner q T Y Xi
      = (1 - q • (Y * Xi)) * (1 - q • (X * Yi)) := by
  have hT' : T * T = (q - 1) • T + q • (1 : A) := by
    rw [hT, Algebra.algebraMap_eq_smul_one]
  refine sq_aux q hT' ?_ ?_ (rel_TW hq hT hTXT hXXi hYiY)
  · rw [mul_assoc, ← mul_assoc Xi X Yi, hXiX, one_mul, hYYi]
  · rw [mul_assoc, ← mul_assoc Yi Y Xi, hYiY, one_mul, hXXi]

end

end BrundanKleshchev.Hecke

namespace BrundanKleshchev.HeckeData

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}
variable (D : HeckeData m k q A d)

/-- BK09 (4.10), with strand numbering starting at zero. -/
def theta (r : ℕ) : A := D.T r * (1 - D.XRatio r (r + 1)) + (1 - q) • (1 : A)

section Theta

variable (hq0 : q ≠ 0) (r : ℕ) (hr : r + 1 < d)

include hq0 hr in
/-- The inverse mixed relation after BK09 (4.5). -/
theorem T_mul_Xinv_succ :
    D.T r * D.Xinv (r + 1) = D.Xinv r * D.T r - (q - 1) • D.Xinv r := by
  have h := congrArg (fun z => D.Xinv r * z * D.Xinv (r + 1))
    (D.T_X_relations hq0 r hr).2
  rw [mul_assoc, mul_assoc (D.T _), D.X_mul_Xinv, mul_one, mul_add, add_mul, ← mul_assoc,
    D.Xinv_mul_X, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, D.X_mul_Xinv, mul_one] at h
  exact eq_sub_of_add_eq h.symm

include hq0 hr in
/-- Write BK09 (4.10) with the generator on the right, as used in the eigenvalue proof. -/
theorem theta_eq_intertwiner :
    D.theta r = Hecke.intertwiner q (D.T r) (D.X (r + 1)) (D.Xinv r) := by
  have hx := eq_sub_of_add_eq (D.T_X_relations hq0 r hr).1
  rw [theta, XRatio, mul_sub, mul_one, ← mul_assoc, hx, sub_mul, smul_mul_assoc,
    D.X_mul_Xinv, mul_assoc, D.T_mul_Xinv_succ hq0 r hr, mul_sub, mul_smul_comm,
    Hecke.intertwiner, sub_mul, one_mul, mul_assoc]
  module

include hq0 hr in
/-- BK09 (4.11). -/
theorem theta_sq :
    D.theta r ^ 2 = (1 - q • D.XRatio (r + 1) r) * (1 - q • D.XRatio r (r + 1)) := by
  rw [sq, D.theta_eq_intertwiner hq0 r hr]
  exact Hecke.intertwiner_sq hq0 (D.T_mul_self r hr) (D.T_X_T r hr)
    (D.X_mul_Xinv r) (D.Xinv_mul_X r) (D.X_mul_Xinv _) (D.Xinv_mul_X _)

include hq0 hr in
/-- BK09 (4.12) on the second strand. -/
theorem theta_mul_X_succ : D.theta r * D.X (r + 1) = D.X r * D.theta r := by
  rw [D.theta_eq_intertwiner hq0 r hr]
  exact Hecke.intertwiner_mul_Y hq0 (D.T_mul_self r hr) (D.T_X_T r hr)
    (D.X_comm _ _) (D.X_mul_Xinv _) (D.Xinv_mul_X _)

include hq0 hr in
/-- BK09 (4.12) on the first strand, by commutation with the sum. -/
theorem theta_mul_X : D.theta r * D.X r = D.X (r + 1) * D.theta r := by
  have h : Commute (D.theta r) (D.X r + D.X (r + 1)) :=
    ((D.T_commute_sum_prod hq0 r hr).1.mul_left ((Commute.one_left _).sub_left
      (D.commute_XRatio (Commute.add_left (D.X_comm _ _) (D.X_comm _ _))
        (Commute.add_left (D.X_comm _ _) (D.X_comm _ _))).symm)).add_left
          ((Commute.one_left _).smul_left _)
  have e := h.eq
  rw [mul_add, add_mul, D.theta_mul_X_succ hq0 r hr, add_comm] at e
  exact add_left_cancel e

include hq0 hr in
/-- BK09 (4.12) for the inverse. -/
theorem theta_mul_Xinv_succ : D.theta r * D.Xinv (r + 1) = D.Xinv r * D.theta r :=
  SemiconjBy.units_inv_right (x := D.XUnit (r + 1)) (y := D.XUnit r)
    (D.theta_mul_X_succ hq0 r hr)

include hr in
/-- BK09 (4.12) away from the crossing. -/
theorem theta_X_comm (t : ℕ) (ht : t < d) (h : t ≠ r) (h' : t ≠ r + 1) :
    D.theta r * D.X t = D.X t * D.theta r :=
  Commute.add_left (Commute.mul_left (D.T_X_comm r t hr ht h h')
    ((Commute.one_left _).sub_left (D.commute_XRatio (D.X_comm _ _) (D.X_comm _ _)).symm))
      ((Commute.one_left _).smul_left _)

/- Write a = 1 - X/Y, b = 1 - Y/Z and c = 1 - X/Z. Moving the three
factors to the right gives a symmetric expression up to the braid on S,T. -/
private theorem braid_expansion (q : k) (S T a b c : A)
    (hc : (1 - a) * b + a = c) (hc' : (1 - b) * a + b = c)
    (hcb : Commute c b) (hS : S * S = (q - 1) • S + algebraMap k A q)
    (ha : a * T = T * c + (1 - q) • (1 - a))
    (hb : b * S = S * c + (1 - q) • (1 - b))
    (hs : c * S = S * b - (1 - q) • (1 - b)) :
    (S * a + (1 - q) • (1 : A)) * (T * b + (1 - q) • (1 : A)) *
        (S * a + (1 - q) • (1 : A)) =
      S * T * S * (b * c * a) + (1 - q) • (S * T * (c * b) + T * S * (c * a) +
        q • (b * a)) + (1 - q) ^ 2 • ((S + T) * c) + (1 - q) ^ 3 • (1 : A) := by
  let p := 1 - q
  have h₁ : c * b * S = S * (b * c) := by
    rw [mul_assoc, hb, mul_add, ← mul_assoc, hs, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul, mul_one, one_mul, hcb.eq, sub_add_cancel, mul_assoc]
  have h₂ : (S * a + p • (1 : A)) * (T * b + p • (1 : A)) =
      S * T * (c * b) + p • (S * c + T * b) + p ^ 2 • (1 : A) := by
    rw [add_mul, mul_add, ← mul_assoc _ T b, mul_assoc S a T, ha, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_assoc S (1 - a), mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul, ← hc]
    simp only [p, mul_add, add_mul, mul_assoc, smul_add]
    module
  have h₃ : (S * T * (c * b) + p • (S * c + T * b) + p ^ 2 • (1 : A)) * S =
      S * T * S * (b * c) + p • (q • b + T * S * c) + p ^ 2 • (T * (1 - b)) := by
    rw [add_mul, add_mul, mul_assoc _ (c * b), h₁, smul_mul_assoc, add_mul,
      mul_assoc S c, hs, mul_sub, ← mul_assoc S S, hS, Algebra.algebraMap_eq_smul_one,
      mul_assoc T b, hb]
    simp only [p, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      mul_assoc, smul_add, smul_sub]
    module
  rw [h₂, mul_add, ← mul_assoc _ S a, h₃, mul_smul_comm, mul_one]
  have ht := congrArg (T * ·) hc'
  rw [mul_add] at ht
  rw [add_mul S T, ← ht]
  simp only [p, add_mul, mul_assoc, smul_mul_assoc, smul_add]
  module

include hq0 in
/-- BK09 (4.13) on three adjacent strands. -/
theorem theta_braid (h : r + 2 < d) :
    D.theta r * D.theta (r + 1) * D.theta r = D.theta (r + 1) * D.theta r * D.theta (r + 1) := by
  let a := 1 - D.XRatio r (r + 1)
  let b := 1 - D.XRatio (r + 1) (r + 2)
  let c := 1 - D.XRatio r (r + 2)
  have h₀ : r + 1 < d := by omega
  have hm (u v : Fin d) : 1 - D.XRatio u v ∈ D.laurent :=
    sub_mem (one_mem _) (D.XRatio_mem_laurent u v)
  have ma : a ∈ D.laurent := hm ⟨r, by omega⟩ ⟨_, h₀⟩
  have mb : b ∈ D.laurent := hm ⟨_, h₀⟩ ⟨_, h⟩
  have mc : c ∈ D.laurent := hm ⟨r, by omega⟩ ⟨_, h⟩
  have hab := D.laurent_commute ma mb
  have hca := D.laurent_commute mc ma
  have hcb := D.laurent_commute mc mb
  have hc : (1 - a) * b + a = c := by
    unfold a b c XRatio
    rw [sub_sub_cancel, mul_sub, mul_one, mul_assoc, ← mul_assoc (D.Xinv _),
      D.Xinv_mul_X, one_mul]
    abel
  have hc' : (1 - b) * a + b = c := by
    rw [← hc, sub_mul 1 b, sub_mul 1 a b, one_mul, one_mul, hab.eq]
    abel
  have hX := D.T_X_comm (r + 1) r h (by omega) (by omega) (by omega)
  have hi : D.T r * D.Xinv (r + 2) = D.Xinv (r + 2) * D.T r :=
    Commute.units_inv_right (u := D.XUnit (r + 2))
      (D.T_X_comm r _ h₀ h (by omega) (by omega))
  have ha : a * D.T (r + 1) = D.T (r + 1) * c + (1 - q) • (1 - a) := by
    unfold a c XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, ← mul_assoc (D.T _), hX,
      mul_assoc, mul_assoc, D.T_mul_Xinv_succ hq0 _ h, mul_sub, mul_smul_comm]
    module
  have ht : c * D.T (r + 1) = D.T (r + 1) * a - (1 - q) • (1 - a) := by
    have hi' := Hecke.rel_TXi hq0 (D.T_mul_self _ h) (D.T_X_T _ h)
      (D.X_mul_Xinv _) (D.Xinv_mul_X _)
    unfold a c XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, ← mul_assoc (D.T _), hX,
      mul_assoc, mul_assoc, hi', mul_add, mul_smul_comm]
    module
  have hb : b * D.T r = D.T r * c + (1 - q) • (1 - b) := by
    unfold b c XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, mul_assoc, ← hi, ← mul_assoc,
      ← (D.T_X_relations hq0 r h₀).1, add_mul, smul_mul_assoc, mul_assoc]
    module
  have hs : c * D.T r = D.T r * b - (1 - q) • (1 - b) := by
    unfold b c XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, mul_assoc, ← hi, ← mul_assoc,
      ← mul_assoc (D.T _), (D.T_X_relations hq0 r h₀).2, add_mul, smul_mul_assoc]
    module
  have he : b * c * a = a * c * b := by
    rw [← hcb.eq, mul_assoc, ← hab.eq, ← mul_assoc, hca.eq]
  unfold theta
  rw [braid_expansion q _ _ a b c hc hc' hcb (D.T_mul_self _ h₀) ha hb hs,
    braid_expansion q _ _ b a c hc' hc hca (D.T_mul_self _ h) hb ha ht,
    D.braid r h, he, hab.eq, add_comm (D.T r) (D.T (r + 1)), add_comm (_ * _ * (c * b))]

end Theta

variable (hq : IsPrimitiveRoot q (m + 2))

private noncomputable def correction (r s : Fin d) : A :=
  ∑ i : Fin d → Fin (m + 2),
    if h : i r = i s then D.weightIdem hq i else (1 - q) • D.ratioInv hq r s i h

private theorem correction_mem (r s : Fin d) :
    D.correction hq r s ∈ D.laurent := by
  apply Subalgebra.sum_mem
  intro i _
  split
  · exact D.weightIdem_mem_laurent hq i
  · exact D.laurent.smul_mem (D.ratioInv_mem hq _ _ _ _) _

private theorem correction_mul (r s : Fin d) (i : Fin d → Fin (m + 2)) :
    D.correction hq r s * D.weightIdem hq i =
      if h : i r = i s then D.weightIdem hq i else (1 - q) • D.ratioInv hq r s i h := by
  unfold correction
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · split
    · exact ((D.completeOrthogonalIdempotents hq).idem i).eq
    · rw [smul_mul_assoc, D.ratioInv_mul_weightIdem]
  · intro j _ hji
    have hj := (D.completeOrthogonalIdempotents hq).ortho hji
    split
    · exact hj
    · rename_i h
      rw [smul_mul_assoc, ← D.ratioInv_mul_weightIdem hq r s j h, mul_assoc, hj, mul_zero,
        smul_zero]
  · simp

variable (r : ℕ) (hr : r + 1 < d)

/-- BK09 (4.9). The modified intertwiner, summing over all weight blocks. -/
noncomputable def phi : A :=
  D.T r + D.correction hq ⟨r, by omega⟩ ⟨r + 1, hr⟩

/-- BK09 (4.9) on a weight with equal adjacent labels. -/
theorem phi_mul_weightIdem_of_eq (i : Fin d → Fin (m + 2))
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩) :
    D.phi hq r hr * D.weightIdem hq i = (D.T r + 1) * D.weightIdem hq i := by
  rw [phi, add_mul, D.correction_mul, dite_eq_left h, add_mul, one_mul]

/-- BK09 (4.9) on a weight with distinct adjacent labels, as in the proof of (4.14). -/
theorem phi_mul_weightIdem_of_ne (i : Fin d → Fin (m + 2))
    (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩) :
    D.phi hq r hr * D.weightIdem hq i =
      D.theta r * D.ratioInv hq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h := by
  rw [phi, add_mul, D.correction_mul, dite_eq_right h, theta, add_mul, smul_mul_assoc,
    one_mul, mul_assoc, D.one_sub_XRatio_mul_ratioInv hq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h]

/-- BK09 (4.15). -/
theorem phi_X_comm (t : ℕ) (ht : t < d) (h : t ≠ r) (h' : t ≠ r + 1) :
    D.phi hq r hr * D.X t = D.X t * D.phi hq r hr :=
  Commute.add_left (D.T_X_comm r t hr ht h h')
    (D.laurent_commute (D.correction_mem hq _ _) (D.X_mem_laurent ⟨t, ht⟩))

variable (i : Fin d → Fin (m + 2))

/-- BK09 (4.17). -/
theorem phi_mul_X_succ_mul_weightIdem :
    D.phi hq r hr * D.X (r + 1) * D.weightIdem hq i =
      if i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩ then
        (D.X r * D.phi hq r hr + q • D.X (r + 1) - D.X r) * D.weightIdem hq i
      else D.X r * D.phi hq r hr * D.weightIdem hq i := by
  let v : Fin d := ⟨r + 1, hr⟩
  have he : D.X (r + 1) * D.weightIdem hq i = D.weightIdem hq i * D.X (r + 1) :=
    D.commute_weightIdem hq i v
  rw [mul_assoc, he, ← mul_assoc]
  split
  · rename_i h
    rw [sub_mul, add_mul, mul_assoc (D.X r), D.phi_mul_weightIdem_of_eq hq r hr i h,
      mul_assoc, ← he, ← mul_assoc, add_mul, (D.T_X_relations (hq.ne_zero (by omega)) r hr).2]
    simp only [add_mul, mul_add, one_mul, smul_mul_assoc, mul_assoc]
    module
  · rename_i h
    have hc := D.laurent_commute (D.ratioInv_mem hq _ v i h) (D.X_mem_laurent v)
    rw [mul_assoc (D.X r), D.phi_mul_weightIdem_of_ne hq r hr i h, mul_assoc, hc.eq,
      ← mul_assoc, D.theta_mul_X_succ (hq.ne_zero (by omega)) r hr, mul_assoc]

/-- BK09 (4.18). -/
theorem X_succ_mul_phi_mul_weightIdem :
    D.X (r + 1) * D.phi hq r hr * D.weightIdem hq i =
      if i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩ then
        (D.phi hq r hr * D.X r + q • D.X (r + 1) - D.X r) * D.weightIdem hq i
      else D.phi hq r hr * D.X r * D.weightIdem hq i := by
  let u : Fin d := ⟨r, by omega⟩
  have he : D.X r * D.weightIdem hq i = D.weightIdem hq i * D.X r := D.commute_weightIdem hq i u
  rw [mul_assoc]
  split
  · rename_i h
    rw [sub_mul, add_mul, mul_assoc (D.phi hq r hr), he, ← mul_assoc (D.phi hq r hr),
      D.phi_mul_weightIdem_of_eq hq r hr i h, mul_assoc (D.T r + 1), ← he,
      ← mul_assoc (D.T r + 1), add_mul (D.T r) 1 (D.X r),
      eq_sub_of_add_eq (D.T_X_relations (hq.ne_zero (by omega)) r hr).1]
    simp only [add_mul, mul_add, sub_mul, one_mul, smul_mul_assoc, mul_assoc]
    module
  · rename_i h
    have hc := D.laurent_commute (D.ratioInv_mem hq u _ i h) (D.X_mem_laurent u)
    rw [mul_assoc (D.phi hq r hr), he, ← mul_assoc (D.phi hq r hr),
      D.phi_mul_weightIdem_of_ne hq r hr i h, mul_assoc (D.theta r), hc.eq,
      ← mul_assoc (D.theta r), D.theta_mul_X (hq.ne_zero (by omega)) r hr, mul_assoc]

open Polynomial in
/- On distinct labels (4.12) forces the diagonal component to vanish.
The two powers annihilating it are coprime. -/
private theorem theta_diagonal_zero (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩) :
    D.weightIdem hq i * D.theta r * D.weightIdem hq i = 0 := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  let a : k := q ^ (i u).val
  let b : k := q ^ (i v).val
  have hab : a ≠ b := fun H => h ((D.weightData hq).inj H)
  obtain ⟨p, hp⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero hq i u
  obtain ⟨n, hn⟩ := D.exists_pow_sub_mul_weightIdem_eq_zero hq i v
  have hx : SemiconjBy (D.weightIdem hq i * D.theta r) (D.X v) (D.X u) :=
    SemiconjBy.mul_left (D.commute_weightIdem hq i u).symm
      (D.theta_mul_X_succ (hq.ne_zero (by omega)) r hr)
  have hy := (hx.sub_right (Algebra.commute_algebraMap_right b _)).pow_right n
  obtain ⟨f, g, hfg⟩ := (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.mpr hab).isUnit).pow (m := p) (n := n)
  have hz := congrArg (aeval (D.X u)) hfg
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_one] at hz
  rw [← one_mul (D.weightIdem hq i * D.theta r * D.weightIdem hq i), ← hz, add_mul,
    mul_assoc, ← mul_assoc _ (D.weightIdem hq i * D.theta r), ← mul_assoc _ (D.weightIdem hq i),
    hp, zero_mul, zero_mul, mul_zero, zero_add, mul_assoc,
    ← mul_assoc _ (D.weightIdem hq i * D.theta r), ← hy.eq, mul_assoc _ _ (D.weightIdem hq i),
    hn, mul_zero, mul_zero]

private theorem phi_off_weight (j : Fin d → Fin (m + 2))
    (hj : j ≠ i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) :
    D.weightIdem hq j * D.phi hq r hr * D.weightIdem hq i = 0 := by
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
    rw [mul_assoc, D.phi_mul_weightIdem_of_ne hq r hr i h, ← mul_assoc,
      ← D.weightIdem_mul_ratioInv hq _ _ i h, ← mul_assoc,
      D.theta_diagonal_zero hq r hr i h, zero_mul]
  · rw [phi, mul_add, add_mul, D.weightIdem_mul_T_mul_weightIdem_eq_zero hq r hr i j hji hj,
      (D.laurent_commute (D.weightIdem_mem_laurent hq j) (D.correction_mem hq _ _)).eq, mul_assoc,
      (D.completeOrthogonalIdempotents hq).ortho hji, mul_zero, zero_add]

/-- BK09 (4.14). The modified intertwiner exchanges the two adjacent labels. -/
theorem phi_mul_weightIdem :
    D.phi hq r hr * D.weightIdem hq i =
      D.weightIdem hq (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) * D.phi hq r hr := by
  let σ := Equiv.swap (⟨r, by omega⟩ : Fin d) ⟨r + 1, hr⟩
  have he := (D.completeOrthogonalIdempotents hq).complete
  trans D.weightIdem hq (i ∘ σ) * D.phi hq r hr * D.weightIdem hq i
  · conv_lhs => rw [← one_mul (D.phi hq r hr * D.weightIdem hq i)]
    rw [← he, Finset.sum_mul, Finset.sum_eq_single (i ∘ σ), mul_assoc]
    · intro j _ hj
      rw [← mul_assoc]
      exact D.phi_off_weight hq r hr i j hj
    · simp
  · symm
    conv_lhs => rw [← mul_one (D.weightIdem hq (i ∘ σ) * D.phi hq r hr)]
    rw [← he, Finset.mul_sum, Finset.sum_eq_single i]
    · intro j _ hj
      apply D.phi_off_weight
      intro H
      apply hj
      funext t
      simpa [σ, Equiv.swap_apply_self] using (congrFun H (σ t)).symm
    · simp

/- An intertwining relation for two denominators passes to their corner inverses
when the map also intertwines the two projectors. -/
private theorem ratioInv_transport {u v w z : Fin d} {i j : Fin d → Fin (m + 2)} {a : A}
    (hi : i u ≠ i v) (hj : j w ≠ j z)
    (he : a * D.weightIdem hq i = D.weightIdem hq j * a)
    (ha : a * (1 - D.XRatio u v) = (1 - D.XRatio w z) * a) :
    D.ratioInv hq w z j hj * a = a * D.ratioInv hq u v i hi := by
  calc
    _ = D.ratioInv hq w z j hj * (a * D.weightIdem hq i) := by
      rw [he, ← mul_assoc, D.ratioInv_mul_weightIdem]
    _ = D.weightIdem hq j * a * D.ratioInv hq u v i hi := by
      rw [← D.one_sub_XRatio_mul_ratioInv hq u v i hi, ← mul_assoc a, ha,
        ← mul_assoc _ (_ * a), ← mul_assoc, D.ratioInv_mul_one_sub_XRatio]
    _ = _ := by rw [← he, mul_assoc, D.weightIdem_mul_ratioInv]

private theorem phi_correction_comm (u v : Fin d)
    (hu : u.val ≠ r) (hu' : u.val ≠ r + 1) (hv : v.val ≠ r) (hv' : v.val ≠ r + 1) :
    Commute (D.phi hq r hr) (D.correction hq u v) := by
  let σ := Equiv.swap (⟨r, by omega⟩ : Fin d) ⟨r + 1, hr⟩
  have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne
    (fun h => hu (congrArg Fin.val h)) (fun h => hu' (congrArg Fin.val h))
  have hσv : σ v = v := Equiv.swap_apply_of_ne_of_ne
    (fun h => hv (congrArg Fin.val h)) (fun h => hv' (congrArg Fin.val h))
  show D.phi hq r hr * D.correction hq u v = D.correction hq u v * D.phi hq r hr
  rw [← mul_one (D.phi hq r hr * D.correction hq u v),
    ← mul_one (D.correction hq u v * D.phi hq r hr),
    ← (D.completeOrthogonalIdempotents hq).complete, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ht : D.phi hq r hr * D.weightIdem hq j = D.weightIdem hq (j ∘ σ) * D.phi hq r hr :=
    D.phi_mul_weightIdem hq r hr j
  rw [mul_assoc (D.phi hq r hr)]
  by_cases h : j u = j v
  · have hj : (j ∘ σ) u = (j ∘ σ) v := by simp [hσu, hσv, h]
    rw [D.correction_mul, dite_eq_left h, ht, mul_assoc, ht, ← mul_assoc,
      D.correction_mul, dite_eq_left hj]
  · have hj : (j ∘ σ) u ≠ (j ∘ σ) v := by simpa [hσu, hσv] using h
    have hc := D.commute_XRatio (D.phi_X_comm hq r hr u u.isLt hu hu')
      (D.phi_X_comm hq r hr v v.isLt hv hv')
    rw [D.correction_mul, dite_eq_right h, mul_assoc, ht, ← mul_assoc, D.correction_mul,
      dite_eq_right hj, smul_mul_assoc, mul_smul_comm,
      D.ratioInv_transport hq h hj ht ((Commute.one_right _).sub_right hc).eq]

/-- BK09 (4.16). -/
theorem phi_comm (t : ℕ) (ht : t + 1 < d) (h : r + 1 < t ∨ t + 1 < r) :
    D.phi hq r hr * D.phi hq t ht = D.phi hq t ht * D.phi hq r hr := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  let w : Fin d := ⟨t, by omega⟩
  let z : Fin d := ⟨t + 1, ht⟩
  have hs : D.T r * D.T t = D.T t * D.T r := h.elim (fun a => D.T_comm r t a ht)
    (fun a => (D.T_comm t r a hr).symm)
  have h₁ := (D.phi_correction_comm hq r hr w z (by simp [w]; omega) (by simp [w]; omega)
    (by simp [z]; omega) (by simp [z]; omega)).eq
  have h₂ := (D.phi_correction_comm hq t ht u v (by simp [u]; omega) (by simp [u]; omega)
    (by simp [v]; omega) (by simp [v]; omega)).eq
  have h₃ := (D.laurent_commute (D.correction_mem hq u v) (D.correction_mem hq w z)).eq
  unfold phi at h₁ h₂ ⊢
  linear_combination (norm := noncomm_ring) hs + h₁ - h₂ - h₃

/-- BK09 (4.19) on distinct labels, in the ratio form in its proof. -/
theorem phi_sq_mul_weightIdem_of_ne (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩) :
    D.phi hq r hr ^ 2 * D.weightIdem hq i =
      (1 - q • D.XRatio (r + 1) r) * (1 - q • D.XRatio r (r + 1)) *
        D.ratioInv hq ⟨r + 1, hr⟩ ⟨r, by omega⟩ i (Ne.symm h) *
        D.ratioInv hq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  let j := i ∘ Equiv.swap u v
  let a := D.phi hq r hr * D.weightIdem hq i
  have hj : j u ≠ j v := by simpa [j] using Ne.symm h
  have ht : D.phi hq r hr * D.weightIdem hq i = D.weightIdem hq j * D.phi hq r hr :=
    D.phi_mul_weightIdem hq r hr i
  have he : a * D.weightIdem hq i = D.weightIdem hq j * a := by
    unfold a
    rw [← mul_assoc, ← ht]
  have ha : a * (1 - D.XRatio v u) = (1 - D.XRatio u v) * a := by
    have hq0 := hq.ne_zero (by omega)
    have hθ : SemiconjBy (D.theta r) (D.XRatio v u) (D.XRatio u v) :=
      SemiconjBy.mul_right (D.theta_mul_X_succ hq0 r hr)
        (SemiconjBy.units_inv_right (x := D.XUnit r) (y := D.XUnit (r + 1))
          (D.theta_mul_X hq0 r hr))
    have hc := D.laurent_commute (D.ratioInv_mem hq u v i h) (D.XRatio_mem_laurent v u)
    unfold a
    rw [D.phi_mul_weightIdem_of_ne hq r hr i h]
    exact (SemiconjBy.one_right _).sub_right (hθ.mul_left hc)
  have hi := D.ratioInv_transport hq (Ne.symm h) hj he ha
  calc
    _ = D.phi hq r hr * D.weightIdem hq j * a := by
      rw [sq, mul_assoc, mul_assoc _ (D.weightIdem hq j), ← he]
      unfold a
      rw [mul_assoc (D.phi hq r hr) (D.weightIdem hq i),
        ((D.completeOrthogonalIdempotents hq).idem i).eq]
    _ = D.theta r * (a * D.ratioInv hq v u i (Ne.symm h)) := by
      rw [D.phi_mul_weightIdem_of_ne hq r hr j hj, mul_assoc, hi]
    _ = _ := by
      unfold a
      rw [D.phi_mul_weightIdem_of_ne hq r hr i h,
        (D.laurent_commute (D.ratioInv_mem hq v u i (Ne.symm h))
          (D.ratioInv_mem hq u v i h)).right_comm,
        ← D.theta_sq (hq.ne_zero (by omega)) r hr, sq]
      simp only [mul_assoc]
      rfl

/-- BK09 (4.19). The two fractions are written separately, each with the
weight projector already included in its denominator inverse. -/
theorem phi_sq_mul_weightIdem :
    D.phi hq r hr ^ 2 * D.weightIdem hq i =
      if h : i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩ then
        (1 + q) • (D.phi hq r hr * D.weightIdem hq i)
      else
        ((D.X (r + 1) - q • D.X r) *
          D.XDiffInv hq ⟨r + 1, hr⟩ ⟨r, by omega⟩ i (Ne.symm h)) *
        ((D.X r - q • D.X (r + 1)) * D.XDiffInv hq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h) := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  split
  · rename_i h
    let j := i ∘ Equiv.swap u v
    have hj : j u = j v := by simpa [j] using h.symm
    have ht : D.phi hq r hr * D.weightIdem hq i = D.weightIdem hq j * D.phi hq r hr :=
      D.phi_mul_weightIdem hq r hr i
    rw [sq, mul_assoc, ht, ← mul_assoc, D.phi_mul_weightIdem_of_eq hq r hr j hj, mul_assoc,
      ← ht, D.phi_mul_weightIdem_of_eq hq r hr i h, ← mul_assoc, add_mul, mul_add,
      D.T_mul_self r hr, Algebra.algebraMap_eq_smul_one]
    simp only [one_mul, mul_one, add_mul, smul_mul_assoc]
    module
  · rename_i h
    have hf : 1 - q • D.XRatio u v ∈ D.laurent :=
      sub_mem (one_mem _) (D.laurent.smul_mem (D.XRatio_mem_laurent u v) q)
    have hb : 1 - q • D.XRatio v u ∈ D.laurent :=
      sub_mem (one_mem _) (D.laurent.smul_mem (D.XRatio_mem_laurent v u) q)
    have hc := D.laurent_commute (D.ratioInv_mem hq u v i h)
      (mul_mem hb (D.ratioInv_mem hq v u i (Ne.symm h)))
    rw [D.phi_sq_mul_weightIdem_of_ne hq r hr i h, D.sub_smul_mul_XDiffInv hq v u i (Ne.symm h),
      D.sub_smul_mul_XDiffInv hq u v i h, mul_assoc (1 - q • D.XRatio u v), hc.eq,
      ← mul_assoc, ← mul_assoc, (D.laurent_commute hf hb).eq]

end BrundanKleshchev.HeckeData
