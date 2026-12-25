/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.Intertwiner

/-!
# The modified braid relation for Hecke intertwiners

BK09 (4.20), following the proof of (3.20) in `Degenerate/IntertwinerBraid.lean`.  In the
calculations, `S, T` are the generators `T_r, T_{r+1}`, `P, Q` the modified intertwiners
`Φ_r, Φ_{r+1}`, `a, b, c` the elements `1 - X_r X_{r+1}⁻¹`, `1 - X_{r+1} X_{r+2}⁻¹`,
`1 - X_r X_{r+2}⁻¹`, and `U, V, W` their inverses on the weight `E`.  Write `p = 1 - q`.
-/

namespace BrundanKleshchev.HeckeData

section Calculation

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] (q : k)
variable {P Q S T a b c E U V W : A}

private structure InvOn (E a U : A) : Prop where
  left : U * a = E
  right : a * U = E
  support : E * U = U
  support' : U * E = U

private theorem expand_one (hu : InvOn E a U) (h : (P - S) * (a * E) = (1 - q) • E) :
    P * E = S * E + (1 - q) • U := by
  have H := congrArg (· * U) h
  rw [mul_assoc, mul_assoc a, smul_mul_assoc, hu.support, hu.right, sub_mul] at H
  exact sub_eq_iff_eq_add'.mp H

private theorem expand_next {F : A} (hw : InvOn E c W) (hf : F * E = F)
    (hm : a * F = F * c) (h : (P - S) * (a * F) = (1 - q) • F) :
    P * F = S * F + (1 - q) • (F * W) := by
  have H := congrArg (· * W) h
  rw [hm, mul_assoc, mul_assoc F, hw.right, hf, smul_mul_assoc, sub_mul] at H
  exact sub_eq_iff_eq_add'.mp H

private theorem theta_next {F : A} (hw : InvOn E c W) (hf : F * E = F)
    (hm : a * F = F * c) (h : (P - S) * (a * F) = (1 - q) • F) :
    P * F = (S * a + (1 - q) • (1 : A)) * (F * W) := by
  rw [expand_next q hw hf hm h, add_mul, smul_mul_assoc, one_mul, mul_assoc S, ← mul_assoc a, hm,
    mul_assoc F, hw.right, hf]

private theorem move_diff {X F : A} (hm : b * X = X * c) (hf : c * F = F * c) :
    b * (X * F) = X * F * c := by
  rw [← mul_assoc, hm, mul_assoc, hf, mul_assoc]

/- Case 1. The three denominators transported to the right are b, c, a. -/
private theorem distinct_word (hv : InvOn E b V) (hw : InvOn E c W)
    (he : E * E = E) (hwb : Commute W b)
    (hp : P * E = (S * a + (1 - q) • (1 : A)) * U)
    (hb : b * (P * E) = P * E * c) (hc : c * (P * E) = P * E * b)
    (ht : a * (T * b + (1 - q) • (1 : A)) = (T * b + (1 - q) • (1 : A)) * c)
    (hQ : (Q - T) * (b * (P * E)) = (1 - q) • (P * E))
    (hp' : (P - S) * (a * (Q * (P * E))) = (1 - q) • (Q * (P * E))) :
    P * (Q * (P * E)) = (S * a + (1 - q) • (1 : A)) * (T * b + (1 - q) • (1 : A)) *
      (S * a + (1 - q) • (1 : A)) * (U * W * V) := by
  have h₁ : P * E * E = P * E := by rw [mul_assoc, he]
  have h₂ := theta_next q hw h₁ hb hQ
  have h₃ : Q * (P * E) * E = Q * (P * E) := by rw [mul_assoc, h₁]
  have h₄ : a * (Q * (P * E)) = Q * (P * E) * b := by
    rw [h₂, ← mul_assoc, ht, mul_assoc, ← mul_assoc c, hc, mul_assoc (P * E)]
    simp only [mul_assoc, hwb.eq]
  rw [theta_next q hv h₃ h₄ hp', h₂, hp]
  simp only [mul_assoc]

/- Cases 2 and 3. The equal pair is crossed by S. -/
private theorem inverse_slide (hv : InvOn E b V) (hw : InvOn E c W)
    (hs : E * (S * E) = S * E) (hb : b * S = S * c + (1 - q) • (1 - b))
    (hc : c * S = S * b - (1 - q) • (1 - b)) (hvw : Commute V W) :
    V * (S * E) = S * W - (1 - q) • (V * W - W) ∧
      W * (S * E) = S * V + (1 - q) • (V * W - W) ∧
      V * W * (S * E) = S * (V * W) := by
  have hs' {Y : A} (hy : E * Y = Y) : E * (S * Y) = S * Y := by
    rw [← hy, ← mul_assoc S, ← mul_assoc, hs]
  have h₁ : V * (S * E) = S * W - (1 - q) • (V * W - W) := by
    have H := congrArg (fun x => V * (x * W)) hb
    have e1 : V * (b * S * W) = S * W := by
      rw [show V * (b * S * W) = (V * b) * (S * W) by simp only [mul_assoc], hv.left,
        hs' hw.support]
    have e2 : V * ((S * c + (1 - q) • (1 - b)) * W) =
        V * (S * E) + (1 - q) • (V * W - W) := by
      have e3 : V * (b * W) = W := by rw [← mul_assoc, hv.left, hw.support]
      simp only [add_mul, smul_mul_assoc, mul_assoc, hw.right, mul_add, mul_smul_comm, sub_mul,
        one_mul, mul_sub, e3]
    rw [e1, e2] at H
    exact eq_sub_of_add_eq H.symm
  have h₂ : W * (S * E) = S * V + (1 - q) • (V * W - W) := by
    have H := congrArg (fun x => W * (x * V)) hc
    have e1 : W * (c * S * V) = S * V := by
      rw [show W * (c * S * V) = (W * c) * (S * V) by simp only [mul_assoc], hw.left,
        hs' hv.support]
    have e2 : W * ((S * b - (1 - q) • (1 - b)) * V) =
        W * (S * E) - (1 - q) • (W * V - W) := by
      simp only [sub_mul, smul_mul_assoc, mul_assoc, hv.right, mul_sub, mul_smul_comm, one_mul,
        hw.support']
    rw [e1, e2, ← hvw.eq] at H
    exact sub_eq_iff_eq_add.mp H.symm
  refine ⟨h₁, h₂, ?_⟩
  have h₃ := congrArg (· * V) h₁
  have e : V * (S * V) = V * (S * E) * V := by
    rw [mul_assoc, mul_assoc S, hv.support]
  have hVSV : V * (S * V) = S * (V * W) - (1 - q) • (V * (V * W) - V * W) := by
    rw [e, h₁]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
    rw [← hvw.eq]
  rw [mul_assoc, h₂, mul_add, hVSV]
  simp only [mul_sub, mul_smul_comm]
  module

private theorem equal_pair (hv : InvOn E b V) (hw : InvOn E c W) (he : E * E = E)
    (hs : E * (S * E) = S * E) (hb : b * S = S * c + (1 - q) • (1 - b))
    (hc : c * S = S * b - (1 - q) • (1 - b))
    (hvw : Commute V W) (hS : S * S = (q - 1) • S + q • (1 : A))
    (hT : T * T = (q - 1) • T + q • (1 : A)) (hst : S * T * S = T * S * T)
    (hp : P * E = (S + 1) * E) (hQ : (Q - T) * (b * E) = (1 - q) • E)
    (ha : a * (Q * E) = Q * E * c) (hp' : (P - S) * (a * (Q * E)) = (1 - q) • (Q * E))
    (hq' : Q * (P * (Q * E)) = (T + 1) * (P * (Q * E))) :
    P * (Q * (P * E)) = Q * (P * (Q * E)) := by
  obtain ⟨h₁, h₂, h₃⟩ := inverse_slide q hv hw hs hb hc hvw
  have h₀ := expand_one q hv hQ
  have h₄ : P * (Q * E) = S * T * E + (1 - q) • (S * V) + (1 - q) • (T * W) +
      (1 - q) ^ 2 • (V * W) := by
    rw [expand_next q hw (show Q * E * E = Q * E by rw [mul_assoc, he]) ha hp', h₀]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hw.support, smul_add,
      smul_smul]
    module
  have h₅ : P * (Q * E) * (S * E) = T * (P * (Q * E)) := by
    have t1 : S * T * E * (S * E) = S * T * S * E := by
      rw [mul_assoc (S * T), hs]; simp only [mul_assoc]
    have t2 : S * V * (S * E) = S * (S * W - (1 - q) • (V * W - W)) := by rw [mul_assoc S V, h₁]
    have t3 : T * W * (S * E) = T * (S * V + (1 - q) • (V * W - W)) := by rw [mul_assoc T W, h₂]
    have hSW : S * (S * W) = (q - 1) • (S * W) + q • W := by
      rw [← mul_assoc, hS, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    have hTW : T * (T * W) = (q - 1) • (T * W) + q • W := by
      rw [← mul_assoc, hT, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    have hstE : S * (T * (S * E)) = T * (S * (T * E)) := by
      simpa only [mul_assoc] using congrArg (· * E) hst
    rw [h₄]
    simp only [add_mul, smul_mul_assoc, t1, t2, t3, h₃]
    simp only [mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub, mul_assoc, hSW, hTW, hstE,
      smul_smul]
    module
  rw [mul_assoc P, mul_assoc Q, hs] at h₅
  rw [hp, hq', add_mul, one_mul, mul_add, mul_add, h₅, add_mul, one_mul]

/- Case 4. First expand the outside P across the middle T. The term
(P - S) P E is evaluated by the quadratic relation for P. -/
private theorem outer_equal_word (hu : InvOn E a U) (hv : InvOn E b V)
    (he : E * E = E) (hS : S * S = (q - 1) • S + q • (1 : A))
    (ha : a * T = T * c + (1 - q) • (1 - a))
    (hp : (P - S) * (a * E) = (1 - q) • E) (hc : c * (P * E) = P * E * b)
    (hq : Q * (P * E) = (T + 1) * (P * E))
    (hp' : (P - S) * (a * (Q * (P * E))) = (1 - q) • (Q * (P * E)))
    (hpp : (P - S) * (a * (P * E)) = (1 - q) • (P * E))
    (hsq : P ^ 2 * E = q • E + (1 - q) ^ 2 • (U - U ^ 2)) :
    P * (Q * (P * E)) =
      q • E + (1 - q) ^ 2 • (U - U ^ 2) + S * T * S * E + (1 - q) • (S * T * U + T * S * V) +
        (1 - q) ^ 2 • ((S + T) * (U * V)) + (1 - q) ^ 3 • (U * (U * V)) := by
  have h₁ := expand_one q hu hp
  have hEU := hu.support
  have hSE : S * (S * E) = (q - 1) • (S * E) + q • E := by
    rw [← mul_assoc, hS, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have h₂ : (P - S) * (P * E) = (1 - q) • (P * E) - (1 - q) • (P * E * U) := by
    have h : (P - S) * (P * E) = P ^ 2 * E - S * (P * E) := by
      rw [sub_mul, sq, mul_assoc]
    rw [h, hsq, h₁]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hEU, hSE, sq,
      smul_add, smul_sub, smul_smul]
    module
  have hA : a * ((T + 1) * (P * E)) =
      T * (P * E * b) + (1 - q) • (P * E) + q • (a * (P * E)) := by
    rw [add_mul, one_mul, mul_add, ← mul_assoc a T, ha, add_mul, mul_assoc T c, hc,
      smul_mul_assoc, sub_mul, one_mul]
    module
  have h₃ : (P - S) * (T * (P * E)) =
      (1 - q) • (T * (P * E) * V) + (1 - q) ^ 2 • (P * E * (U * V)) := by
    rw [hq, hA, mul_add, mul_add, mul_smul_comm, mul_smul_comm, hpp, h₂] at hp'
    have hfin : (P - S) * (T * (P * E * b)) =
        (1 - q) • (T * (P * E)) + (1 - q) ^ 2 • (P * E * U) := by
      have h' : (P - S) * (T * (P * E * b)) =
          (1 - q) • ((T + 1) * (P * E)) - (1 - q) • ((1 - q) • (P * E) -
            (1 - q) • (P * E * U)) - q • (1 - q) • (P * E) := by
        rw [← hp']
        simp only [smul_sub]
        abel
      rw [h']
      simp only [add_mul, smul_sub, smul_smul, one_mul, smul_add]
      module
    have H := congrArg (· * V) hfin
    have e : (P - S) * (T * (P * E * b)) * V = (P - S) * (T * (P * E)) := by
      simp only [mul_assoc, hv.right, he]
    rw [e] at H
    rw [H]
    simp only [add_mul, smul_mul_assoc, mul_assoc]
  have hP : P * (T * (P * E)) = S * (T * (P * E)) +
      ((1 - q) • (T * (P * E) * V) + (1 - q) ^ 2 • (P * E * (U * V))) :=
    sub_eq_iff_eq_add'.mp (by rw [← sub_mul, h₃])
  have huv : E * (U * V) = U * V := by rw [← mul_assoc, hu.support]
  rw [hq, add_mul, one_mul, mul_add, ← mul_assoc P P, ← sq, hsq, hP, h₁]
  simp only [add_mul, mul_add, mul_assoc, hv.support, huv, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_smul]
  module

private theorem outer_equal_finish (hu : InvOn E a U) (hv : InvOn E b V)
    (huv : Commute U V) (hst : S * T * S = T * S * T)
    (hl : P * (Q * (P * E)) =
      q • E + (1 - q) ^ 2 • (U - U ^ 2) + S * T * S * E + (1 - q) • (S * T * U + T * S * V) +
        (1 - q) ^ 2 • ((S + T) * (U * V)) + (1 - q) ^ 3 • (U * (U * V)))
    (hr : Q * (P * (Q * E)) =
      q • E + (1 - q) ^ 2 • (V - V ^ 2) + T * S * T * E + (1 - q) • (T * S * V + S * T * U) +
        (1 - q) ^ 2 • ((T + S) * (V * U)) + (1 - q) ^ 3 • (V * (V * U))) :
    P * (Q * (P * E)) = Q * (P * (Q * E)) +
      (1 - q) ^ 2 • ((U - V) * (E - U - V + (1 - q) • (U * V))) := by
  rw [hl, hr, hst]
  simp only [sub_mul, mul_sub, mul_add, add_mul, smul_add, smul_sub, mul_smul_comm,
    hu.support', hv.support', sq, ← huv.eq, smul_smul, mul_assoc]
  module

private theorem all_equal (hS : S * S = (q - 1) • S + q • (1 : A))
    (hT : T * T = (q - 1) • T + q • (1 : A)) (hst : S * T * S = T * S * T)
    (hp : P * E = (S + 1) * E) (hq : Q * E = (T + 1) * E)
    (hqp : Q * (P * E) = (T + 1) * (P * E)) (hpq : P * (Q * E) = (S + 1) * (Q * E))
    (hl : P * (Q * (P * E)) = (S + 1) * (Q * (P * E)))
    (hr : Q * (P * (Q * E)) = (T + 1) * (P * (Q * E))) :
    P * (Q * (P * E)) = Q * (P * (Q * E)) + q • (P * E) - q • (Q * E) := by
  have hSE : S * (S * E) = (q - 1) • (S * E) + q • E := by
    rw [← mul_assoc, hS, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hTE : T * (T * E) = (q - 1) • (T * E) + q • E := by
    rw [← mul_assoc, hT, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hstE : S * (T * (S * E)) = T * (S * (T * E)) := by
    simpa only [mul_assoc] using congrArg (· * E) hst
  rw [hl, hr, hqp, hpq, hp, hq]
  simp only [add_mul, mul_add, one_mul, hSE, hTE, hstE, smul_add]
  module

end Calculation

section Commutative

variable {R : Type*} [CommRing R]

/- BK09 (4.19) on distinct labels, rewritten with `U = (1 - t)⁻¹` on the weight. -/
private theorem sq_aux (Q t t' A' U E : R) (hE : E * E = E) (hEU : E * U = U)
    (hEA' : E * A' = A') (hU : (1 - t) * U = E) (hA' : (1 - t') * A' = E) (htt' : t * t' = 1) :
    (1 - Q * t') * (1 - Q * t) * A' * U = Q * E + (1 - Q) ^ 2 * (U - U ^ 2) := by
  have hE2 : (1 - t') * (-(t * U)) = E := by linear_combination hU + U * htt'
  have hA'eq : A' = -(t * U) := by
    linear_combination (-1) * hEA' - A' * hE2 + (-(t * U)) * hA' - t * hEU
  rw [hA'eq]
  linear_combination (Q * (1 - Q * t) * U ^ 2) * htt' + ((1 - Q) ^ 2 * U) * hU +
    (1 - Q) ^ 2 * hEU + (Q * ((1 - t) * U - E) + 2 * Q * E) * hU + Q * hE

/- The braid correction of BK09 (4.20) in terms of differences of the `X`. -/
private theorem Z_aux (Q x y z D D' E U V : R) (hD1 : E * D = D) (hD2 : E * D' = D')
    (hDx : (x - y) * D = E) (hDy : (y - z) * D' = E) (hU : U = -(y * D)) (hV : V = -(z * D')) :
    (U - V) * (E - U - V + (1 - Q) * (U * V)) =
      ((x * z - y * y) * (x * y - Q * (y * z))) * (D * D * D' * D') := by
  have hA : -(y * D) - -(z * D') = (x * z - y * y) * (D * D') := by
    linear_combination (-(z * D')) * hDx + (y * D) * hDy - z * hD2 + y * hD1
  have hB : E - -(y * D) - -(z * D') + (1 - Q) * (-(y * D) * -(z * D')) =
      (x * y - Q * (y * z)) * (D * D') := by
    linear_combination (-(y * D')) * hDx + (-(y * D) - 1) * hDy - y * hD2 - y * hD1
  rw [hU, hV, hA, hB]
  ring

/- The inverse of `1 - X Y⁻¹` on a weight is `-Y (X - Y)⁻¹`. -/
private theorem U_aux (x y yi D E U : R) (hEU : E * U = U) (hD1 : E * D = D)
    (hDx : (x - y) * D = E) (hyi : yi * y = 1) (hU : (1 - x * yi) * U = E) :
    U = -(y * D) := by
  have e2 : (1 - x * yi) * (-(y * D)) = E := by linear_combination hDx + (x * D) * hyi
  linear_combination (-1) * hEU - U * e2 + (-(y * D)) * hU - y * hD1

end Commutative

section Glue

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}
variable (D : HeckeData m k q A d) (hq : IsPrimitiveRoot q (m + 2))

open scoped IsMulCommutative in
/-- The Laurent algebra `D.laurent` is commutative by BK09 (4.2). -/
private abbrev laurentCommRing : CommRing D.laurent :=
  { (inferInstance : Ring D.laurent) with mul_comm := fun a b => mul_comm a b }

private theorem XRatio_mul_XRatio (r s : ℕ) : D.XRatio r s * D.XRatio s r = 1 := by
  rw [HeckeData.XRatio, HeckeData.XRatio, mul_assoc, ← mul_assoc (D.Xinv s), D.Xinv_mul_X,
    one_mul, D.X_mul_Xinv]

private theorem Xinv_mem_laurent (r : Fin d) : D.Xinv r ∈ D.laurent :=
  Algebra.subset_adjoin (Or.inr ⟨r, r.isLt, rfl⟩)

private theorem XDiffInv_mem_laurent (r s : Fin d) (i : Fin d → Fin (m + 2)) (h : i r ≠ i s) :
    D.XDiffInv hq r s i h ∈ D.laurent :=
  mul_mem (D.Xinv_mem_laurent r) (D.ratioInv_mem hq _ _ _ _)

/-- BK09 (4.19) on distinct labels, with the inverse of `1 - X_r X_{r+1}⁻¹` in the weight corner:
`Φ² e(i) = q e(i) + (1 - q)² (U - U²)`. -/
private theorem phi_sq_form (r : ℕ) (hr : r + 1 < d) (i : Fin d → Fin (m + 2))
    (h : i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩) :
    D.phi hq r hr ^ 2 * D.weightIdem hq i =
      q • D.weightIdem hq i + (1 - q) ^ 2 • (D.ratioInv hq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h -
        D.ratioInv hq ⟨r, by omega⟩ ⟨r + 1, hr⟩ i h ^ 2) := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  let _ := D.laurentCommRing
  have hv := Ne.symm h
  have key := sq_aux (algebraMap k D.laurent q) ⟨D.XRatio u v, D.XRatio_mem_laurent u v⟩
    ⟨D.XRatio v u, D.XRatio_mem_laurent v u⟩ ⟨D.ratioInv hq v u i hv, D.ratioInv_mem hq v u i hv⟩
    ⟨D.ratioInv hq u v i h, D.ratioInv_mem hq u v i h⟩
    ⟨D.weightIdem hq i, D.weightIdem_mem_laurent hq i⟩
    (Subtype.ext ((D.completeOrthogonalIdempotents hq).idem i).eq)
    (Subtype.ext (D.weightIdem_mul_ratioInv hq u v i h))
    (Subtype.ext (D.weightIdem_mul_ratioInv hq v u i hv))
    (Subtype.ext (D.one_sub_XRatio_mul_ratioInv hq u v i h))
    (Subtype.ext (D.one_sub_XRatio_mul_ratioInv hq v u i hv))
    (Subtype.ext (D.XRatio_mul_XRatio r (r + 1)))
  have key' := congrArg D.laurent.val key
  rw [D.phi_sq_mul_weightIdem_of_ne hq r hr i h]
  simpa [Algebra.smul_def] using key'

/-- The braid correction of BK09 (4.20) in terms of the inverses of the differences of the `X`. -/
private theorem Z_form (u v w : Fin d) (i : Fin d → Fin (m + 2)) (h : i u ≠ i v)
    (h' : i v ≠ i w) :
    (D.ratioInv hq u v i h - D.ratioInv hq v w i h') *
        (D.weightIdem hq i - D.ratioInv hq u v i h - D.ratioInv hq v w i h' +
          (1 - q) • (D.ratioInv hq u v i h * D.ratioInv hq v w i h')) =
      ((D.X u * D.X w - D.X v * D.X v) * (D.X u * D.X v - q • (D.X v * D.X w))) *
        (D.XDiffInv hq u v i h * D.XDiffInv hq u v i h *
          D.XDiffInv hq v w i h' * D.XDiffInv hq v w i h') := by
  let _ := D.laurentCommRing
  obtain ⟨a1, a2, a3, a4⟩ := D.XDiffInv_spec hq u v i h
  obtain ⟨b1, b2, b3, b4⟩ := D.XDiffInv_spec hq v w i h'
  have hE : D.weightIdem hq i ∈ D.laurent := D.weightIdem_mem_laurent hq i
  have hU := U_aux (⟨D.X u, D.X_mem_laurent u⟩ : D.laurent) ⟨D.X v, D.X_mem_laurent v⟩
    ⟨D.Xinv v, D.Xinv_mem_laurent v⟩ ⟨D.XDiffInv hq u v i h, D.XDiffInv_mem_laurent hq u v i h⟩
    ⟨D.weightIdem hq i, hE⟩ ⟨D.ratioInv hq u v i h, D.ratioInv_mem hq u v i h⟩
    (Subtype.ext (D.weightIdem_mul_ratioInv hq u v i h)) (Subtype.ext a2) (Subtype.ext a3)
    (Subtype.ext (D.Xinv_mul_X v)) (Subtype.ext (D.one_sub_XRatio_mul_ratioInv hq u v i h))
  have hV := U_aux (⟨D.X v, D.X_mem_laurent v⟩ : D.laurent) ⟨D.X w, D.X_mem_laurent w⟩
    ⟨D.Xinv w, D.Xinv_mem_laurent w⟩ ⟨D.XDiffInv hq v w i h', D.XDiffInv_mem_laurent hq v w i h'⟩
    ⟨D.weightIdem hq i, hE⟩ ⟨D.ratioInv hq v w i h', D.ratioInv_mem hq v w i h'⟩
    (Subtype.ext (D.weightIdem_mul_ratioInv hq v w i h')) (Subtype.ext b2) (Subtype.ext b3)
    (Subtype.ext (D.Xinv_mul_X w)) (Subtype.ext (D.one_sub_XRatio_mul_ratioInv hq v w i h'))
  have key := Z_aux (algebraMap k D.laurent q) ⟨D.X u, D.X_mem_laurent u⟩
    ⟨D.X v, D.X_mem_laurent v⟩ ⟨D.X w, D.X_mem_laurent w⟩
    ⟨D.XDiffInv hq u v i h, D.XDiffInv_mem_laurent hq u v i h⟩
    ⟨D.XDiffInv hq v w i h', D.XDiffInv_mem_laurent hq v w i h'⟩ ⟨D.weightIdem hq i, hE⟩
    ⟨D.ratioInv hq u v i h, D.ratioInv_mem hq u v i h⟩
    ⟨D.ratioInv hq v w i h', D.ratioInv_mem hq v w i h'⟩
    (Subtype.ext a2) (Subtype.ext b2) (Subtype.ext a3) (Subtype.ext b3) hU hV
  have key' := congrArg D.laurent.val key
  simpa [Algebra.smul_def] using key'

private theorem invOn (u v : Fin d) (i : Fin d → Fin (m + 2)) (h : i u ≠ i v) :
    InvOn (D.weightIdem hq i) (1 - D.XRatio u v) (D.ratioInv hq u v i h) :=
  ⟨D.ratioInv_mul_one_sub_XRatio hq u v i h, D.one_sub_XRatio_mul_ratioInv hq u v i h,
    D.weightIdem_mul_ratioInv hq u v i h, D.ratioInv_mul_weightIdem hq u v i h⟩

private theorem ratioInv_comm (u v w z : Fin d) (i : Fin d → Fin (m + 2)) (h : i u ≠ i v)
    (h' : i w ≠ i z) : Commute (D.ratioInv hq u v i h) (D.ratioInv hq w z i h') :=
  D.laurent_commute (D.ratioInv_mem hq _ _ _ _) (D.ratioInv_mem hq _ _ _ _)

private theorem ratioInv_comm_sub (u v w z : Fin d) (i : Fin d → Fin (m + 2)) (h : i u ≠ i v) :
    Commute (D.ratioInv hq u v i h) (1 - D.XRatio w z) :=
  D.laurent_commute (D.ratioInv_mem hq _ _ _ _) (sub_mem (one_mem _) (D.XRatio_mem_laurent w z))

/-- The step of BK09 (4.9): the modified intertwiner on a vector supported on the weight `i`. -/
private theorem step (r : ℕ) (hr : r + 1 < d) (i : Fin d → Fin (m + 2)) (F : A)
    (hF : D.weightIdem hq i * F = F) :
    (i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩ → D.phi hq r hr * F = (D.T r + 1) * F) ∧
    (i ⟨r, by omega⟩ ≠ i ⟨r + 1, hr⟩ →
      (D.phi hq r hr - D.T r) * ((1 - D.XRatio r (r + 1)) * F) = (1 - q) • F) := by
  let u : Fin d := ⟨r, by omega⟩
  let v : Fin d := ⟨r + 1, hr⟩
  constructor
  · intro h
    rw [← hF, ← mul_assoc, D.phi_mul_weightIdem_of_eq hq r hr i h, mul_assoc]
  · intro h
    have hc : Commute (1 - D.XRatio r (r + 1)) (D.weightIdem hq i) :=
      D.laurent_commute (sub_mem (one_mem _) (D.XRatio_mem_laurent u v))
        (D.weightIdem_mem_laurent hq i)
    have he : (D.phi hq r hr - D.T r) * D.weightIdem hq i =
        (1 - q) • D.ratioInv hq u v i h := by
      rw [sub_mul, D.phi_mul_weightIdem_of_ne hq r hr i h, theta, add_mul, smul_mul_assoc,
        one_mul, mul_assoc, D.one_sub_XRatio_mul_ratioInv hq u v i h, add_sub_cancel_left]
    conv_lhs => rw [← hF, ← mul_assoc _ (D.weightIdem hq i), hc.eq, mul_assoc, ← mul_assoc, he,
      smul_mul_assoc, ← mul_assoc, D.ratioInv_mul_one_sub_XRatio hq u v i h, hF]

private theorem next_weight (r : ℕ) (hr : r + 1 < d) (i : Fin d → Fin (m + 2)) (F : A)
    (hF : D.weightIdem hq i * F = F) :
    D.weightIdem hq (i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩) * (D.phi hq r hr * F) =
      D.phi hq r hr * F := by
  rw [← mul_assoc, ← D.phi_mul_weightIdem hq r hr i, mul_assoc, hF]

private theorem T_support (r : ℕ) (hr : r + 1 < d) (i : Fin d → Fin (m + 2))
    (h : i ⟨r, by omega⟩ = i ⟨r + 1, hr⟩) :
    D.weightIdem hq i * (D.T r * D.weightIdem hq i) = D.T r * D.weightIdem hq i := by
  have he := ((D.completeOrthogonalIdempotents hq).idem i).eq
  have hp := D.next_weight hq r hr i _ he
  rw [show i ∘ Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ = i from
    funext (Equiv.apply_swap_eq_self h), D.phi_mul_weightIdem_of_eq hq r hr i h,
    add_mul, one_mul, mul_add, he] at hp
  exact add_right_cancel hp

private theorem adjacent_relations (hq0 : q ≠ 0) (r : ℕ) (hr : r + 2 < d) :
    (1 - D.XRatio (r + 1) (r + 2)) * D.T r =
      D.T r * (1 - D.XRatio r (r + 2)) + (1 - q) • (1 - (1 - D.XRatio (r + 1) (r + 2))) ∧
    (1 - D.XRatio r (r + 2)) * D.T r =
      D.T r * (1 - D.XRatio (r + 1) (r + 2)) - (1 - q) • (1 - (1 - D.XRatio (r + 1) (r + 2))) ∧
    (1 - D.XRatio r (r + 1)) * D.T (r + 1) =
      D.T (r + 1) * (1 - D.XRatio r (r + 2)) + (1 - q) • (1 - (1 - D.XRatio r (r + 1))) ∧
    (1 - D.XRatio r (r + 2)) * D.T (r + 1) =
      D.T (r + 1) * (1 - D.XRatio r (r + 1)) - (1 - q) • (1 - (1 - D.XRatio r (r + 1))) ∧
    (1 - D.XRatio (r + 1) (r + 2)) * D.theta r = D.theta r * (1 - D.XRatio r (r + 2)) ∧
    (1 - D.XRatio r (r + 2)) * D.theta r = D.theta r * (1 - D.XRatio (r + 1) (r + 2)) ∧
    (1 - D.XRatio r (r + 1)) * D.theta (r + 1) = D.theta (r + 1) * (1 - D.XRatio r (r + 2)) ∧
    (1 - D.XRatio r (r + 2)) * D.theta (r + 1) = D.theta (r + 1) * (1 - D.XRatio r (r + 1)) := by
  have h₀ : r + 1 < d := by omega
  have hX := D.T_X_comm (r + 1) r hr (by omega) (by omega) (by omega)
  have hi : D.T r * D.Xinv (r + 2) = D.Xinv (r + 2) * D.T r :=
    Commute.units_inv_right (u := D.XUnit (r + 2))
      (D.T_X_comm r _ h₀ hr (by omega) (by omega))
  have hθz : D.theta r * D.Xinv (r + 2) = D.Xinv (r + 2) * D.theta r :=
    Commute.units_inv_right (u := D.XUnit (r + 2))
      (D.theta_X_comm r h₀ (r + 2) hr (by omega) (by omega))
  have e1 : D.theta r * D.XRatio r (r + 2) = D.XRatio (r + 1) (r + 2) * D.theta r :=
    SemiconjBy.mul_right (D.theta_mul_X hq0 r h₀) hθz
  have e2 : D.theta r * D.XRatio (r + 1) (r + 2) = D.XRatio r (r + 2) * D.theta r :=
    SemiconjBy.mul_right (D.theta_mul_X_succ hq0 r h₀) hθz
  have hθ'x : D.theta (r + 1) * D.X r = D.X r * D.theta (r + 1) :=
    D.theta_X_comm (r + 1) hr r (by omega) (by omega) (by omega)
  have e3 : D.theta (r + 1) * D.XRatio r (r + 2) = D.XRatio r (r + 1) * D.theta (r + 1) :=
    SemiconjBy.mul_right hθ'x (D.theta_mul_Xinv_succ hq0 (r + 1) hr)
  have e4 : D.theta (r + 1) * D.XRatio r (r + 1) = D.XRatio r (r + 2) * D.theta (r + 1) :=
    SemiconjBy.mul_right hθ'x (SemiconjBy.units_inv_right (x := D.XUnit (r + 1))
      (y := D.XUnit (r + 2)) (D.theta_mul_X hq0 (r + 1) hr))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, mul_assoc, ← hi, ← mul_assoc,
      ← (D.T_X_relations hq0 r h₀).1, add_mul, smul_mul_assoc, mul_assoc]
    module
  · unfold XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, mul_assoc, ← hi, ← mul_assoc,
      ← mul_assoc (D.T _), (D.T_X_relations hq0 r h₀).2, add_mul, smul_mul_assoc]
    module
  · unfold XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, ← mul_assoc (D.T _), hX,
      mul_assoc, mul_assoc, D.T_mul_Xinv_succ hq0 _ hr, mul_sub, mul_smul_comm]
    module
  · have hi' := Hecke.rel_TXi hq0 (D.T_mul_self _ hr) (D.T_X_T _ hr)
      (D.X_mul_Xinv _) (D.Xinv_mul_X _)
    unfold XRatio
    rw [sub_sub_cancel, sub_mul, one_mul, mul_sub, mul_one, ← mul_assoc (D.T _), hX,
      mul_assoc, mul_assoc, hi', mul_add, mul_smul_comm]
    module
  · rw [sub_mul, one_mul, mul_sub, mul_one, e1]
  · rw [sub_mul, one_mul, mul_sub, mul_one, e2]
  · rw [sub_mul, one_mul, mul_sub, mul_one, e3]
  · rw [sub_mul, one_mul, mul_sub, mul_one, e4]

/-- BK09 Lemma 4.1, (4.20), with zero-based indices. The braid correction vanishes unless
the outer labels agree. For three equal labels it is `q Φ_r - q Φ_{r+1}`. When only the
outer labels agree, it is
`Z_r = (1 - q)² (X_r X_{r+2} - X_{r+1}²)(X_r X_{r+1} - q X_{r+1} X_{r+2}) /
((X_r - X_{r+1})² (X_{r+1} - X_{r+2})²)`, where the inverses of the differences are taken on
`e(i)` (`XDiffInv`). -/
theorem phi_braid_mul_weightIdem (r : ℕ) (hr : r + 2 < d) (i : Fin d → Fin (m + 2)) :
    let u : Fin d := ⟨r, by omega⟩
    let v : Fin d := ⟨r + 1, by omega⟩
    let w : Fin d := ⟨r + 2, hr⟩
    let P := D.phi hq r (by omega)
    let Q := D.phi hq (r + 1) hr
    P * Q * P * D.weightIdem hq i =
      if h : i u = i w then
        if h' : i u = i v then (Q * P * Q + q • P - q • Q) * D.weightIdem hq i
        else
          (Q * P * Q + (1 - q) ^ 2 •
            ((D.X r * D.X (r + 2) - D.X (r + 1) * D.X (r + 1)) *
              (D.X r * D.X (r + 1) - q • (D.X (r + 1) * D.X (r + 2))) *
              (D.XDiffInv hq u v i h' * D.XDiffInv hq u v i h' *
                D.XDiffInv hq v w i (fun e => h' (h.trans e.symm)) *
                D.XDiffInv hq v w i (fun e => h' (h.trans e.symm))))) * D.weightIdem hq i
      else Q * P * Q * D.weightIdem hq i := by
  intro u v w P Q
  have h : r + 1 < d := by omega
  have hq0 := hq.ne_zero (by omega)
  have hu : Equiv.swap v w u = u :=
    Equiv.swap_apply_of_ne_of_ne (by simp [u, v]) (by simp [u, w])
  have hw : Equiv.swap u v w = w :=
    Equiv.swap_apply_of_ne_of_ne (by simp [u, w]) (by simp [v, w])
  have he := ((D.completeOrthogonalIdempotents hq).idem i).eq
  have hpS := D.step hq r h i _ he
  have hqS := D.step hq (r + 1) hr i _ he
  have ep := D.next_weight hq r h i _ he
  have eq' := D.next_weight hq (r + 1) hr i _ he
  have hqp := D.step hq (r + 1) hr _ _ ep
  have hpq := D.step hq r h _ _ eq'
  have hl := D.step hq r h _ _ (D.next_weight hq (r + 1) hr _ _ ep)
  have hr' := D.step hq (r + 1) hr _ _ (D.next_weight hq r h _ _ eq')
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hqp hpq hl hr'
  rw [hw] at hqp
  rw [hu] at hpq
  rw [hu, hw, Equiv.swap_apply_left] at hl
  rw [hw, hu, Equiv.swap_apply_right] at hr'
  obtain ⟨hb, hs, ha, ht, hbθ, hcθ, haθ, hcθ'⟩ := D.adjacent_relations hq0 r hr
  have hS : D.T r * D.T r = (q - 1) • D.T r + q • (1 : A) := by
    rw [D.T_mul_self r h, Algebra.algebraMap_eq_smul_one]
  have hT : D.T (r + 1) * D.T (r + 1) = (q - 1) • D.T (r + 1) + q • (1 : A) := by
    rw [D.T_mul_self (r + 1) hr, Algebra.algebraMap_eq_smul_one]
  have hst := D.braid r hr
  have hP (hne : i u ≠ i v) :
      (1 - D.XRatio (r + 1) (r + 2)) * (P * D.weightIdem hq i) =
          P * D.weightIdem hq i * (1 - D.XRatio r (r + 2)) ∧
        (1 - D.XRatio r (r + 2)) * (P * D.weightIdem hq i) =
          P * D.weightIdem hq i * (1 - D.XRatio (r + 1) (r + 2)) := by
    unfold P
    rw [D.phi_mul_weightIdem_of_ne hq _ _ _ hne]
    exact ⟨move_diff hbθ (D.ratioInv_comm_sub hq u v u w i hne).symm.eq,
      move_diff hcθ (D.ratioInv_comm_sub hq u v v w i hne).symm.eq⟩
  have hQ' (hne : i v ≠ i w) :
      (1 - D.XRatio r (r + 1)) * (Q * D.weightIdem hq i) =
          Q * D.weightIdem hq i * (1 - D.XRatio r (r + 2)) ∧
        (1 - D.XRatio r (r + 2)) * (Q * D.weightIdem hq i) =
          Q * D.weightIdem hq i * (1 - D.XRatio r (r + 1)) := by
    unfold Q
    rw [D.phi_mul_weightIdem_of_ne hq _ _ _ hne]
    exact ⟨move_diff haθ (D.ratioInv_comm_sub hq v w u w i hne).symm.eq,
      move_diff hcθ' (D.ratioInv_comm_sub hq v w u v i hne).symm.eq⟩
  by_cases hik : i u = i w
  · rw [dite_eq_left hik]
    by_cases hij : i u = i v
    · -- Case 5
      have hjk := hij.symm.trans hik
      rw [dite_eq_left hij]
      simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
      exact all_equal q hS hT hst (hpS.1 hij) (hqS.1 hjk) (hqp.1 hik) (hpq.1 hik)
        (hl.1 hjk) (hr'.1 hij)
    · -- Case 4
      have hjk : i v ≠ i w := fun e => hij (hik.trans e.symm)
      have hpp := D.step hq r h _ _ ep
      have hqq := D.step hq (r + 1) hr _ _ eq'
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hpp hqq
      have hps := D.phi_sq_form hq r h i hij
      have hqs := D.phi_sq_form hq (r + 1) hr i hjk
      rw [dite_eq_right hij]
      have hi := D.invOn hq u v i hij
      have hj := D.invOn hq v w i hjk
      have hL := outer_equal_word q hi hj he hS ha (hpS.2 hij) (hP hij).2 (hqp.1 hik)
        (hl.2 hjk) (hpp.2 (Ne.symm hij)) hps
      have hR := outer_equal_word q hj hi he hT hb (hqS.2 hjk) (hQ' hjk).2 (hpq.1 hik)
        (hr'.2 hij) (hqq.2 (Ne.symm hjk)) hqs
      have hfin := outer_equal_finish q hi hj (D.ratioInv_comm hq u v v w i hij hjk) hst hL hR
      have hZ := D.Z_form hq u v w i hij hjk
      have hD'E : D.XDiffInv hq u v i hij * D.XDiffInv hq u v i hij * D.XDiffInv hq v w i hjk *
          D.XDiffInv hq v w i hjk * D.weightIdem hq i =
          D.XDiffInv hq u v i hij * D.XDiffInv hq u v i hij * D.XDiffInv hq v w i hjk *
            D.XDiffInv hq v w i hjk := by
        simp only [mul_assoc]
        rw [(D.XDiffInv_spec hq v w i hjk).1]
      rw [hZ] at hfin
      rw [add_mul, smul_mul_assoc, mul_assoc _ (D.XDiffInv hq u v i hij * D.XDiffInv hq u v i hij *
        D.XDiffInv hq v w i hjk * D.XDiffInv hq v w i hjk) (D.weightIdem hq i), hD'E]
      simpa only [mul_assoc] using hfin
  rw [dite_eq_right hik]
  simp only [mul_assoc]
  have hinv := D.invOn hq u w i hik
  by_cases hij : i u = i v
  · -- Case 2
    have hjk : i v ≠ i w := fun e => hik (hij.trans e)
    exact equal_pair q (D.invOn hq v w i hjk) hinv he (D.T_support hq r h i hij) hb hs
      (D.ratioInv_comm hq v w u w i hjk hik) hS hT hst (hpS.1 hij) (hqS.2 hjk)
      (hQ' hjk).1 (hpq.2 hik) (hr'.1 hij)
  by_cases hjk : i v = i w
  · -- Case 3
    exact (equal_pair q (D.invOn hq u v i hij) hinv he (D.T_support hq (r + 1) hr i hjk) ha ht
      (D.ratioInv_comm hq u v u w i hij hik) hT hS hst.symm (hqS.1 hjk) (hpS.2 hij)
      (hP hij).1 (hqp.2 hik) (hl.1 hjk)).symm
  -- Case 1
  have left := distinct_word q (D.invOn hq v w i hjk) hinv he
    (D.ratioInv_comm_sub hq u w v w i hik) (D.phi_mul_weightIdem_of_ne hq r h i hij)
    (hP hij).1 (hP hij).2 haθ (hqp.2 hik) (hl.2 hjk)
  have right := distinct_word q (D.invOn hq u v i hij) hinv he
    (D.ratioInv_comm_sub hq u w u v i hik) (D.phi_mul_weightIdem_of_ne hq (r + 1) hr i hjk)
    (hQ' hjk).1 (hQ' hjk).2 hbθ (hpq.2 hik) (hr'.2 hij)
  have ht' := D.theta_braid hq0 r hr
  unfold theta at ht'
  rw [left, right, ht', (D.ratioInv_comm hq u v u w i hij hik).eq,
    mul_assoc _ _ (D.ratioInv hq v w i hjk), (D.ratioInv_comm hq u v v w i hij hjk).eq,
    ← mul_assoc (D.ratioInv hq u w i hik), (D.ratioInv_comm hq u w v w i hik hjk).eq]

end Glue

end BrundanKleshchev.HeckeData
