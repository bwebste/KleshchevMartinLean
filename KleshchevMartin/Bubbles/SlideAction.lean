/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.ActionEval

/-!
# Bubble slides through the action of the 2-category

For `lem:bubble`, we evaluate the same-colour and other-colour slides on induced objects.
The first display of Khovanov–Lauda III (arXiv:0807.3250v1), Prop. 3.4, in all degrees
(including fake bubbles), is `Diagrams.CLQ.prop34_cw_same_all`. Evaluated
through a Rouquier family `S` in `LinearCat k` on which the presentation acts (`hrel`), with
`ActionEval`, it becomes an identity of endomorphisms of `E_i V`: the clockwise bubble of colour
`i` at the region `λ` to the right of the strand, transported by `E_i`, equals the series of
clockwise bubbles at `λ + i_X` (on `E_i V`) times `(1 - x t)^2`, `x` the dot.  In generating series,
`E_i(cw^λ(t)|_V) = cw^{λ+i}(t)|_{E_i V} · (1 - x t)^2`.
-/

open CategoryTheory Bicategory Categorification Categorification.TwoRep
open Categorification.Diagrams.BicatInterp Categorification.KL3.Diagram QuantumGroup UDot
open StringDiagrams

namespace KleshchevMartin

universe w v u u₁ u₀

variable {k : Type w} [CommRing k] {I : Type u₀} {C : CartanDatum I} {Xw Yw : Type u₁}
  [AddCommGroup Xw] [AddCommGroup Yw] {RD : WeightDatum C Xw Yw}
  (S : RouqFamily (B := LinearCat.{w, v, u} k) RD) (Sc : CL.CLScalars C k)
  (hrel : ∀ (r : (CLQ.pres RD k Sc).Rel) {s t : Xw}
    (ha : Cond (S := psig RD) s t ((CLQ.pres RD k Sc).dom r))
    (hb : Cond (S := psig RD) s t ((CLQ.pres RD k Sc).cod r)),
    admissibleMap (S.genImg Sc) ha hb ((CLQ.pres RD k Sc).rel r) = 0)

/-- The action of a closed diagram `b` in the region `μ` on an object `X` of `S.obj μ`. -/
noncomputable abbrev bubAt (μ : Xw) (b : LEnd RD k (ob RD μ [])) (X : S.obj μ) : X ⟶ X :=
  (S.bubbleHom Sc μ b).hom.app X

/-- The dot on `E_i V`. -/
abbrev dotAt (lam : Xw) (i : I) (V : S.obj lam) :
    (S.E i (up_weight lam i)).obj.obj V ⟶ (S.E i (up_weight lam i)).obj.obj V :=
  (S.dot i (up_weight lam i)).hom.app V

include hrel in
/-- Same-colour slide on `E_i V` in `lem:bubble` (KL III, arXiv:0807.3250v1,
Prop. 3.4, first display, all degrees). -/
theorem slide_cw_same_app (lam : Xw) (i : I) (α : ℕ) (V : S.obj lam) :
    (S.E i (up_weight lam i)).obj.map
        (bubAt S Sc lam (cwL RD k lam i (ip RD i lam - 1 + α)) V) =
      (bubAt S Sc _ (cwL RD k (KL3.Diagram.wt RD lam [up i]) i
            (ip RD i lam + 1 + ((α : ℤ) - 2))) ((S.E i (up_weight lam i)).obj.obj V) ≫
          dotAt S lam i V ≫ dotAt S lam i V) -
        2 • (bubAt S Sc _ (cwL RD k (KL3.Diagram.wt RD lam [up i]) i
            (ip RD i lam + 1 + ((α : ℤ) - 1))) ((S.E i (up_weight lam i)).obj.obj V) ≫
          dotAt S lam i V) +
        bubAt S Sc _ (cwL RD k (KL3.Diagram.wt RD lam [up i]) i
            (ip RD i lam + 1 + α)) ((S.E i (up_weight lam i)).obj.obj V) := by
  have h := congrArg (fun f => (aqm S Sc (CLQ.pres RD k Sc) hrel (condOb lam [up i])
    (condOb lam [up i]) f).hom.app V) (CLQ.prop34_cw_same_all RD k Sc lam i α)
  rw [CLQ.lin_bubR_eq, CLQ.lin_bubL_eq, CLQ.lin_bubL_eq, CLQ.lin_bubL_eq] at h
  rw [aqm_add, aqm_sub, aqm_nsmul, aqm_comp _ _ _ _ _ (condOb lam [up i]),
    aqm_comp _ _ _ _ _ (condOb lam [up i])] at h
  erw [lc_add_app, lc_sub_app, lc_nsmul_app, lc_comp_app, lc_comp_app] at h
  rw [aqm_bubRU_app, aqm_bubLU_app, aqm_bubLU_app, aqm_bubLU_app, aqm_dotsU_two_app,
    aqm_dotsU_one_app] at h
  exact h

include hrel in
/-- Other-colour slide on `E_j V` in `lem:bubble` (`CLQ.slidesQ`, all degrees, fake bubbles
included). The clockwise `i`-bubbles at the region `λ + j_X`, on `E_j V`, are the `E_j`-images of those at `λ`
times `τ = t_ij⁻¹ Σ_s c_s x^{s₁} t^{d_ij - s₀}`, the sum over the monomials `c_s u^{s₀} v^{s₁}` of
`Q_ij` (`CL.qCL`). -/
theorem slide_cw_ne_app (lam : Xw) {i j : I} (hij : i ≠ j) (β : ℕ) (V : S.obj lam) :
    bubAt S Sc _ (cwL RD k (KL3.Diagram.wt RD lam [up j]) i
        (ip RD i (KL3.Diagram.wt RD lam [up j]) - 1 + β)) ((S.E j (up_weight lam j)).obj.obj V) =
      ∑ a ∈ Finset.range (β + 1),
        (S.E j (up_weight lam j)).obj.map
            (bubAt S Sc lam (cwL RD k lam i (ip RD i lam - 1 + ((β - a : ℕ) : ℤ))) V) ≫
          ((((Sc.t i j)⁻¹ : kˣ) : k) • ∑ s ∈ (CL.qCL Sc i j).support.filter
            (fun s => s 0 + a = C.dij i j), (CL.qCL Sc i j).coeff s • dotPow S lam j V (s 1)) := by
  have h := congrArg (fun f => (aqm S Sc (CLQ.pres RD k Sc) hrel (condOb lam [up j])
    (condOb lam [up j]) f).hom.app V) ((CLQ.slidesQ RD k Sc lam hij).2 β)
  simp only [CLQ.wLs, CLQ.wRs, CLQ.τQ, KL3.Diagram.sconv, End.mul_def] at h
  rw [aqm_sum] at h
  erw [lc_sum_app] at h
  rw [aqm_bubLU_app] at h
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [aqm_comp _ _ _ _ _ (condOb lam [up j]), aqm_smul, aqm_sum]
  erw [lc_comp_app, lc_smul_app, lc_sum_app]
  rw [aqm_bubRU_app]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun s _ => ?_))
  rw [aqm_smul]
  erw [lc_smul_app]
  rw [aqm_dotsU_app]
  rfl

end KleshchevMartin
