/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Imports

/-!
# Evaluating the 𝒰-action on bubbles beside a strand, and on dots

The Cautis–Lauda presentation acts on a Rouquier family `S` valued in `TwoRep.LinearCat k` through
the admissible interpretation of categorification-lean
(`Diagrams.BicatInterp.admissibleQuotientMap`).  The images of 2-morphisms carry coherence
isomorphisms of the free bicategory on the regions; in `LinearCat` the associators and unitors are
identities on objects, so these coherence maps evaluate to `eqToHom` on every object
(`lift_map₂_app`).  This file uses that to evaluate, on an object `V`:

* a closed diagram `β` placed to the right of a strand `l` (`NF.bubRU`): `W.map (β_V)`, where `W` is
  the image of the strand (`aqm_bubRU_app`);
* a closed diagram placed to the left of the strand (`NF.bubLU`): `β_{W V}` (`aqm_bubLU_app`);
* `n` dots on an upward strand `E_i` (`NF.dotsU`): the `n`-th power of the family's dot
  (`aqm_dotsU_app`).

These are the evaluations needed to push the bubble slides of Khovanov–Lauda III, Prop. 3.3–3.4
(arXiv:0807.3250v1), as stated in `Diagrams.CLQ.BubbleSlidesAll`, through the action on cyclotomic
modules in the proof of `lem:bubble`.
-/

open CategoryTheory Bicategory Categorification Categorification.TwoRep
open Categorification.Diagrams.BicatInterp Categorification.KL3.Diagram QuantumGroup UDot
open StringDiagrams

namespace KleshchevMartin

universe w v u u₁ u₀

section Coherence

variable {k : Type w} [CommRing k]

/-- **Coherence maps of the free bicategory act by `eqToHom` in `LinearCat`**: for every
2-morphism `η` of the free bicategory on a quiver and every prefunctor `F` into `LinearCat k`, the
component of `lift F (η)` at an object is an `eqToHom`. -/
theorem lift_map₂_app {B : Type*} [Quiver B] (F : B ⥤q LinearCat.{w, v, u} k)
    {a b : FreeBicategory B} {f g : a ⟶ b} (η : f ⟶ g)
    (V : ((FreeBicategory.lift F).obj a : LinearCat.{w, v, u} k)) :
    ∃ h, ((FreeBicategory.lift F).map₂ η).hom.app V = eqToHom h := by
  induction η using Quot.ind with
  | mk η =>
  change ∃ h, (FreeBicategory.liftHom₂ F η).hom.app V = eqToHom h
  induction η with
  | id => exact ⟨rfl, rfl⟩
  | vcomp η θ ih₁ ih₂ =>
    obtain ⟨h₁, e₁⟩ := ih₁ V
    obtain ⟨h₂, e₂⟩ := ih₂ V
    refine ⟨h₁.trans h₂, ?_⟩
    change (FreeBicategory.liftHom₂ F η).hom.app V ≫ (FreeBicategory.liftHom₂ F θ).hom.app V = _
    rw [e₁, e₂, eqToHom_trans]
  | whisker_left f η ih => exact ih _
  | whisker_right h η ih =>
    obtain ⟨h₁, e₁⟩ := ih V
    refine ⟨congrArg (FreeBicategory.liftHom F h).obj.obj h₁, ?_⟩
    change (FreeBicategory.liftHom F h).obj.map ((FreeBicategory.liftHom₂ F η).hom.app V) = _
    rw [e₁, eqToHom_map]; rfl
  | associator => exact ⟨rfl, rfl⟩
  | associator_inv => exact ⟨rfl, rfl⟩
  | right_unitor => exact ⟨rfl, rfl⟩
  | right_unitor_inv => exact ⟨rfl, rfl⟩
  | left_unitor => exact ⟨rfl, rfl⟩
  | left_unitor_inv => exact ⟨rfl, rfl⟩

theorem lift_map_obj_eq {B : Type*} [Quiver B] (F : B ⥤q LinearCat.{w, v, u} k)
    {a b : FreeBicategory B} {f g : a ⟶ b} (η : f ⟶ g)
    (V : ((FreeBicategory.lift F).obj a : LinearCat.{w, v, u} k)) :
    ((FreeBicategory.lift F).map f).obj.obj V = ((FreeBicategory.lift F).map g).obj.obj V :=
  (lift_map₂_app F η V).1

theorem lift_map₂_app_eq {B : Type*} [Quiver B] (F : B ⥤q LinearCat.{w, v, u} k)
    {a b : FreeBicategory B} {f g : a ⟶ b} (η : f ⟶ g)
    (V : ((FreeBicategory.lift F).obj a : LinearCat.{w, v, u} k)) :
    ((FreeBicategory.lift F).map₂ η).hom.app V = eqToHom (lift_map_obj_eq F η V) :=
  (lift_map₂_app F η V).2

theorem lc_comp_app {Cc Dc : LinearCat.{w, v, u} k} {F G H : Cc ⟶ Dc} (α : F ⟶ G) (β : G ⟶ H)
    (V : Cc) : (α ≫ β).hom.app V = α.hom.app V ≫ β.hom.app V := rfl

theorem lc_add_app {Cc Dc : LinearCat.{w, v, u} k} {F G : Cc ⟶ Dc} (α β : F ⟶ G) (V : Cc) :
    (α + β).hom.app V = α.hom.app V + β.hom.app V := rfl

theorem lc_sub_app {Cc Dc : LinearCat.{w, v, u} k} {F G : Cc ⟶ Dc} (α β : F ⟶ G) (V : Cc) :
    (α - β).hom.app V = α.hom.app V - β.hom.app V := rfl

theorem lc_nsmul_app {Cc Dc : LinearCat.{w, v, u} k} {F G : Cc ⟶ Dc} (n : ℕ) (α : F ⟶ G)
    (V : Cc) : (n • α).hom.app V = n • α.hom.app V := rfl

theorem lc_smul_app {Cc Dc : LinearCat.{w, v, u} k} {F G : Cc ⟶ Dc} (c : k) (α : F ⟶ G) (V : Cc) :
    (c • α).hom.app V = c • α.hom.app V := rfl

/-- Evaluation of 2-morphisms of `LinearCat` at an object, as an additive map. -/
def lcApp {Cc Dc : LinearCat.{w, v, u} k} (F G : Cc ⟶ Dc) (V : Cc) :
    (F ⟶ G) →+ (F.obj.obj V ⟶ G.obj.obj V) where
  toFun α := α.hom.app V
  map_zero' := rfl
  map_add' _ _ := rfl

theorem lc_sum_app {Cc Dc : LinearCat.{w, v, u} k} {F G : Cc ⟶ Dc} {ι : Type*} (T : Finset ι)
    (α : ι → (F ⟶ G)) (V : Cc) : (∑ x ∈ T, α x).hom.app V = ∑ x ∈ T, (α x).hom.app V :=
  map_sum (lcApp F G V) α T

theorem midK_app {S' : Signature} (M : Model S' (LinearCat.{w, v, u} k)) {a b c d : FB S'}
    (p : a ⟶ b) (q : c ⟶ d) {x y : b ⟶ c} (g : M.lift.map x ⟶ M.lift.map y)
    (V : (M.lift.obj a : LinearCat.{w, v, u} k)) :
    (midK M p q g).hom.app V = (M.lift.map q).obj.map (g.hom.app ((M.lift.map p).obj.obj V)) :=
  rfl

end Coherence

section Family

variable {k : Type w} [CommRing k] {I : Type u₀} {C : CartanDatum I} {Xw Yw : Type u₁}
  [AddCommGroup Xw] [AddCommGroup Yw] {RD : WeightDatum C Xw Yw}
  (S : RouqFamily (B := LinearCat.{w, v, u} k) RD) (Sc : CL.CLScalars C k)
  (P : Presentation.{w, max u₀ u₁} (psig RD) k)
  (hrel : ∀ (r : P.Rel) {s t : Xw} (ha : Cond (S := psig RD) s t (P.dom r))
    (hb : Cond (S := psig RD) s t (P.cod r)), admissibleMap (S.genImg Sc) ha hb (P.rel r) = 0)

/-- The word `ob RD μ w` is admissible between its outer regions. -/
theorem condOb (μ : Xw) (w : List (Letter I)) :
    Cond (S := psig RD) (KL3.Diagram.wt RD μ w : Xw) μ (ob RD μ w) :=
  ⟨ok_wd RD μ w, endR_wd RD μ w, rfl⟩

/-- The evaluation of a 2-morphism of `P` between admissible words. -/
noncomputable abbrev aqm {s t : Xw} {a b : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) (f : P.obj a ⟶ P.obj b) :=
  admissibleQuotientMap (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false ha hb f

theorem aqm_comp {s t : Xw} {a b c : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) (hc : Cond (S := psig RD) s t c) (f : P.obj a ⟶ P.obj b)
    (g : P.obj b ⟶ P.obj c) :
    aqm S Sc P hrel ha hc (f ≫ g) = aqm S Sc P hrel ha hb f ≫ aqm S Sc P hrel hb hc g :=
  admissibleQuotientMap_comp (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false ha hb hc f g

theorem aqm_add {s t : Xw} {a b : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) (f g : P.obj a ⟶ P.obj b) :
    aqm S Sc P hrel ha hb (f + g) = aqm S Sc P hrel ha hb f + aqm S Sc P hrel ha hb g := by
  obtain ⟨f, rfl⟩ := P.linFunctor.map_surjective f
  obtain ⟨g, rfl⟩ := P.linFunctor.map_surjective g
  erw [← Functor.map_add]
  exact map_add (admissibleMap (S.genImg Sc) ha hb) f g

theorem aqm_sub {s t : Xw} {a b : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) (f g : P.obj a ⟶ P.obj b) :
    aqm S Sc P hrel ha hb (f - g) = aqm S Sc P hrel ha hb f - aqm S Sc P hrel ha hb g := by
  obtain ⟨f, rfl⟩ := P.linFunctor.map_surjective f
  obtain ⟨g, rfl⟩ := P.linFunctor.map_surjective g
  erw [← Functor.map_sub]
  exact map_sub (admissibleMap (S.genImg Sc) ha hb) f g

theorem aqm_nsmul {s t : Xw} {a b : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) (n : ℕ) (f : P.obj a ⟶ P.obj b) :
    aqm S Sc P hrel ha hb (n • f) = n • aqm S Sc P hrel ha hb f := by
  obtain ⟨f, rfl⟩ := P.linFunctor.map_surjective f
  erw [← Functor.map_nsmul]
  exact map_nsmul (admissibleMap (S.genImg Sc) ha hb) n f

theorem aqm_smul {s t : Xw} {a b : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) (c : k) (f : P.obj a ⟶ P.obj b) :
    aqm S Sc P hrel ha hb (c • f) = c • aqm S Sc P hrel ha hb f := by
  obtain ⟨f, rfl⟩ := P.linFunctor.map_surjective f
  erw [← Functor.map_smul]
  exact map_smul (admissibleMap (S.genImg Sc) ha hb) c f

theorem aqm_zero {s t : Xw} {a b : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) : aqm S Sc P hrel ha hb 0 = 0 := by
  have h := aqm_smul S Sc P hrel ha hb 0 0
  rwa [zero_smul, zero_smul] at h

theorem aqm_sum {s t : Xw} {a b : Obj (psig RD)} (ha : Cond (S := psig RD) s t a)
    (hb : Cond (S := psig RD) s t b) {ι : Type*} (T : Finset ι) (f : ι → (P.obj a ⟶ P.obj b)) :
    aqm S Sc P hrel ha hb (∑ x ∈ T, f x) = ∑ x ∈ T, aqm S Sc P hrel ha hb (f x) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, aqm_zero]
  | insert x T hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, aqm_add, ih]

/-- **A closed diagram to the right of a strand** acts on `W V` as `W` applied to its action on
`V`, where `W` is the image of the strand. -/
theorem aqm_bubRU_app (lam : Xw) (l : Letter I) (β : End (P.obj (ob RD lam [])))
    (V : S.obj lam) :
    (aqm S Sc P hrel (condOb lam [l]) (condOb lam [l]) (NF.bubRU P lam l β)).hom.app V =
      (S.model.word _ (wd RD lam [l]) lam (ok_wd RD lam [l]) (endR_wd RD lam [l])).obj.map
        ((aqm S Sc P hrel (RouqFamily.bubbleNil (RD := RD) lam).property
          (RouqFamily.bubbleNil (RD := RD) lam).property β).hom.app V) := by
  have hw := (RouqFamily.bubbleNil (RD := RD) lam).property.whisker (u := ob RD lam [l]) (v := [])
    (ok_wd RD lam [l]) (endR_wd RD lam [l]) trivial
  have e := admissibleQuotientMap_whisk (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false
    lam lam (RouqFamily.bubbleNil (RD := RD) lam).property
    (RouqFamily.bubbleNil (RD := RD) lam).property
    (u := ob RD lam [l]) (v := []) (ok_wd RD lam [l]) (endR_wd RD lam [l]) trivial
    (whiskerOK_ob RD lam [l] [] []) β
  unfold aqm
  simp only [NF.bubRU, NF.plcL, ↓reduceDIte, NF.plc, LinearMap.coe_mk, AddHom.coe_mk]
  erw [admissibleQuotientMap_comp (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false _ hw,
    admissibleQuotientMap_comp (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false hw hw,
    admissibleQuotientMap_eqToHom (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false
      (condOb lam [l]) hw (ob_whisker RD lam [l] [] [] [] rfl).symm, e]
  repeat erw [lc_comp_app]
  repeat erw [lift_map₂_app_eq]
  repeat erw [eqToHom_refl]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

/-- **A closed diagram to the left of a strand** acts on `W V` by its action at `W V`, where `W` is
the image of the strand. -/
theorem aqm_bubLU_app (μ : Xw) (l : Letter I)
    (β : End (P.obj (ob RD (KL3.Diagram.wt RD μ [l]) []))) (V : S.obj μ) :
    (aqm S Sc P hrel (condOb μ [l]) (condOb μ [l]) (NF.bubLU P μ l β)).hom.app V =
      (aqm S Sc P hrel (RouqFamily.bubbleNil (RD := RD) (KL3.Diagram.wt RD μ [l] : Xw)).property
          (RouqFamily.bubbleNil (RD := RD) (KL3.Diagram.wt RD μ [l] : Xw)).property β).hom.app
        ((S.model.word _ (wd RD μ [l]) μ (ok_wd RD μ [l]) (endR_wd RD μ [l])).obj.obj V) := by
  have hw := (RouqFamily.bubbleNil (RD := RD) (KL3.Diagram.wt RD μ [l] : Xw)).property.whisker
    (u := ob RD (KL3.Diagram.wt RD μ [l]) []) (v := wd RD μ [l]) trivial rfl (ok_wd RD μ [l])
  have e := admissibleQuotientMap_whisk (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false
    _ _ (RouqFamily.bubbleNil (RD := RD) (KL3.Diagram.wt RD μ [l] : Xw)).property
    (RouqFamily.bubbleNil (RD := RD) (KL3.Diagram.wt RD μ [l] : Xw)).property
    (u := ob RD (KL3.Diagram.wt RD μ [l]) []) (v := wd RD μ [l]) trivial rfl (ok_wd RD μ [l])
    (whiskerOK_ob RD μ [] [l] []) β
  unfold aqm
  simp only [NF.bubLU, NF.plcL, ↓reduceDIte, NF.plc, LinearMap.coe_mk, AddHom.coe_mk]
  erw [admissibleQuotientMap_comp (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false _ hw,
    admissibleQuotientMap_comp (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false hw hw,
    admissibleQuotientMap_eqToHom (S.genImg Sc) P hrel Signature.IsEven.odd_eq_false
      (condOb μ [l]) hw (ob_whisker RD μ [] [l] [] [] rfl).symm, e]
  repeat erw [lc_comp_app]
  repeat erw [lift_map₂_app_eq]
  repeat erw [eqToHom_refl]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

theorem up_weight (lam : Xw) (i : I) : lam + RD.iX i = KL3.Diagram.wt RD lam [up i] := by
  rw [KL3.Diagram.wt_cons, KL3.Diagram.wt_nil, add_comm]; simp [KL3.Diagram.sh]

/-- **A dot on an upward strand** acts by the dot of the family. -/
theorem aqm_dotsU_one_app (lam : Xw) (i : I) (V : S.obj lam) :
    (aqm S Sc P hrel (condOb lam [up i]) (condOb lam [up i]) (NF.dotsU P lam (up i) 1)).hom.app V =
      (S.dot i (up_weight lam i)).hom.app V := by
  unfold aqm
  rw [NF.dotsU, NF.dg_of (by schain)]
  erw [admissibleQuotientMap_lin, admissibleMap_of]
  dsimp only [admissibleInterp, admissibleChain, coreC, core]
  repeat erw [lc_comp_app]
  repeat erw [eqToHom_refl]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  erw [midK_app]

/-- The `n`-th power of the dot on `E_i V`. -/
def dotPow (lam : Xw) (i : I) (V : S.obj lam) :
    ℕ → ((S.E i (up_weight lam i)).obj.obj V ⟶ (S.E i (up_weight lam i)).obj.obj V)
  | 0 => 𝟙 _
  | n + 1 => dotPow lam i V n ≫ (S.dot i (up_weight lam i)).hom.app V

/-- **`n` dots on an upward strand** act by the `n`-th power of the dot of the family. -/
theorem aqm_dotsU_app (lam : Xw) (i : I) (n : ℕ) (V : S.obj lam) :
    (aqm S Sc P hrel (condOb lam [up i]) (condOb lam [up i]) (NF.dotsU P lam (up i) n)).hom.app V =
      dotPow S lam i V n := by
  induction n with
  | zero =>
    unfold aqm
    rw [NF.dotsU_zero]
    erw [admissibleQuotientMap_id]
    rfl
  | succ n ih =>
    have h1 := aqm_dotsU_one_app S Sc P hrel lam i V
    unfold aqm at ih h1 ⊢
    rw [← NF.dotsU_add]
    erw [admissibleQuotientMap_comp (S.genImg Sc) P hrel
      Signature.IsEven.odd_eq_false _ (condOb lam [up i]), lc_comp_app, ih, h1]
    rfl

/-- **Two dots on an upward strand** act by the square of the dot of the family. -/
theorem aqm_dotsU_two_app (lam : Xw) (i : I) (V : S.obj lam) :
    (aqm S Sc P hrel (condOb lam [up i]) (condOb lam [up i]) (NF.dotsU P lam (up i) 2)).hom.app V =
      (S.dot i (up_weight lam i)).hom.app V ≫ (S.dot i (up_weight lam i)).hom.app V := by
  have h := aqm_dotsU_one_app S Sc P hrel lam i V
  unfold aqm at h ⊢
  rw [show NF.dotsU P lam (up i) 2 = NF.dotsU P lam (up i) 1 ≫ NF.dotsU P lam (up i) 1 from
    (NF.dotsU_add P lam (up i) 1 1).symm]
  erw [admissibleQuotientMap_comp (S.genImg Sc) P hrel
    Signature.IsEven.odd_eq_false _ (condOb lam [up i]), lc_comp_app, h]
  rfl

end Family

end KleshchevMartin
