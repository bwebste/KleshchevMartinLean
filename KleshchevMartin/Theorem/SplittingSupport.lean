/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.Equiv
import KleshchevMartin.Crystal.Properties
import KleshchevMartin.Theorem.SplittingAPI
import Categorification.KLR.CyclotomicAbsentColour

/-! # Block support for the induction in `thm:main`

We prove the height-zero case, invariance of string lengths under isomorphism,
and the block support needed to present divided powers in `prop:splitting` and
`prop:neighbour`. -/

open CategoryTheory Limits Categorification KLR KLRAlgebra QuantumGroup
open KleshchevMartin.DividedPowers KleshchevMartin.Crystal

namespace KleshchevMartin
noncomputable section

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)

/-- `thm:main`, height zero. `cyclotomicZeroEquiv` identifies the
empty block with the field, so even an arbitrary quotient map splits. -/
theorem zeroBlock_section {J : Type*} [DecidableEq J]
    {P : J → J → MvPolynomial (Fin 2) k} {p : J → Polynomial k}
    {D X : Type*} [AddCommGroup D] [AddCommGroup X]
    [Module (CycKLR k P p 0) D] [Module (CycKLR k P p 0) X]
    (g : X →ₗ[CycKLR k P p 0] D) (hg : Function.Surjective g) :
    ∃ s : D →ₗ[CycKLR k P p 0] X, g.comp s = LinearMap.id := by
  let : Field (CycKLR k P p 0) :=
    (MulEquiv.isField (Field.toIsField k) (cyclotomicZeroEquiv P p).toMulEquiv).toField
  exact g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)

open AffineA (RD wt cyc)
open scoped ZeroObject
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)

/-- Isomorphic modules have isomorphic heads (prop:neighbour). -/
def headIso {R : Type v} [Ring R] {M N : ModuleCat.{v} R} (e : M ≅ N) :
    head M ≅ head N :=
  (Submodule.Quotient.equiv (Module.jacobson R M) (Module.jacobson R N) e.toLinearEquiv
    (Module.map_jacobson_of_ker_le (f := e.toLinearEquiv.toLinearMap)
      e.toLinearEquiv.surjective (by rw [LinearMap.ker_eq_bot.mpr e.toLinearEquiv.injective]; exact bot_le))).toModuleIso

variable {M N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}

/-- Blockwise head invariance in prop:neighbour. -/
def familyHeadIso (e : M ≅ N) : familyHead M ≅ familyHead N :=
  Pi.isoMk fun x => Pi.isoMk fun b => headIso (Pi.isoApp (Pi.isoApp e x) b)

/-- Crystal lowering respects isomorphism in the proof of `thm:main`. -/
def fTildeIso (i : I) (e : M ≅ N) : fTilde i M ≅ fTilde i N :=
  familyHeadIso ((induction Q (cyc k κ) RD (wt κ) i).mapIso e)

variable {β : Multiset (Fin (n + 3))}
variable {D U : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}

/-- Extension by zero and iterated restriction respect isomorphism in `thm:main`. -/
def restrictPowIso (i : I) (e : D ≅ U) (m : ℕ) :
    restrictPow RD (wt κ) i D m ≅ restrictPow RD (wt κ) i U m := by
  unfold restrictPow
  induction m with
  | zero =>
    refine Pi.isoMk fun x => Pi.isoMk fun b => ?_
    change (if h : β = b.val then h ▸ D else (0 : ModuleCat (B b.val))) ≅
      (if h : β = b.val then h ▸ U else (0 : ModuleCat (B b.val)))
    split
    · subst β
      exact e
    · exact Iso.refl _
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Functor.mapIso _ ih

/-- The string length in `thm:main` is independent of the representative. -/
theorem eps_iso (i : I) (e : D ≅ U) : eps RD (wt κ) i D = eps RD (wt κ) i U := by
  unfold eps
  apply congrArg sSup
  ext m
  exact not_congr ⟨fun h => h.of_iso (restrictPowIso i e m).symm,
    fun h => h.of_iso (restrictPowIso i e m)⟩

/-- The induction length in `thm:main` is independent of the representative. -/
theorem phi_iso (i : I) (e : D ≅ U) : phi RD (wt κ) i D = phi RD (wt κ) i U := by
  unfold phi
  rw [eps_iso i e]

open Sl2 KLR.CyclotomicAction TwoRep

/-- The initial block for both divided powers in `thm:main`. -/
theorem placed_support (i : I) (V : ModuleCat.{v} (B β))
    (x : I → ℤ) (b : WeightBlocks RD (wt κ) x) (h : b.val ≠ β) :
    IsZero (restrictPow RD (wt κ) i V 0 x b) := by
  change IsZero (if e : β = b.val then e ▸ V else (0 : ModuleCat (B b.val)))
  rw [dite_eq_right (Ne.symm h)]
  exact isZero_zero _

private abbrev Space (Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k) (x : I → ℤ) :=
  ∀ b : WeightBlocks RD (wt κ) x, ModuleCat.{v} (CycKLR k Q (cyc k κ) b.val)

private lemma transportZero {x y : I → ℤ} (e : x = y) (V : Space Q x)
    (P : Multiset I → Prop) (h : ∀ b, P b.val → IsZero (V b)) :
    ∀ b : WeightBlocks RD (wt κ) y, P b.val →
      IsZero (((Pi.eqToEquivalence (Space Q) e).functor.obj V) b) := by
  subst y
  exact h

private lemma imageZero (f : M ⟶ N) (x : I → ℤ) (b : WeightBlocks RD (wt κ) x)
    (h : IsZero (N x b)) : IsZero (image f x b) := by
  classical
  let p : image f ⟶ image f := fun y d =>
    if d.val = b.val then 𝟙 (image f y d) else 0
  have hp : p = 0 := by
    apply (cancel_mono (image.ι f)).mp
    rw [zero_comp]
    refine funext fun y => funext fun d => ?_
    change (if d.val = b.val then 𝟙 (image f y d) else 0) ≫ image.ι f y d = 0
    split
    · rename_i he
      have hy : y = x := d.property.symm.trans ((congrArg (blockWeight RD (wt κ)) he).trans b.property)
      subst y
      have hd : d = b := Subtype.ext he
      subst d
      exact h.eq_of_tgt _ _
    · apply zero_comp
  apply (IsZero.iff_id_eq_zero _).2
  have he := congrFun (congrFun hp x) b
  change (if b.val = b.val then 𝟙 (image f x b) else 0) = 0 at he
  simpa using he

/-- Block support of divided restriction in prop:splitting. The equality
also forces vanishing if the starting block has too few copies of i. -/
theorem dividedE_support (i : I) (m : ℕ)
    (hM : ∀ x (b : WeightBlocks RD (wt κ) x), b.val ≠ β → IsZero (M x b))
    (x : I → ℤ) (b : WeightBlocks RD (wt κ) x)
    (h : Multiset.replicate m i + b.val ≠ β) :
    IsZero ((dividedE Q (cyc k κ) RD (wt κ) i m).obj M x b) := by
  rw [dividedE_obj]
  unfold NilHeckeData.divObj
  apply imageZero
  change IsZero ((Epow (restriction Q (cyc k κ) RD (wt κ) i) m).obj M x b)
  revert h
  induction m generalizing x with
  | zero => intro h; exact hM x b (by simpa using h)
  | succ m ih =>
    intro h
    let e := sub_add_cancel (x + RD.iX i) (RD.iX i)
    exact transportZero (Q := Q) (add_sub_cancel_right x (RD.iX i))
      ((globalF.{0,v,0} Q (cyc k κ) RD (wt κ) i e).obj.obj
        ((Epow (restriction Q (cyc k κ) RD (wt κ) i) m).obj M (x + RD.iX i)))
      (fun c => Multiset.replicate (m+1) i + c ≠ β) (fun d hd =>
        (resBlock Q (cyc k κ) RD (wt κ) i e d _ rfl).map_isZero
          (ih _ (blockSucc RD (wt κ) i e d) (by
            rw [blockSucc_val, add_left_comm]
            simpa [add_assoc] using hd))) b h

/-- Block support of divided induction in prop:neighbour. -/
theorem dividedF_support (i : I) (m : ℕ)
    (hM : ∀ x (b : WeightBlocks RD (wt κ) x), b.val ≠ β → IsZero (M x b))
    (x : I → ℤ) (b : WeightBlocks RD (wt κ) x)
    (h : b.val ≠ Multiset.replicate m i + β) :
    IsZero ((dividedF Q (cyc k κ) RD (wt κ) i m).obj M x b) := by
  rw [dividedF_obj]
  unfold NilHeckeData.divObj
  apply imageZero
  change IsZero ((Epow (induction Q (cyc k κ) RD (wt κ) i) m).obj M x b)
  revert h
  induction m generalizing x with
  | zero => intro h; exact hM x b (by simpa using h)
  | succ m ih =>
    intro h
    let e := sub_add_cancel x (RD.iX i)
    let V := (Epow (induction Q (cyc k κ) RD (wt κ) i) m).obj M (x - RD.iX i)
    change IsZero ((blockSum (blockSucc RD (wt κ) i e) (indBlock Q (cyc k κ) RD (wt κ) i e)).obj V b)
    rw [blockSum_obj]
    apply (IsZero.iff_id_eq_zero _).2
    refine biproduct.hom_ext' _ _ fun p => ?_
    apply IsZero.eq_of_src
    apply Functor.map_isZero
    apply ih
    intro hp
    apply h
    rw [← p.property, blockSucc_val, hp]
    simp

variable {x : Fin (n + 3) → ℤ} (b : WeightBlocks RD (wt κ) x)

/-- A family supported on one block is its extension by zero (thm:crystal(1)). -/
def supportedIso (h : ∀ y (c : WeightBlocks RD (wt κ) y), c.val ≠ b.val → IsZero (M y c)) :
    M ≅ restrictPow RD (wt κ) 0 (M x b) 0 :=
  Pi.isoMk fun y => Pi.isoMk fun c => by
    by_cases e : c.val = b.val
    · have hy : y = x := c.property.symm.trans ((congrArg (blockWeight RD (wt κ)) e).trans b.property)
      subst y
      have hc : c = b := Subtype.ext e
      subst c
      exact eqToIso (restrictPow_zero_self b _).symm
    · exact (h y c e).iso (placed_support 0 _ y c e)

private lemma supportedIso_naturality (u : M ⟶ N)
    (h : ∀ y (c : WeightBlocks RD (wt κ) y), c.val ≠ b.val → IsZero (M y c))
    (l : ∀ y (c : WeightBlocks RD (wt κ) y), c.val ≠ b.val → IsZero (N y c)) :
    u ≫ (supportedIso b l).hom =
      (supportedIso b h).hom ≫ placedMap (u x b).hom := by
  funext y c
  change u y c ≫ (supportedIso b l).hom y c =
    (supportedIso b h).hom y c ≫ placedMap (u x b).hom y c
  by_cases e : c.val = b.val
  · have hy : y = x := c.property.symm.trans ((congrArg (blockWeight RD (wt κ)) e).trans b.property)
    subst y
    have hc : c = b := Subtype.ext e
    subst c
    rw [placedMap_self]
    simp [supportedIso, eqToIso]
    let d := eqToIso (restrictPow_zero_self b (M x b))
    let t := eqToIso (restrictPow_zero_self b (N x b))
    change u x b ≫ t.inv = d.inv ≫ d.hom ≫ u x b ≫ t.inv
    exact (d.inv_hom_id_assoc _).symm
  · exact (h y c e).eq_of_src _ _

/-- In prop:splitting and prop:neighbour, support and short exactness at the
surviving block give a common presentation with that precise block index. -/
theorem representedExtension_of_support
    (T : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ) ⥤ Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ))
    {X : ModuleCat.{v} (B β)} (f : D →ₗ[B β] X) (g : X →ₗ[B β] D)
    (hd : ∀ y (c : WeightBlocks RD (wt κ) y), c.val ≠ b.val →
      IsZero (T.obj (restrictPow RD (wt κ) 0 D 0) y c))
    (hx : ∀ y (c : WeightBlocks RD (wt κ) y), c.val ≠ b.val →
      IsZero (T.obj (restrictPow RD (wt κ) 0 X 0) y c))
    (hs : IsSimpleModule (B b.val) (T.obj (restrictPow RD (wt κ) 0 D 0) x b))
    (he : SelfExtension (T.map (placedMap f) x b).hom (T.map (placedMap g) x b).hom) :
    representedExtension T f g (fun γ _ _ _ _ _ _ => γ = b.val) :=
  ⟨b.val, _, _, hs, _, _, he, supportedIso b hd, supportedIso b hx,
    supportedIso_naturality b _ hd hx, supportedIso_naturality b _ hx hd, rfl⟩

end
end KleshchevMartin
