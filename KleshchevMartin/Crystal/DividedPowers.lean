/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.CyclotomicAction.GlobalFamily
import Categorification.CategoryTheory.PiAbelian
import Categorification.Sl2Categorification.DividedPowers
import Categorification.Sl2Categorification.DualNilHecke

/-!
# Divided powers for cyclotomic modules

For the divided powers in `prop:splitting`, take the product over weights so induction
becomes an endofunctor. We use the components of `cyclotomicFamily` directly, since
the one-colour relations need none of the polynomial conditions for mixed inversion.
-/

open CategoryTheory Limits Categorification Sl2 KLR KLR.CyclotomicAction TwoRep

namespace KleshchevMartin.DividedPowers

noncomputable section

universe u v w t

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
  {C : QuantumGroup.CartanDatum I} {X Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X) (i : I)

/-- Families of cyclotomic modules over all weights. -/
abbrev Modules := ∀ x : X, ∀ β : WeightBlocks RD Λ x,
  ModuleCat.{max (max u v) w} (CycKLR k Q a β.1)

/-- The paper's induction F, with output at weight x. -/
def induction : Modules.{u,v,w,t} Q a RD Λ ⥤ Modules.{u,v,w,t} Q a RD Λ where
  obj M x := (globalE.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj.obj (M (x - RD.iX i))
  map f x := (globalE.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj.map (f (x - RD.iX i))
  map_id _ := funext fun x => (globalE.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj.map_id _
  map_comp _ _ := funext fun x => (globalE.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj.map_comp _ _

instance : (induction.{u,v,w,t} Q a RD Λ i).Additive where
  map_add := funext fun x => (globalE.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj.map_add

private def dotEnd : End (induction.{u,v,w,t} Q a RD Λ i) where
  app M x := (globalDot.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).hom.app (M _)
  naturality _ _ f := funext fun x =>
    (globalDot.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).hom.naturality (f _)

private def crossEnd : End ((induction.{u,v,w,t} Q a RD Λ i) ⋙ (induction.{u,v,w,t} Q a RD Λ i)) where
  app M x := (globalCross.{u,v,w} Q a RD Λ i i (sub_add_cancel (x - RD.iX i) _)
    (sub_add_cancel x _) (sub_add_cancel _ _) (sub_add_cancel _ _)).hom.app (M _)
  naturality _ _ f := funext fun x =>
    (globalCross.{u,v,w} Q a RD Λ i i (sub_add_cancel (x - RD.iX i) _)
      (sub_add_cancel x _) (sub_add_cancel _ _) (sub_add_cancel _ _)).hom.naturality (f _)

private lemma stripBraid {D : Type*} [Category* D] {A : D} (b c : A ⟶ A)
    (h : c ≫ (𝟙 A ≫ b ≫ 𝟙 A) ≫ c =
      (𝟙 A ≫ b ≫ 𝟙 A) ≫ c ≫ (𝟙 A ≫ b ≫ 𝟙 A)) :
    b ≫ c ≫ b = c ≫ b ≫ c := by
  simpa using h.symm

/-- One-colour action for `prop:splitting` (Brundan, arXiv:1501.00350v1, (1.2)–(1.4)).
Ellis's Sl2 strand zero is innermost. Thus its first slide subtracts the terms of
`globalCross_slide_left_self` in reverse order. Negate the dot to compensate. -/
def inductionData : NilHeckeData (induction.{u,v,w,t} Q a RD Λ i) where
  X := -dotEnd Q a RD Λ i
  T := crossEnd Q a RD Λ i
  T_mul_T := by
    refine NatTrans.ext (funext fun M => funext fun x => ?_)
    exact congrArg (fun z => z.hom.app (M _))
      (globalCross_sq.{u,v,w} Q a RD Λ i (sub_add_cancel (x - RD.iX i) _) (sub_add_cancel x _))
  braid := by
    refine NatTrans.ext (funext fun M => funext fun x => ?_)
    have h := globalCross_sameBraid.{u,v,w} Q a RD Λ i
      (sub_add_cancel (x - RD.iX i - RD.iX i) _) (sub_add_cancel (x - RD.iX i) _)
      (sub_add_cancel x _)
    exact stripBraid _ _ (congrArg (fun z => z.hom.app (M _)) h)
  x_T_sub := by
    rw [NilHeckeData.wR_neg, NilHeckeData.wL_neg, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub]
    refine NatTrans.ext (funext fun M => funext fun x => ?_)
    have h := globalCross_slide_left_self.{u,v,w} Q a RD Λ i
      (sub_add_cancel (x - RD.iX i) _) (sub_add_cancel x _)
    exact congrArg (fun z => z.hom.app (M _)) h
  T_x_sub := by
    rw [NilHeckeData.wR_neg, NilHeckeData.wL_neg, neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub]
    refine NatTrans.ext (funext fun M => funext fun x => ?_)
    have h := globalCross_slide_right_self.{u,v,w} Q a RD Λ i
      (sub_add_cancel (x - RD.iX i) _) (sub_add_cancel x _)
    exact congrArg (fun z => z.hom.app (M _)) h

private def piAdj {J : Type*} {A B : J → Type*} [∀ j, Category* (A j)] [∀ j, Category* (B j)]
    {P : ∀ j, A j ⥤ B j} {R : ∀ j, B j ⥤ A j} (h : ∀ j, P j ⊣ R j) :
    Functor.pi P ⊣ Functor.pi R where
  unit :=
    { app := fun M j => (h j).unit.app (M j)
      naturality := fun _ _ f => funext fun j => (h j).unit.naturality (f j) }
  counit :=
    { app := fun M j => (h j).counit.app (M j)
      naturality := fun _ _ f => funext fun j => (h j).counit.naturality (f j) }
  left_triangle_components M := funext fun j => (h j).left_triangle_components (M j)
  right_triangle_components M := funext fun j => (h j).right_triangle_components (M j)

private abbrev space (x : X) := ∀ β : WeightBlocks RD Λ x,
  ModuleCat.{max (max u v) w} (CycKLR k Q a β.1)

private def shift :=
  Pi.equivalenceOfEquiv (space.{u,v,w,t} Q a RD Λ) (Equiv.subRight (RD.iX i))

/-- Restriction on families, reindexing back after applying globalF. -/
def restriction : Modules.{u,v,w,t} Q a RD Λ ⥤ Modules.{u,v,w,t} Q a RD Λ :=
  Functor.pi (fun x => (globalF.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj) ⋙
    (shift Q a RD Λ i).functor

/-- The adjunction for ordinary powers of degree one in `prop:splitting`,
using the block adjunction underlying `globalAdj` at every weight. -/
def indRes : induction.{u,v,w,t} Q a RD Λ i ⊣ restriction.{u,v,w,t} Q a RD Λ i :=
  (shift.{u,v,w,t} Q a RD Λ i).symm.toAdjunction.comp
    (piAdj (A := fun x => space.{u,v,w,t} Q a RD Λ (x - RD.iX i))
      (B := space.{u,v,w,t} Q a RD Λ)
      (P := fun x => (globalE Q a RD Λ i (sub_add_cancel x _)).obj)
      (R := fun x => (globalF Q a RD Λ i (sub_add_cancel x _)).obj)
      fun x => blockAdjunction (blockSucc RD Λ i (sub_add_cancel x _))
        fun _ _ hβ => indResAdj Q a i (blockSucc_eq RD Λ i hβ))

/-- The restriction action for `prop:splitting` by Ellis's dual construction
(Chuang–Rouquier, arXiv:math/0407205v2, §5.2.1). -/
def restrictionData : NilHeckeData (restriction.{u,v,w,t} Q a RD Λ i) :=
  (inductionData Q a RD Λ i).dual (indRes Q a RD Λ i)

instance : (restriction.{u,v,w,t} Q a RD Λ i).Additive :=
  (indRes Q a RD Λ i).right_adjoint_additive

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Image of a natural endomorphism, with maps induced by naturality. -/
def imageFunctor {D : Type*} [Category* D] [Abelian D] {P : D ⥤ D}
    (e : End P) : D ⥤ D :=
  (show D ⥤ Arrow D from
    { obj := fun M => Arrow.mk (e.app M)
      map := fun f => Arrow.homMk (P.map f) (P.map f) (e.naturality f)
      map_id := by intro M; ext <;> simp
      map_comp := by intro M N U f g; ext <;> simp }) ⋙ Limits.im

-- The integral nilHecke splitting works over any coefficient ring.

/-- Divided induction in `prop:splitting` (Chuang–Rouquier, arXiv:math/0407205v2, §5.2.1). -/
def dividedF (m : ℕ) : Modules.{u,v,w,t} Q a RD Λ ⥤ Modules.{u,v,w,t} Q a RD Λ :=
  imageFunctor ((inductionData Q a RD Λ i).γ (k := ℤ) m
    ⟨NilHecke.idemNH ℤ m, NilHecke.idemNH_mem⟩)

theorem dividedF_obj (m : ℕ) (M : Modules.{u,v,w,t} Q a RD Λ) :
    (dividedF Q a RD Λ i m).obj M = (inductionData Q a RD Λ i).divObj ℤ m M := rfl

/-- Factorial decomposition for induction in `prop:splitting`
(Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13, nilHecke form). -/
theorem exists_iso_biproduct_dividedF (m : ℕ) (M : Modules.{u,v,w,t} Q a RD Λ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = m.factorial ∧
      Nonempty ((⨁ fun _ : J => (dividedF Q a RD Λ i m).obj M) ≅
        (Epow (induction Q a RD Λ i) m).obj M) :=
  (inductionData Q a RD Λ i).exists_iso_biproduct_divObj ℤ m M

/-- Divided restriction in `prop:splitting` (Chuang–Rouquier, arXiv:math/0407205v2, §5.2.1). -/
def dividedE (m : ℕ) : Modules.{u,v,w,t} Q a RD Λ ⥤ Modules.{u,v,w,t} Q a RD Λ :=
  imageFunctor ((restrictionData Q a RD Λ i).γ (k := ℤ) m
    ⟨NilHecke.idemNH ℤ m, NilHecke.idemNH_mem⟩)

theorem dividedE_obj (m : ℕ) (M : Modules.{u,v,w,t} Q a RD Λ) :
    (dividedE Q a RD Λ i m).obj M = (restrictionData Q a RD Λ i).divObj ℤ m M := rfl

/-- Factorial decomposition for restriction in `prop:splitting`
(Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13, nilHecke form). -/
theorem exists_iso_biproduct_dividedE (m : ℕ) (M : Modules.{u,v,w,t} Q a RD Λ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = m.factorial ∧
      Nonempty ((⨁ fun _ : J => (dividedE Q a RD Λ i m).obj M) ≅
        (Epow (restriction Q a RD Λ i) m).obj M) :=
  (restrictionData Q a RD Λ i).exists_iso_biproduct_divObj ℤ m M

end

end KleshchevMartin.DividedPowers
