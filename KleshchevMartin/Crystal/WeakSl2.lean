/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.DividedPowers
import Mathlib.CategoryTheory.Preadditive.Schur
import Categorification.TwoRep.RouqFamilyPi
import Categorification.TwoRep.LinFunBiproduct

/-!
# Weights and adjunction for cyclotomic module families

For `thm:crystal`, we show that induction lowers the `i`-weight by two and assemble
the adjunction with restriction on the left over all weights.
-/

open CategoryTheory Limits Categorification Sl2 KLR KLR.CyclotomicAction TwoRep

namespace KleshchevMartin.DividedPowers

noncomputable section

universe u v w t

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
  {C : QuantumGroup.CartanDatum I} {X Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X) (i : I)

variable {Q a RD Λ}

/-- Weight support in `thm:crystal` (Brundan–Davidson, arXiv:1603.08938v2,
Thm. 4.31(1)). Ellis indexes the block of content `β` by `β − Λ`. -/
def HasWeight (M : Modules.{u,v,w,t} Q a RD Λ) (n : ℤ) : Prop :=
  ∀ x, -RD.pair (RD.iY i) x ≠ n → IsZero (M x)

variable {M : Modules.{u,v,w,t} Q a RD Λ} {n : ℤ}

/-- Induction `F_i` lowers the `i`-weight in `thm:crystal` by two. -/
theorem HasWeight.induction (h : HasWeight i M n) :
    HasWeight i ((induction Q a RD Λ i).obj M) (n - 2) := by
  intro x hx
  apply (globalE.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj.map_isZero
  apply h
  rw [map_sub, RD.pair_iY_iX_self]
  omega

open KLRAlgebra.AbsentColour

/-- Restriction is left adjoint to induction in `thm:crystal` (Brundan,
arXiv:1501.00350v1, Thm 4.3), assembled over all weights. -/
def resInd (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (ha : ∀ j, (a j).Monic)
    (hΛ : ∀ j, ((a j).natDegree : ℤ) = RD.pair (RD.iY j) Λ)
    (hdeg : ∀ j l, l ≠ j → ((polyInY (Q l j)).natDegree : ℤ) = -RD.pair (RD.iY j) (RD.iX l)) :
    restriction.{u,v,w,t} Q a RD Λ i ⊣ induction.{u,v,w,t} Q a RD Λ i :=
  let D := fun y => ∀ β : WeightBlocks RD Λ y,
    ModuleCat.{max (max u v) w} (CycKLR k Q a β.val)
  (TwoRep.Adjunction.piFamily (C := D) (D := fun x => D (x - RD.iX i))
    (F := fun x => (globalF.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj)
    (G := fun x => (globalE.{u,v,w} Q a RD Λ i (sub_add_cancel x _)).obj)
    fun x => LinearCat.toAdjunction
      ((cyclotomicFamily.{u,v,w} hQ hlead ha RD Λ hΛ hdeg).adjL i (sub_add_cancel x _))).comp
    (Pi.equivalenceOfEquiv D (Equiv.subRight (RD.iX i))).toAdjunction

end

end KleshchevMartin.DividedPowers
