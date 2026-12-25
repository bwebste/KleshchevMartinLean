/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.BubbleAction
import KleshchevMartin.Bubbles.Vacuum

/-!
# The bubble formula on the empty block

We prove `lem:bubble` for `β = 0`. For an undeformed cyclotomic
quotient (`a_j = y^n`), on the component at the empty block of any object of the weight space at
`-Λ`, the clockwise bubble of colour `j` and degree `d` (`cwL x j (⟨h_j, x⟩ - 1 + d)`, the
paper's anticlockwise bubble) is the identity for `d = 0` and zero for `d ≥ 1`.  This is the base
of the induction on the number of strands.
-/

open Categorification Categorification.KLR Categorification.KLR.CyclotomicAction CategoryTheory
open Categorification.KL3.Diagram QuantumGroup UDot StringDiagrams Categorification.TwoRep
open Polynomial

universe u v w u₁

namespace KleshchevMartin

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k] [Nontrivial k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → k[X]}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

/-- **`lem:bubble` on the empty block.** -/
theorem cycBubble_cwL_app_zero (j : I) {n : ℕ} (hj : a j = X ^ n)
    (V : weightSpace.{u, v, w} Q a RD Λ (blockWeight RD Λ 0)) (d : ℕ) :
    (cycBubble.{u, v, w} hQ hlead ha RD Λ hΛ hdeg (blockWeight RD Λ 0)
        (cwL RD k (blockWeight RD Λ 0) j
          (RD.pair (RD.iY j) (blockWeight RD Λ 0) - 1 + d))).hom.app V ⟨0, rfl⟩ =
      if d = 0 then 𝟙 _ else 0 := by
  have hh : RD.pair (RD.iY j) (blockWeight RD Λ 0) = -(n : ℤ) := by
    rw [pair_blockWeight_zero RD Λ hΛ j, hj, natDegree_X_pow]
  rw [cycBubble_cwL hQ hlead ha RD Λ hΛ hdeg j (sub_add_cancel _ _) rfl]
  change ((globalLoc.{u, v, w} RD Λ hQ hlead ha hΛ hdeg j (sub_add_cancel _ _) rfl).ccw _).hom.app
    V ⟨0, rfl⟩ = _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [↓reduceIte]
    rw [Nat.cast_zero, add_zero,
      RouqLoc.ccw_of_neg_of_eq (L := globalLoc.{u, v, w} RD Λ hQ hlead ha hΛ hdeg j
        (sub_add_cancel _ _) rfl) (by omega) rfl]
    rfl
  · simp only [show d ≠ 0 by omega, ↓reduceIte]
    refine app_block_eq_zero RD Λ _ V ⟨0, rfl⟩ ?_
    rw [show RD.pair (RD.iY j) (blockWeight RD Λ 0) - 1 + (d : ℤ) = -(n : ℤ) - 1 + d by rw [hh]]
    refine globalLoc_ccw_app_of_vacuum RD Λ hQ hlead ha hΛ hdeg j hj _ rfl _ ?_ hd
    intro β hβ
    have hne : β ≠ ⟨0, rfl⟩ := fun e => hβ (congrArg Subtype.val e)
    unfold blockPart
    rw [Function.update_of_ne hne]
    exact ModuleCat.isZero_of_subsingleton _

end KleshchevMartin
