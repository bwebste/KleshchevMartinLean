/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.CycSlides
import Categorification.TwoRep.RouqCurlSums

/-!
# Truncation of the bubble series

We prove both parts of `lem:truncation` for an object killed by restriction.
The vanishing cup bounds the degree of the bubble series. The curl relation then
shows that the reversed bubble polynomial annihilates the dot on induction.
-/

open Categorification Categorification.KLR Categorification.KLR.CyclotomicAction
open CategoryTheory Bicategory Limits Categorification.TwoRep
open Categorification.KL3.Diagram QuantumGroup Polynomial

namespace KleshchevMartin

section Local
universe w v u

variable {K : Type w} [CommRing K] {a b c : LinearCat.{w, v, u} K}
  {E₁ : a ⟶ b} {R₁ : b ⟶ a} {E₂ : b ⟶ c} {R₂ : c ⟶ b}
  {adj₁ : E₁ ⊣ R₁} {adj₂ : E₂ ⊣ R₂} {x₁ : E₁ ⟶ E₁} {x₂ : E₂ ⟶ E₂}
  {τ : E₁ ≫ E₂ ⟶ E₁ ≫ E₂} {h : ℤ}

private theorem cup_zero (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (V : b)
    (hV : IsZero (R₁.obj.obj V)) : L.cupL.hom.app V = 0 :=
  (E₁.obj.map_isZero hV).eq_of_tgt _ _

private theorem curl_zero (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (V : b)
    (hV : IsZero (R₁.obj.obj V)) :
    ∑ d ∈ Finset.range (-h + 1).toNat,
      E₂.obj.map ((L.ccw (h - 1 + d)).hom.app V) ≫
        (powComp x₂ (-h - d).toNat).hom.app V = 0 := by
  have e := congrArg (lcApp E₂ E₂ V) L.curlG_bubble_sum
  rw [map_neg, map_sum] at e
  change (curlG L.cupL adj₁.counit τ).hom.app V = _ at e
  unfold curlG at e
  simp only [lc_comp_app] at e
  change 𝟙 _ ≫ E₂.obj.map (L.cupL.hom.app V) ≫ _ = _ at e
  erw [cup_zero L V hV, Functor.map_zero, Limits.zero_comp, Limits.comp_zero, eq_comm, neg_eq_zero] at e
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun d _ => ?_
  change _ = (𝟙 _ ≫ E₂.obj.map ((L.ccw (h - 1 + d)).hom.app V) ≫ 𝟙 _) ≫ _
  erw [Category.id_comp, Category.comp_id]


end Local

universe u v w u₁
variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k] [Nontrivial k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → k[X]}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

variable (j : I) (β : Multiset I)
  (V : weightSpace.{u, v, w} Q a RD Λ (blockWeight RD Λ β))

local notation "μ" => blockWeight RD Λ β
local notation "Hj" => RD.pair (RD.iY j) μ

omit [Nontrivial k] in
/-- Paper `lem:truncation`, Brundan–Savage–Webster arXiv:1907.11988v2,
Lemma 5.1(1) with polynomial 1. The bubble series has constant term one and degree at most -Hj. -/
theorem truncation_bubbles
    (hV : IsZero ((globalF Q a RD Λ j (sub_add_cancel μ _)).obj.obj V)) :
    let b := fun d : ℕ => (cycBubble.{u, v, w} hQ hlead ha RD Λ hΛ hdeg μ
      (cwL RD k μ j (Hj - 1 + d))).hom.app V
    b 0 = 𝟙 V ∧ ∀ d : ℕ, -Hj < d → b d = 0
    := by
  let L := (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).loc j (sub_add_cancel μ _) (up_weight μ j)
  dsimp only
  constructor
  · rw [Nat.cast_zero, add_zero, cycBubble_cwL hQ hlead ha RD Λ hΛ hdeg j
      (sub_add_cancel μ _) (up_weight μ j)]
    have e : L.ccw (Hj - 1) = 𝟙 _ := by
      by_cases hp : 0 < Hj
      · exact L.ccw_self hp
      · exact L.ccw_of_neg_of_eq (by omega) rfl
    rw [e]
    rfl
  · intro d hd
    erw [cycBubble_cwL hQ hlead ha RD Λ hΛ hdeg j (sub_add_cancel μ _) (up_weight μ j),
      L.ccw_of_nonneg (by omega), lc_comp_app, cup_zero L V hV, Limits.zero_comp]

omit [Nontrivial k] in
/-- Paper `lem:truncation`, Brundan–Savage–Webster arXiv:1907.11988v2,
Lemma 5.1(1) with polynomial 1. The reversed bubble polynomial kills the induction dot. -/
theorem truncation_dot
    (hV : IsZero ((globalF Q a RD Λ j (sub_add_cancel μ _)).obj.obj V)) :
    ∑ d ∈ Finset.range (-Hj + 1).toNat,
      ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).E j (up_weight μ j)).obj.map
        ((cycBubble.{u, v, w} hQ hlead ha RD Λ hΛ hdeg μ
          (cwL RD k μ j (Hj - 1 + d))).hom.app V) ≫
        dotPow (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg) μ j V (-Hj - d).toNat = 0
    := by
  let L := (cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).loc j (sub_add_cancel μ _) (up_weight μ j)
  refine Eq.trans ?_ (curl_zero L V hV)
  refine Finset.sum_congr rfl fun d _ => ?_
  erw [cycBubble_cwL hQ hlead ha RD Λ hΛ hdeg j (sub_add_cancel μ _) (up_weight μ j)]
  refine congrArg (fun z => _ ≫ z) ?_
  generalize (-Hj - (d : ℤ)).toNat = n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => z ≫ ((cycFam.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).dot j (up_weight μ j)).hom.app V) ih

end KleshchevMartin
