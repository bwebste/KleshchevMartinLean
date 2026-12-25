/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Imports

/-!
# Bubbles acting on cyclotomic modules

The Cautis–Lauda presentation acts on the weight spaces of the cyclotomic KLR algebras
(`cyclotomicPresCL`, Kang–Kashiwara, arXiv:1102.4677v4, Thm. 5.2 and Brundan,
arXiv:1501.00350v1, Main Theorem). For `lem:bubble` and `lem:truncation`, `cycBubble x`
uses `TwoRep.RouqFamily.bubbleHom` to send a closed diagram in region `x` to a natural
endomorphism of the identity functor on the weight space at `x`. The theorem `cycBubble_cwL`
identifies its value on each clockwise bubble, including fake bubbles.

Ellis's weight of a block `β` is `x = Σ_{i∈β} i_X - Λ`, the negative of the paper's
`λ = Λ - β`. Thus `globalE` is induction (the paper's `F_i`) and `globalF` is restriction
(the paper's `E_i`). The paper's anticlockwise bubble in region `λ` corresponds to
`cwL x i m` in these conventions, up to the normalization signs of Brundan–Savage–Webster
(arXiv:1907.11988v2, §3.4).
-/

open Categorification Categorification.KLR Categorification.KLR.CyclotomicAction CategoryTheory
open Categorification.KL3.Diagram QuantumGroup UDot StringDiagrams Bicategory

universe u v w u₁

namespace KleshchevMartin

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  {C : CartanDatum I} {X Y : Type u₁} [AddCommGroup X] [AddCommGroup Y]
  (RD : UDot.WeightDatum C X Y) (Λ : X)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

/-- The action of the endomorphisms of `1_x` (closed diagrams in the region `x`) on the weight
space at `x` of the cyclotomic family. -/
noncomputable def cycBubble (x : X) :
    LEnd RD k (ob RD x []) →+*
      End (𝟙 ((cyclotomicFamily.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).obj x)) :=
  (cyclotomicFamily.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).bubbleHom
    (cyclotomicScalars hQ hlead RD hdeg) x

/-- In `lem:bubble`, the clockwise bubble with label `m ∈ ℤ` acts as the local `ccw` bubble of the family
(`TwoRep.RouqFamily.bubble_cwL`). -/
theorem cycBubble_cwL (i : I) {x₀ x x₁ : X} (h₁ : x₀ + RD.iX i = x) (h₂ : x + RD.iX i = x₁)
    (m : ℤ) :
    cycBubble.{u, v, w} hQ hlead ha RD Λ hΛ hdeg x (cwL RD k x i m) =
      ((cyclotomicFamily.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).loc i h₁ h₂).ccw m :=
  (cyclotomicFamily.{u, v, w} hQ hlead ha RD Λ hΛ hdeg).bubble_cwL
    (cyclotomicScalars hQ hlead RD hdeg) i h₁ h₂ m

end KleshchevMartin
