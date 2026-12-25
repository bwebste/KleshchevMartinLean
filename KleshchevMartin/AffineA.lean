/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # Affine type A inputs for `lem:bubble`

Write the cycle length as `m + 3`. We choose the sign of each edge by the
linear order on its endpoints. In Ellis's coordinates the second variable
is the outer indeterminate of `polyInY`.
-/

open Categorification Categorification.KLR Categorification.QuantumGroup Polynomial

noncomputable section

namespace KleshchevMartin.AffineA

variable {m : ℕ}
local notation "I" => Fin (m + 3)
local notation "G" => SimpleGraph.cycleGraph (m + 3)

/-- The columns of the cycle Cartan matrix, paired with coordinate evaluations. -/
def RD : UDot.WeightDatum (CartanDatum.ofGraph G)
    (I → ℤ) ((I → ℤ) →+ ℤ) where
  pair := AddMonoidHom.id _
  iX j i := (CartanDatum.ofGraph G).dot i j
  iY i := Pi.evalAddMonoidHom _ i
  pair_iY_iX i j := by
    change (CartanDatum.ofGraph G).dot i j = _
    have hd : (CartanDatum.ofGraph G).dot i i = 2 := by simp [CartanDatum.ofGraph]
    rw [hd, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- Cyclotomic multiplicities at level one. -/
def n (i : I) : ℕ := if i = 0 then 1 else 0

variable (k : Type*) [CommRing k]

/-- Undeformed cyclotomic polynomials. -/
def a (i : I) : k[X] := X ^ n i

/-- The dominant weight `∑ κᵢ ϖᵢ` (`SS:root-crystal-defect`). -/
def wt (κ : I → ℕ) (i : I) : ℤ := κ i

/-- The cyclotomic polynomials `X ^ κᵢ` of the weight `wt κ` (`sec:KLR`). -/
def cyc (κ : I → ℕ) (i : I) : k[X] := X ^ κ i

/-- Pure powers for `lem:bubble`. -/
theorem cyc_eq (κ : I → ℕ) (i : I) : cyc k κ i = X ^ κ i := rfl

/-- Monicity for `lem:bubble`. -/
theorem cyc_monic (κ : I → ℕ) (i : I) : (cyc k κ i).Monic := monic_X_pow _

/-- Highest weight condition for `lem:bubble`. -/
theorem wt_cyc [Nontrivial k] (κ : I → ℕ) (i : I) :
    ((cyc k κ i).natDegree : ℤ) = (RD (m := m)).pair ((RD (m := m)).iY i) (wt κ) := by
  change _ = (κ i : ℤ)
  rw [cyc, natDegree_X_pow]

/-- Simply laced condition for `lem:bubble`. -/
theorem hsl (j l : I) (h : j ≠ l) :
    (RD (m := m)).pair ((RD (m := m)).iY j) ((RD (m := m)).iX l) = 0 ∨
    (RD (m := m)).pair ((RD (m := m)).iY j) ((RD (m := m)).iX l) = -1 := by
  simp [RD, CartanDatum.ofGraph, h, Pi.evalAddMonoidHom]
  exact or_iff_not_imp_left.mpr not_not.mp

/-- KLR parameters with opposite signs on the two orientations of an edge. -/
def Q (i j : I) : MvPolynomial (Fin 2) k :=
  if i = j then 0 else if (G).Adj i j then
    if i < j then MvPolynomial.X 0 - MvPolynomial.X 1
    else MvPolynomial.X 1 - MvPolynomial.X 0
  else 1

/-- Symmetry under swapping variables for `lem:bubble`. -/
theorem hQ : KLRSymm (Q (m := m) k) := by
  intro i j h
  rcases h.lt_or_gt with hl | hl <;>
    simp [Q, h, h.symm, (G).adj_comm j i, hl, hl.not_gt, apply_ite] <;> split <;> simp_all

/-- Unit leading coefficients for `lem:bubble`. -/
theorem hlead (j l : I) (h : j ≠ l) :
    ∃ c : k, IsUnit c ∧ (polyInY (Q k j l)).leadingCoeff = C c := by
  by_cases he : (G).Adj j l
  · by_cases hl : j < l
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      simp [Q, h, he, hl, polyInY]
      rw [← neg_sub, leadingCoeff_neg, leadingCoeff_X_sub_C]
    · exact ⟨1, isUnit_one, by simp [Q, h, he, hl, polyInY]⟩
  · exact ⟨1, isUnit_one, by simp [Q, h, he, polyInY]⟩

/-- Cartan degrees for `lem:bubble`. -/
theorem hdeg [Nontrivial k] (i j : I) (h : j ≠ i) :
    ((polyInY (Q k j i)).natDegree : ℤ) = -(RD (m := m)).pair ((RD (m := m)).iY i) ((RD (m := m)).iX j) := by
  change _ = -(CartanDatum.ofGraph G).dot i j
  by_cases he : (G).Adj j i
  · by_cases hl : j < i
    · simp [Q, h, h.symm, he, he.symm, hl, polyInY, CartanDatum.ofGraph]
      rw [← neg_sub (X : k[X][X]) (C X), natDegree_neg, natDegree_X_sub_C]
    · simp [Q, h, h.symm, he, he.symm, hl, polyInY, CartanDatum.ofGraph]
  · have hi : ¬ (G).Adj i j := fun e => he e.symm
    simp [Q, h, h.symm, he, hi, polyInY, CartanDatum.ofGraph]

/-- Difference powers with unit factors for `lem:bubble`. -/
theorem hQlin (j l : I) (h : j ≠ l) :
    ∃ c : k, IsUnit c ∧ Q k j l = MvPolynomial.C c *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^
        (-(RD (m := m)).pair ((RD (m := m)).iY j) ((RD (m := m)).iX l)).toNat := by
  by_cases he : (G).Adj j l
  · by_cases hl : j < l
    · refine ⟨1, isUnit_one, ?_⟩
      simp [Q, RD, Pi.evalAddMonoidHom, CartanDatum.ofGraph, h, he, hl]
    · refine ⟨-1, isUnit_one.neg, ?_⟩
      simp [Q, RD, Pi.evalAddMonoidHom, CartanDatum.ofGraph, h, he, hl]
  · refine ⟨1, isUnit_one, ?_⟩
    simp [Q, RD, Pi.evalAddMonoidHom, CartanDatum.ofGraph, h, he]

end KleshchevMartin.AffineA
