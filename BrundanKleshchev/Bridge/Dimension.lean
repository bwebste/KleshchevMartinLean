/-
Copyright (c) 2026 Ben Webster, Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.KLR.Dimension
import BrundanKleshchev.Bridge.LevelOne

/-!
# Dimension of the level-one algebra in `KleshchevMartin`'s convention

The generic count `Dimension.finrank_eq_factorial` (`KLR/Dimension.lean`) specialized to
`KleshchevMartin`'s `AffineA` data, `e = m + 3 ≥ 3`.  Not used by the final theorems.
-/

noncomputable section

open Categorification Categorification.KLR KLRAlgebra CycKLR
open Categorification.QuantumGroup Categorification.QuantumGroup.UDot LieLean.QuantumGroup

namespace BrundanKleshchev

/-! ## `KleshchevMartin`'s linear orientation, `e = m + 3`

Each vertex of the simple cycle has two distinct neighbours. The two entries `-1`
in its Cartan column cancel the diagonal entry `2`.
-/

namespace AffineA

variable {m : ℕ}
local notation "I" => Fin (m + 3)
local notation "G" => SimpleGraph.cycleGraph (m + 3)
local notation "C" => CartanDatum.ofGraph G

open MvPolynomial in
/-- For the linear orientation of `KleshchevMartin`, the crossing polynomials
corresponding to BK09 (1.14) satisfy Rouquier's conditions. -/
theorem isRouquierQ (k : Type*) [CommRing k] :
    IsRouquierQ C (Q (m := m) k) where
  symm i j h := (hQ k i j h).symm
  homogeneous i j h := by
    have h₀ := isWeightedHomogeneous_X k ![(2 : ℤ), 2] (0 : Fin 2)
    have h₁ := isWeightedHomogeneous_X k ![(2 : ℤ), 2] (1 : Fin 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
    by_cases e : (G).Adj i j
    · simp [Q, CartanDatum.ofGraph, h, e]
      split
      · exact h₀.sub h₁
      · exact h₁.sub h₀
    · simp [Q, CartanDatum.ofGraph, h, e, isWeightedHomogeneous_one]
  unit_coeff i j h := by
    have hne : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ Finsupp.single 0 1 := by
      intro he
      simpa using DFunLike.congr_fun he 0
    by_cases e : (G).Adj i j
    · by_cases hl : i < j <;>
        norm_num [Q, CartanDatum.dij, CartanDatum.ofGraph, h, e, hl, coeff_X, hne]
    · simp [Q, CartanDatum.dij, CartanDatum.ofGraph, h, e]

theorem sum_cartan (j : I) : ∑ i, A C i j = 0 := by
  have entry (i : I) : A C i j =
      (if i = j then 2 else 0) - (if (G).Adj j i then 1 else 0) := by
    by_cases h : i = j
    · subst i
      simp [A, CartanDatum.ofGraph]
    · by_cases e : (G).Adj j i <;> simp [A, CartanDatum.ofGraph, h, (G).adj_comm i j, e]
  simp_rw [entry]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.sum_filter,
    ← SimpleGraph.neighborFinset_eq_filter]
  simp [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_degree_three_le]

end AffineA

/-- For `KleshchevMartin`'s `AffineA` convention (`e = m + 3 ≥ 3`), the level-one
algebra has dimension `d!` over any field. The equivalence `bkEquiv` in `Conventions`
relates each block to the cyclic orientation of BK09 (1.6)–(1.15). -/
theorem finrank_cycKLRLevelOne (m : ℕ) (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (CycKLRLevelOne m k d) = d.factorial :=
  Dimension.finrank_eq_factorial (Λ := AffineA.n) (AffineA.isRouquierQ k)
    AffineA.sum_cartan (by simp [AffineA.n]) d

end BrundanKleshchev
