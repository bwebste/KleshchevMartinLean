/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Bridge.Conventions
import BrundanKleshchev.Quiver
import KleshchevMartin.AffineA

/-!
# BK's quiver satisfies the standing conditions of Kleshchev–Martin's Theorem A

For `e = m + 3 ≥ 3`, BK's polynomials `BrundanKleshchev.Quiver.Q` (at `e = (m + 1) + 2`) are the
cyclically oriented `bkQ` of `BrundanKleshchev.Bridge.Conventions` (`quiverQ_eq_bkQ`), so they
satisfy the four standing conditions of `KleshchevMartin`'s Theorem A
(`KleshchevMartin.theoremA_unconditional`): `KLRSymm`, unit leading coefficients, degrees given by
the Cartan matrix of the `e`-cycle, and the form `C c * (X 0 - X 1) ^ (-a_{jl})`.  BK's cyclotomic
polynomials `Quiver.a` are `KleshchevMartin`'s `AffineA.a` by definition;
`KleshchevMartinConjecture.MainTheorem` switches between them with `show`.

`KleshchevMartin`'s `AffineA` and BK's copy `BrundanKleshchev.AffineA` are the same definitions in
two namespaces, so the conditions proved in `Bridge.Conventions` apply by unfolding.
-/

open Categorification Categorification.KLR Polynomial

noncomputable section

namespace KleshchevMartinConjecture

variable {m : ℕ} (k : Type*) [CommRing k]

/-- For `e ≥ 3`, BK09 (1.14) as stated in `BrundanKleshchev.Quiver` is the cyclically oriented
`bkQ`: no two residues are joined in both directions. -/
theorem quiverQ_eq_bkQ :
    BrundanKleshchev.Quiver.Q (m := m + 1) k = BrundanKleshchev.bkQ (m := m) k := by
  funext i j
  have hij : j = i + 1 → i = j + 1 → False := by
    rintro rfl h
    have h2 : (1 + 1 : Fin (m + 3)) = 0 :=
      (add_left_cancel (show i + 0 = i + (1 + 1) by rw [add_zero, ← add_assoc]; exact h)).symm
    have := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [BrundanKleshchev.Quiver.Q, BrundanKleshchev.Quiver.arrows, BrundanKleshchev.bkQ]
  by_cases hd : i = j
  · simp only [ite_eq_left hd]
  by_cases h1 : j = i + 1
  · simp only [ite_eq_right hd, ite_eq_left h1, ite_eq_right (hij h1), pow_one, pow_zero, mul_one]
  by_cases h2 : i = j + 1
  · simp only [ite_eq_right hd, ite_eq_right h1, ite_eq_left h2, pow_one, pow_zero, one_mul]
  simp only [ite_eq_right hd, ite_eq_right h1, ite_eq_right h2, pow_zero, mul_one]

/-- `KleshchevMartin`'s condition `hQ` for BK's quiver. -/
theorem quiver_hQ : KLRSymm (BrundanKleshchev.Quiver.Q (m := m + 1) k) := by
  rw [quiverQ_eq_bkQ]
  exact BrundanKleshchev.bkQ.hQ k

/-- `KleshchevMartin`'s condition `hlead` for BK's quiver. -/
theorem quiver_hlead (j l : Fin (m + 3)) (h : j ≠ l) : ∃ c : k, IsUnit c ∧
    (polyInY (BrundanKleshchev.Quiver.Q (m := m + 1) k j l)).leadingCoeff = Polynomial.C c := by
  rw [quiverQ_eq_bkQ]
  exact BrundanKleshchev.bkQ.hlead k j l h

/-- `KleshchevMartin`'s condition `hdeg` for BK's quiver. -/
theorem quiver_hdeg [Nontrivial k] (i j : Fin (m + 3)) (h : j ≠ i) :
    ((polyInY (BrundanKleshchev.Quiver.Q (m := m + 1) k j i)).natDegree : ℤ) =
      -(KleshchevMartin.AffineA.RD (m := m)).pair ((KleshchevMartin.AffineA.RD (m := m)).iY i)
        ((KleshchevMartin.AffineA.RD (m := m)).iX j) := by
  rw [quiverQ_eq_bkQ]
  exact BrundanKleshchev.bkQ.hdeg k i j h

/-- `KleshchevMartin`'s condition `hQlin` for BK's quiver. -/
theorem quiver_hQlin (j l : Fin (m + 3)) (h : j ≠ l) : ∃ c : k, IsUnit c ∧
    BrundanKleshchev.Quiver.Q (m := m + 1) k j l = MvPolynomial.C c *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^
        (-(KleshchevMartin.AffineA.RD (m := m)).pair ((KleshchevMartin.AffineA.RD (m := m)).iY j)
          ((KleshchevMartin.AffineA.RD (m := m)).iX l)).toNat := by
  rw [quiverQ_eq_bkQ]
  exact BrundanKleshchev.bkQ.hQlin k j l h

end KleshchevMartinConjecture
