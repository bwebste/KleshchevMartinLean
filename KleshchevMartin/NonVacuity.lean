/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.Bubble
import KleshchevMartin.AffineA
import KleshchevMartin.MainTheorem
import KleshchevMartin.Converse

/-! # Affine type A instances of `lem:bubble` and `thm:main`

For `e = m + 3 ≥ 3`, the parameters `AffineA.Q` satisfy the hypotheses of the bubble formula
over any nontrivial commutative ring and of both forms of Theorem A over any field. We take
the weights `ϖ₀` and `∑ ϖᵢ`, and `2ϖ₀` for the converse. -/

namespace KleshchevMartin.NonVacuity

/-- The unit leading coefficient condition of `lem:bubble` holds over any commutative ring. -/
example (m : ℕ) (k : Type) [CommRing k] := AffineA.hlead (m := m) k

/-- `lem:bubble` holds for the affine type A data of `AffineA` at every dominant weight: its
hypotheses are satisfiable. -/
example (m : ℕ) (k : Type) [CommRing k] [Nontrivial k] (κ : Fin (m + 3) → ℕ) : True := by
  have _h := fun j β V d x => bubble.{0, 0, 0, 0} (AffineA.hQ (m := m) k) (AffineA.hlead k)
    (AffineA.cyc_monic k κ) AffineA.RD (AffineA.wt κ) (AffineA.wt_cyc k κ) (AffineA.hdeg k) κ
    (AffineA.cyc_eq k κ)
    AffineA.hsl (AffineA.hQlin k) j β V d x
  trivial

/-- `thm:main`, ungraded, for the affine type A data over any field. -/
example (m : ℕ) (k : Type) [Field k] :=
  @theoremA_unconditional m k _ (AffineA.Q k) (AffineA.hQ k) (AffineA.hlead k) (AffineA.hdeg k)
    (AffineA.hQlin k)

/-- `thm:main`, graded, for the affine type A data over any field. -/
example (m : ℕ) (k : Type) [Field k] :=
  @theoremA_graded_unconditional m k _ (AffineA.Q k) (AffineA.hQ k) (AffineA.hlead k) (AffineA.hdeg k)
    (AffineA.hQlin k)

/-- `thm:main`, ungraded, at `Λ = ∑ ϖᵢ`, for the affine type A data over any field. -/
example (m : ℕ) (k : Type) [Field k] :=
  @theoremA_multiplicityFree m k _ (fun _ => 1) (AffineA.Q k) (AffineA.hQ k) (AffineA.hlead k)
    (AffineA.hdeg k) (AffineA.hQlin k) (fun _ => le_rfl)

/-- `thm:main`, graded, at `Λ = ∑ ϖᵢ`, for the affine type A data over any field. -/
example (m : ℕ) (k : Type) [Field k] :=
  @theoremA_graded_multiplicityFree m k _ (fun _ => 1) (AffineA.Q k) (AffineA.hQ k) (AffineA.hlead k)
    (AffineA.hdeg k) (AffineA.hQlin k) (fun _ => le_rfl)

/-- The converse to `thm:main` at `Λ = 2ϖ₀`, for the affine type A data over any field. -/
example (m : ℕ) (k : Type) [Field k] :=
  exists_nonsplit_selfExtension (AffineA.Q (m := m) k) (κ := fun i => if i = 0 then 2 else 0)
    (i := 0) (by simp)

end KleshchevMartin.NonVacuity
