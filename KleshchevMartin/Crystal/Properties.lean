/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.AffineA
import KleshchevMartin.Bubbles.Central
import KleshchevMartin.Crystal.Basic
import KleshchevMartin.Crystal.DividedAdjunction
import Mathlib.RingTheory.Jacobson.Radical

/-! # Crystal properties H1–H4

The properties of the crystal on simple modules that the proof of Theorem A uses, in the form it uses them:
Brundan–Davidson's crystal theorem (H1–H3) and Stembridge's axiom for adjacent colours (H4), for affine A
at any dominant weight `Λ = ∑ κᵢ ϖᵢ`. Brundan–Davidson assume an algebraically
closed field. Base change justifies the statements over any field because KLR simples
are absolutely irreducible (Khovanov–Lauda I, Cor. 3.19). All comparisons of modules in different presentations are
up to isomorphism of families. Restriction to power zero extends by zero, independently
of the colour (we use 0 in the definition of represented).
-/

open CategoryTheory Limits Categorification KLR
open KleshchevMartin.DividedPowers KleshchevMartin.Crystal

namespace KleshchevMartin
noncomputable section

open AffineA (RD wt cyc)

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)

/-- The head is the quotient by the intersection of maximal submodules. -/
def head {R : Type v} [Ring R] (M : ModuleCat.{v} R) : ModuleCat.{v} R :=
  ModuleCat.of R (M ⧸ Module.jacobson R M)

/-- Take the head in each block. -/
def familyHead (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ) := fun x b => head (M x b)

/-- Crystal lowering by the head of induction (Ellis's globalE). -/
def fTilde (j : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ) :=
  familyHead ((induction Q (cyc k κ) RD (wt κ) j).obj M)

/-- A block representative of a family, satisfying a prescribed property. -/
def represented (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (p : ∀ β : Multiset I, ModuleCat.{v} (B β) → Prop) : Prop :=
  ∃ (β : Multiset I) (D : ModuleCat.{v} (B β)),
    Nonempty (M ≅ restrictPow RD (wt κ) 0 D 0) ∧ p β D

/-- Polynomial action of the coefficients of pᵢ on a block.
The signs of the elementary generators do not affect the generated k-algebra. -/
def polynomialAction (i : I) {β : Multiset I} (P : ModuleCat.{v} (B β)) : Prop :=
  ∀ f : P ⟶ P, ∃ c ∈ Algebra.adjoin k (Set.range (z k Q (cyc k κ) β i)),
    ∀ x : P, f x = c • x

variable (κ Q)

/-- Literature inputs for the paper's crystal and splitting arguments. -/
structure CrystalProperties (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat) : Prop where
  /-- H1, paper thm:crystal(1). Brundan–Davidson, *Categorical actions and crystals*, arXiv:1603.08938v2, Thm 4.31, parts (3), (4)
  and their `F`-versions; `φ ≥ 0` is the `sl₂`-string property. -/
  h1 : ∀ (i : I) (β : Multiset I) (D : ModuleCat.{v} (B β)), IsSimpleModule (B β) D →
    let e := eps RD (wt κ) i D
    let p := phi RD (wt κ) i D
    let M := restrictPow RD (wt κ) i D 0
    0 ≤ p ∧
    represented ((dividedE Q (cyc k κ) RD (wt κ) i e).obj M)
      (fun γ U => IsSimpleModule (B γ) U ∧ eps RD (wt κ) i U = 0 ∧ phi RD (wt κ) i U = e + p) ∧
    represented ((dividedF Q (cyc k κ) RD (wt κ) i p.toNat).obj M)
      (fun γ V => IsSimpleModule (B γ) V ∧ (eps RD (wt κ) i V : ℤ) = e + p ∧ phi RD (wt κ) i V = 0)
  /-- H2, used in paper prop:splitting. Brundan–Davidson, *Categorical actions and crystals*, arXiv:1603.08938v2, Thm 4.31(3),(5), `F`-version, restricted
  to `ε_i U = 0`: simple head, and endomorphisms are the symmetric polynomials in the new dots. -/
  h2 : ∀ (i : I) (β : Multiset I) (U : ModuleCat.{v} (B β)), IsSimpleModule (B β) U →
    eps RD (wt κ) i U = 0 → ∀ m : ℕ, (m : ℤ) ≤ phi RD (wt κ) i U →
    let P := (dividedF Q (cyc k κ) RD (wt κ) i m).obj (restrictPow RD (wt κ) i U 0)
    represented (familyHead P) (fun γ V => IsSimpleModule (B γ) V) ∧
      ∀ x b, polynomialAction i (P x b)
  /-- H3, paper thm:crystal(3). Brundan–Davidson, *Categorical actions and crystals*, arXiv:1603.08938v2, Thm 4.31(2),(3), `F`-version.
  Stated for every `r`: beyond `φ_j D` both sides vanish. -/
  h3 : ∀ (j : I) (β : Multiset I) (D : ModuleCat.{v} (B β)), IsSimpleModule (B β) D →
    ∀ r : ℕ, let M := restrictPow RD (wt κ) j D 0
    Nonempty (familyHead ((dividedF Q (cyc k κ) RD (wt κ) j r).obj M) ≅ (fTilde j)^[r] M)
  /-- H4, paper eq:stembridge. Stembridge, *A local characterization of simply-laced crystals*
  (Trans. AMS 2003), (P3)/(P4) for `B(Λ)`, transported to modules by the crystal isomorphism of
  Brundan–Davidson, *Categorical actions and crystals*, arXiv:1603.08938v2, Cor. 4.35, or Lauda–Vazirani. -/
  h4 : ∀ (i j : I) (β : Multiset I) (D : ModuleCat.{v} (B β)), IsSimpleModule (B β) D →
    RD.pair (RD.iY i) (RD.iX j) = -1 →
    let N := fTilde j (restrictPow RD (wt κ) j D 0)
    ¬ IsZero N → represented N (fun _ V =>
      Xor (eps RD (wt κ) i V + 1 = eps RD (wt κ) i D ∧ phi RD (wt κ) i V = phi RD (wt κ) i D)
          (eps RD (wt κ) i V = eps RD (wt κ) i D ∧ phi RD (wt κ) i V = phi RD (wt κ) i D + 1))

end
end KleshchevMartin
