/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.SymmetricFactorization
import KleshchevMartin.Crystal.TwoColour
import KleshchevMartin.Crystal.Heads

/-! # The two-colour rule for cyclotomic modules -/

open CategoryTheory Limits Categorification KLR KLRAlgebra CyclotomicAction

namespace KleshchevMartin

open AffineA (RD wt cyc)
open Crystal HBridge

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)

/-- H4, paper `eq:stembridge`, the adjacent-colour case of Stembridge
(Trans. AMS 355, 2003), (P3)/(P4). We transfer the two-colour bound for the
operators of Khovanov–Lauda I (arXiv:0803.4121v2), §3.2, Lemma 3.15. -/
theorem h4_of (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat) :
    ∀ (i j : I) (β : Multiset I) (D : ModuleCat.{v} (B β)), IsSimpleModule (B β) D →
    RD.pair (RD.iY i) (RD.iX j) = -1 →
    let N := fTilde j (restrictPow RD (wt κ) j D 0)
    ¬ IsZero N → represented N (fun _ V =>
      Xor (eps RD (wt κ) i V + 1 = eps RD (wt κ) i D ∧ phi RD (wt κ) i V = phi RD (wt κ) i D)
          (eps RD (wt κ) i V = eps RD (wt κ) i D ∧ phi RD (wt κ) i V = phi RD (wt κ) i D + 1)) := by
  -- Keep the standing parameters of CrystalProperties. Adjacency fixes the exponent in hQlin.
  have _ := hdeg
  intro i j β D hD adj N hn
  obtain ⟨V, hV, iso, ⟨e⟩⟩ := HHeads.fTilde_crystalF hQ hlead hQlin D j hn
  refine ⟨β + {j}, V, ?_, ?_⟩
  · exact iso
  have hij : i ≠ j := by
    rintro rfl
    rw [RD.pair_iY_iX_self] at adj
    contradiction
  obtain ⟨c, hc, hlin⟩ := hQlin i j hij
  rw [adj, neg_neg, Int.toNat_one, pow_one] at hlin
  obtain ⟨hp, hp'⟩ := factorization_of_symm Q hQ fun a b h => isUnit_of_leadConst (hlead a b h)
  have := pull_finite hlead D
  have := IsSimpleModule.nontrivial (B β) D
  have := IsSimpleModule.nontrivial (B (β + {j})) V
  have heps : eps RD (wt κ) i V ∈ ({eps RD (wt κ) i D - 1, eps RD (wt κ) i D} : Set ℕ) := by
    rw [eps_eq_epsI V i, eps_eq_epsI D i, ← epsI_congr e]
    exact H4Rank2.epsI_crystalF_mem (KLRMod.mem_singleton_eq j) hp hp' hij
      ⟨c, hc, hlin⟩ (pull_nil hQlin D) (Multiset.card_singleton j)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at heps
  have hw : blockWeight RD (wt κ) (β + {j}) = blockWeight RD (wt κ) β + RD.iX j := by
    rw [add_comm β, blockWeight_cons]
  simp only [Xor, phi, hw, map_neg, map_add, adj]
  omega

end KleshchevMartin
