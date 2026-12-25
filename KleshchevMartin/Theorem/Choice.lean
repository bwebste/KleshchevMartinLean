/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.H4
import KleshchevMartin.Crystal.Words
import KleshchevMartin.Theorem.SplittingSupport

/-! # The choice of `j` in the proof of `thm:main`

Let `D` be simple with a unique active index `i`, and `r = εᵢ(D)`.  Some neighbour `j` of `i` has a word
ending in `j iʳ` supported in `D` (`exists_neighbour`), and then `εᵢ(D') > 0` for
`D' = Fⱼ^{(t)} D`, `t = φⱼ(D)` (`eps_pos_of_word`). -/

open CategoryTheory Limits Categorification KLR KLRAlgebra CyclotomicAction

namespace KleshchevMartin
noncomputable section

open AffineA (RD wt cyc)
open Crystal HBridge Serre

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

local notation "𝒞" => QuantumGroup.CartanDatum.ofGraph (SimpleGraph.cycleGraph (n + 3))

private lemma dot_eq (i j : I) : (𝒞).dot i j = RD.pair (RD.iY i) (RD.iX j) := rfl

private lemma dij_eq {i j : I} : (𝒞).dij i j = (-RD.pair (RD.iY i) (RD.iX j)).toNat := by
  have h : (𝒞).dot i i = 2 := by simp [QuantumGroup.CartanDatum.ofGraph]
  rw [QuantumGroup.CartanDatum.dij, h, ← dot_eq]
  congr 1
  omega

include hQ hQlin in
/-- The parameters of `thm:main` satisfy Rouquier's conditions (arXiv:0812.5023v1, §3.2.3). -/
theorem isRouquierQ : IsRouquierQ (𝒞) Q where
  symm i j h := (hQ i j h).symm
  homogeneous i j h := by
    obtain ⟨c, -, e⟩ := hQlin i j h
    have hi (i : I) : (𝒞).dot i i = 2 := by simp [QuantumGroup.CartanDatum.ofGraph]
    rw [e, hi, hi, dot_eq]
    have w : MvPolynomial.IsWeightedHomogeneous (![2, 2] : Fin 2 → ℤ)
        (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k) 2 :=
      (MvPolynomial.isWeightedHomogeneous_X k _ 0).sub (MvPolynomial.isWeightedHomogeneous_X k _ 1)
    have := (MvPolynomial.isWeightedHomogeneous_C (![2, 2] : Fin 2 → ℤ) c).mul
      (w.pow (-RD.pair (RD.iY i) (RD.iX j)).toNat)
    convert this using 1
    rcases AffineA.hsl i j h with h | h <;> simp [h]
  unit_coeff i j h := by
    obtain ⟨c, hc, e⟩ := hQlin i j h
    rw [e, dij_eq, MvPolynomial.coeff_C_mul]
    rcases AffineA.hsl i j h with h | h
    · simpa [h] using hc
    · rw [h]
      simpa [MvPolynomial.coeff_X, Finsupp.single_left_inj] using hc

variable {β : Multiset (Fin (n + 3))}

include hQlin in
private lemma move {i j : I} (h : j ≠ i) (h₀ : RD.pair (RD.iY j) (RD.iX i) = 0)
    {M : Type v} [AddCommGroup M] [Module k M] [Module (KLRAlgebra k Q β) M]
    [IsScalarTower k (KLRAlgebra k Q β) M] [FiniteDimensional k M] (r : ℕ) (q : List I)
    (hw : wordDim Q β M (q ++ j :: List.replicate r i) ≠ 0) :
    wordDim Q β M ((q ++ List.replicate r i) ++ List.replicate 1 j) ≠ 0 := by
  obtain ⟨c, hc, e⟩ := hQlin j i h
  rw [h₀, neg_zero, Int.toNat_zero, pow_zero, mul_one] at e
  induction r generalizing q with
  | zero => simpa using hw
  | succ r ih =>
    have := ih (q ++ [i]) (by simpa using wordDim_swap h hc e (by simpa [List.replicate_succ] using hw))
    simpa [List.replicate_succ] using this

include hlead hQlin in
/-- A supported word of `D` ends in `j iʳ` for a neighbour `j` of `i`. -/
theorem exists_neighbour {D : ModuleCat.{v} (B β)} [IsSimpleModule (B β) D] {i : I}
    (hw : κ i ≤ 1) (hi : 0 < eps RD (wt κ) i D) (hp : 0 < phi RD (wt κ) i D)
    (only : ∀ j, j ≠ i → eps RD (wt κ) j D = 0) :
    ∃ (j : I) (q : List I), j ≠ i ∧ RD.pair (RD.iY i) (RD.iX j) = -1 ∧
      wordDim Q β (Inflated D) (q ++ j :: List.replicate (eps RD (wt κ) i D) i) ≠ 0 := by
  have := pull_finite hlead D
  have := IsSimpleModule.nontrivial (B β) D
  set r := eps RD (wt κ) i D with hr
  obtain ⟨s, hs, ht⟩ := exists_tailLen_eq_epsI (Q := Q) (ν := β) (i := i) (M := Inflated D)
  rw [← eps_eq_epsI, ← hr] at ht
  obtain ⟨l, hl, rfl⟩ := exists_ofList s
  have hc : β.card = l.length := by rw [← hl, Multiset.coe_card]
  have hle := Seq.tailLen_le_card (i := i) (Seq.ofList l hl)
  have split : l = l.take (l.length - r) ++ List.replicate r i := by
    conv_lhs => rw [← List.take_append_drop (l.length - r) l]
    congr 1
    refine List.eq_replicate_iff.mpr ⟨by rw [List.length_drop]; omega, fun b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hb
    rw [List.length_drop] at hx
    rw [List.getElem_drop]
    exact (Seq.ofList_lbl l hl ⟨l.length - r + x, by omega⟩).symm.trans
      (Seq.apply_eq_of_le_tailLen (by simp only; omega))
  have supp : wordDim Q β (Inflated D) l ≠ 0 := (wordDim_ne_zero_iff hl).mpr hs
  rcases List.eq_nil_or_concat' (l.take (l.length - r)) with h0 | ⟨q, j, hq⟩
  · exfalso
    have hβ : β = Multiset.replicate r i := by
      rw [← hl, split, h0, List.nil_append, Multiset.coe_replicate]
    have hΛ : RD.pair (RD.iY i) (wt κ) = (κ i : ℤ) := rfl
    have : phi RD (wt κ) i D = κ i - (r : ℤ) := by
      rw [phi, ← hr, blockWeight, neg_sub, map_sub, hΛ]
      conv_lhs => rw [hβ]
      rw [Multiset.map_replicate, Multiset.sum_replicate, map_nsmul, RD.pair_iY_iX_self]
      simp only [nsmul_eq_mul]
      ring
    omega
  · rw [hq, List.append_assoc] at split
    have hj : j ≠ i := by
      rintro rfl
      refine supp ?_
      rw [split]
      exact wordDim_eq_zero (n := r + 1) q (by rw [← eps_eq_epsI, ← hr]; omega)
    rw [split] at supp
    refine ⟨j, q, hj, ?_, supp⟩
    rcases AffineA.hsl i j hj.symm with h | h
    · exfalso
      have h' : RD.pair (RD.iY j) (RD.iX i) = 0 := by
        rw [← dot_eq, (𝒞).symm, dot_eq, h]
      exact move hQlin hj h' r q supp
        (wordDim_eq_zero _ (by rw [← eps_eq_epsI, only j hj]; omega))
    · exact h

include hQ hlead hQlin in
/-- If `D'` has a word ending in `j iʳ jᵗ` and `εⱼ(D') ≤ t`, then `εᵢ(D') > 0`. -/
theorem eps_pos_of_word {D' : ModuleCat.{v} (B β)} [IsSimpleModule (B β) D'] {i j : I}
    (hj : j ≠ i) (adj : RD.pair (RD.iY i) (RD.iX j) = -1) {t : ℕ} (ht : eps RD (wt κ) j D' ≤ t)
    {q : List I} {r : ℕ} (hw : wordDim Q β (Inflated D')
      ((q ++ j :: List.replicate r i) ++ List.replicate t j) ≠ 0) : 0 < eps RD (wt κ) i D' := by
  have := pull_finite hlead D'
  have := IsSimpleModule.nontrivial (B β) D'
  by_contra! h
  refine hw ?_
  rw [List.append_assoc, List.cons_append]
  refine wordDim_eq_zero_of_epsI (isRouquierQ hQ hQlin) hj.symm ?_ ?_ ?_ ?_ q r
  · rw [dij_eq, adj]; rfl
  · rw [dij_eq, ← dot_eq, (𝒞).symm, dot_eq, adj]; rfl
  · rw [← eps_eq_epsI]; omega
  · rwa [← eps_eq_epsI]

/-- Isomorphic modules have the same words. -/
theorem wordDim_iso {D U : ModuleCat.{v} (B β)} (e : D ≅ U) (l : List I) :
    wordDim Q β (Inflated D) l = wordDim Q β (Inflated U) l :=
  let f : Inflated D ≃ₗ[KLRAlgebra k Q β] Inflated U :=
    { toFun := fun x => e.toLinearEquiv x
      invFun := fun x => e.toLinearEquiv.symm x
      map_add' := fun x y => e.toLinearEquiv.map_add x y
      map_smul' := fun c x => e.toLinearEquiv.map_smul (CycKLR.mk k Q (cyc k κ) β c) x
      left_inv := e.toLinearEquiv.symm_apply_apply
      right_inv := e.toLinearEquiv.apply_symm_apply }
  wordDim_congr f l

include hQ hlead hQlin in
/-- Every word `l` of `D` gives the word `l j` of the crystal vertex `f̃ⱼ D`. -/
theorem word_fTilde (j : I) (D : ModuleCat.{v} (B β)) [IsSimpleModule (B β) D]
    (hn : ¬ IsZero (fTilde j (restrictPow RD (wt κ) 0 D 0))) :
    represented (fTilde j (restrictPow RD (wt κ) 0 D 0)) (fun γ V => ∀ l,
      wordDim Q β (Inflated D) l ≠ 0 → wordDim Q γ (Inflated V) (l ++ [j]) ≠ 0) := by
  obtain ⟨V, hV, iso, ⟨e⟩⟩ := HHeads.fTilde_crystalF hQ hlead hQlin D j hn
  refine ⟨β + {j}, V, iso, fun l hl => ?_⟩
  obtain ⟨hp, hp'⟩ := factorization_of_symm Q hQ fun a b h => isUnit_of_leadConst (hlead a b h)
  have := pull_finite hlead D
  rw [← wordDim_congr e]
  exact wordDim_crystalF (KLRMod.mem_singleton_eq j) (Multiset.card_singleton j) hp hp'
    (pull_nil hQlin D) hl

end
end KleshchevMartin
