/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Center
import Categorification.KLR.Crystal.ProportionalCharacter
import Categorification.KLR.CyclotomicNilpotent

/-!
# Central dot polynomials for `prop:splitting`

We prove that the elementary symmetric functions in dots of one colour are central.
In the undeformed cyclotomic quotient those of positive degree are nilpotent and
therefore act by zero on every simple module.
-/

open Categorification.KLR Categorification.KLR.KLRAlgebra MvPolynomial

namespace KleshchevMartin

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k} {β : Multiset I}

private noncomputable def elementary (k : Type*) [Field k] (l : I) (r : ℕ) (s : Seq β) :
    MvPolynomial (Fin β.card) k :=
  ∑ t ∈ (Finset.univ.filter fun b => s.1 b = l).powersetCard r, ∏ b ∈ t, X b

/-- `prop:splitting`. The elementary symmetric function of degree `r`
in the dots of colour `l`, summed over the sequence idempotents. -/
noncomputable def z (k : Type*) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    (a : I → Polynomial k) (β : Multiset I) (l : I) (r : ℕ) : CycKLR k Q a β :=
  CycKLR.mk k Q a β (polNu (elementary k l r))

/-- `prop:splitting`. Centrality descends from Khovanov–Lauda I,
arXiv:0803.4121v2, Theorem 2.9. -/
theorem z_mem_center (hQ : KLRSymm Q) (hne : ∀ i j, i ≠ j → Q i j ≠ 0)
    (a : I → Polynomial k) (β : Multiset I) (l : I) (r : ℕ) :
    z k Q a β l r ∈ Subalgebra.center k (CycKLR k Q a β) := by
  obtain ⟨P, hp, hp'⟩ := exists_factor_of_klrSymm hQ hne
  apply Subalgebra.map_center_le_center (f := CycKLR.mk k Q a β) CycKLR.mk_surjective
  refine ⟨_, polNu_mem_center hp hp' (f := elementary k l r) ?_, rfl⟩
  rw [mem_symNu]
  intro w s
  have he : (Finset.univ.filter fun b => (w • s).1 b = l) =
      (Finset.univ.filter fun b => s.1 b = l).map w.toEmbedding := by
    ext b
    simp
  unfold elementary
  rw [he, Finset.powersetCard_map, Finset.sum_map, map_sum]
  simp [Finset.prod_map, map_prod]

private theorem nil_of_dots (hd : ∀ b, IsNilpotent (CycKLR.mk k Q a β (x b)))
    (l : I) {r : ℕ} (hr : 1 ≤ r) : IsNilpotent (z k Q a β l r) := by
  let π := CycKLR.mk k Q a β
  unfold z
  rw [polNu_apply, map_sum]
  apply Commute.isNilpotent_sum
  · intro s _
    rw [map_mul]
    apply ((e_commute_pol s _).symm.map π).isNilpotent_mul_right
    unfold elementary
    rw [map_sum, map_sum]
    apply Commute.isNilpotent_sum
    · intro t ht
      obtain ⟨b, hb⟩ := Finset.card_pos.mp ((Finset.mem_powersetCard.mp ht).2.symm ▸ hr :
        0 < t.card)
      rw [← Finset.mul_prod_erase t _ hb, map_mul, map_mul]
      apply ((pol_commute _ _).map π).isNilpotent_mul_right
      rw [pol_X]
      exact hd b
    · exact fun _ _ _ _ => (pol_commute _ _).map π
  · intro i j _ _
    apply Commute.map
    have he : Commute (e i : KLRAlgebra k Q β) (e j) := by
      change e i * e j = (e j * e i : KLRAlgebra k Q β)
      by_cases h : i = j <;> simp [e_mul_e, h, Ne.symm]
    exact ((pol_commute _ _).mul_right (e_commute_pol _ _).symm).mul_left
      ((e_commute_pol _ _).mul_right he)

variable (n : I → ℕ) (hn : ∀ i, a i = Polynomial.X ^ n i)
  (hlin : ∀ i j, i ≠ j → ∃ (c : k) (d : ℕ), IsUnit c ∧
    Q i j = C c * (X 0 - X 1) ^ d)

include hn hlin in
/-- `prop:splitting`. Positive elementary symmetric functions are
nilpotent by dot nilpotence (Brundan–Kleshchev, arXiv:0808.2032v3, Lemma 2.1,
in Ellis's generalization to undeformed cyclotomic quotients). -/
theorem z_isNilpotent (β : Multiset I) (l : I) {r : ℕ} (hr : 1 ≤ r) :
    IsNilpotent (z k Q a β l r) := by
  rw [funext hn]
  apply nil_of_dots _ l hr
  obtain ⟨N, hN⟩ := CycKLR.exists_pow_x_eq_zero (Q := Q) (ν := β) (by
    intro i j hij
    obtain ⟨c, d, hc, he⟩ := hlin i j hij
    refine ⟨c * (-1) ^ d, d, hc.mul (isUnit_one.neg.pow d), ?_⟩
    simp [he, mul_assoc, hc.ne_zero]
    rw [neg_pow]) n
  exact fun b => ⟨N, hN b⟩

private theorem simple_smul_zero {A M : Type*} [Ring A] [Algebra k A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M] {u : A}
    (hu : u ∈ Subalgebra.center k A) (hnil : IsNilpotent u) (m : M) : u • m = 0 := by
  let f : M →ₗ[A] M :=
    { toFun := fun v => u • v
      map_add' := smul_add u
      map_smul' := fun b v => by
        change u • b • v = b • u • v
        rw [← mul_smul, ← mul_smul, Subalgebra.mem_center_iff.mp hu b] }
  rcases f.injective_or_eq_zero with hi | hz
  · obtain ⟨d, hd⟩ := hnil
    have aux : ∀ j : ℕ, u ^ j • m = 0 → m = 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_smul]
        exact fun h => ih (hi (h.trans (map_zero f).symm))
    rw [aux d (by rw [hd, zero_smul]), smul_zero]
  · exact LinearMap.congr_fun hz m

include hn hlin in
/-- `prop:splitting`. The positive central elements kill every simple
module, with no grading or algebraic closure assumption on the module or field. -/
theorem z_smul_eq_zero (hQ : KLRSymm Q) (β : Multiset I) (l : I) {r : ℕ} (hr : 1 ≤ r)
    {M : Type*} [AddCommGroup M] [Module (CycKLR k Q a β) M]
    [IsSimpleModule (CycKLR k Q a β) M] (m : M) : z k Q a β l r • m = 0 := by
  apply simple_smul_zero (z_mem_center hQ _ a β l r) (z_isNilpotent n hn hlin β l hr)
  intro i j hij
  obtain ⟨c, d, hc, he⟩ := hlin i j hij
  rw [he]
  exact mul_ne_zero (C_ne_zero.mpr hc.ne_zero)
    (pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne (by decide : (0 : Fin 2) ≠ 1))))

end KleshchevMartin
