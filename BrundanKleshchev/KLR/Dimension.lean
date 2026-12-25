/-
Copyright (c) 2026 Ben Webster, Alex Ellis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Defs
import Categorification.KLR.CyclotomicConcatDimension
import Categorification.KLR.Prop32Mult
import Categorification.KLR.BaseChange

/-!
# Dimension of the level-one cyclotomic KLR algebra

`Dimension.finrank_eq_factorial` computes the total dimension of the content blocks
in the level-one presentation of BK09 (1.6)–(1.15). It applies to two orientations.

* `finrank_cycKLRΛ₀` in `DimensionQuiver` treats BK's cyclic quiver for `e = m + 2 ≥ 2`.
* `finrank_cycKLRLevelOne` below treats `KleshchevMartin`'s linear orientation
  of the cycle for `e = m + 3 ≥ 3`.

Let `S d` be the sum of Hu–Shi's corner formula at one over all pairs of words of
length `d`. Pairs of different contents contribute zero. The recursion matches the
last letter of the first word with a position in the second and deletes both letters.
For each position, summing the prefix pairing over the deleted colour gives one
because the Cartan columns sum to zero and the weight has level one. Thus
`S (d + 1) = (d + 1) * S d`, and the empty pair contributes `S 0 = 1`.
-/

open Categorification Categorification.KLR KLRAlgebra CycKLR
open Categorification.QuantumGroup Categorification.QuantumGroup.UDot LieLean.QuantumGroup

noncomputable section

namespace BrundanKleshchev

namespace Dimension

/-! ## Hu–Shi recursion at one -/

-- Adapted from the private evaluation lemma in CyclotomicHuShiOrthogonal.
private theorem evalOne_qIntU (d n : ℤ) : evalOne (qIntU (qUnitLP ^ d) n) = n := by
  have h (r : ℕ) : evalOne (qNatU (qUnitLP ^ d) r) = (r : ℤ) := by
    rw [qNatU_eq_qint, qint_eq_sum, map_sum]
    simp only [← zpow_mul, val_qUnitLP_zpow, evalOne_T, Finset.sum_const, Finset.card_range,
      nsmul_one]
  cases n with
  | ofNat r => exact h r
  | negSucc r => rw [qIntU, map_neg, h]; omega

variable {ι : Type*}

-- The marked-word reindexing of CyclotomicHuShiPermutation, with integer weights.
private theorem marked_sum (n : ℕ) (t : Fin (n + 1) → ι) (f : List ι → ι → List ι → ℤ) :
    ((markedWords (List.ofFn t)).map (fun z => f z.1 z.2.1 (z.1 ++ z.2.2))).sum =
      ∑ p : Fin (n + 1), f ((List.ofFn t).take p.val) (t p) (List.ofFn (p.removeNth t)) := by
  induction n generalizing f with
  | zero => simp [List.ofFn_succ, markedWords]
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ]
    simp only [markedWords, List.map_cons, List.sum_cons, List.nil_append, Fin.val_zero,
      List.take_zero, Fin.removeNth_zero, List.map_map, Function.comp_def]
    apply congrArg₂ (· + ·) rfl
    have H := ih (fun j => t j.succ) (fun pre a rem => f (t 0 :: pre) a (t 0 :: rem))
    simp only [List.cons_append] at *
    rw [H]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_succ, List.take_succ_cons]
    congr 1
    rw [List.ofFn_succ]
    simp only [Fin.removeNth_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
    rfl

variable {d : ℕ}

private theorem take_insertNth (p : Fin (d + 1)) (i : ι) (t : Fin d → ι) :
    (List.ofFn (p.insertNth (α := fun _ => ι) i t)).take p.val =
      (List.ofFn t).take p.val := by
  have hp : p.val ≤ d := Nat.le_of_lt_succ p.isLt
  apply List.ext_getElem
  · simp [min_eq_left hp]
  intro j _ hj
  simp only [List.length_take, List.length_ofFn, lt_min_iff] at hj
  simp only [List.getElem_take, List.getElem_ofFn]
  have e := Fin.insertNth_apply_succAbove (α := fun _ => ι) p i t ⟨j, hj.2⟩
  rw [Fin.succAbove_of_castSucc_lt p ⟨j, hj.2⟩ hj.1] at e
  exact e

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) (Λ : I → ℕ)

-- The first word is stored in reverse order, so the next letter to delete is its head.
private def huShiAtOne (r t : List I) : ℤ := evalOne (huShiFromRight C Λ r t)

private theorem huShiAtOne_cons (i : I) (r : List I) (t : Fin (d + 1) → I) :
    huShiAtOne C Λ (i :: r) (List.ofFn t) =
      ∑ p : Fin (d + 1), if i = t p then
        prefixPair C Λ i ((List.ofFn t).take p.val) *
          huShiAtOne C Λ r (List.ofFn (p.removeNth t)) else 0 := by
  rw [← marked_sum d t (fun pre a rem =>
    if i = a then prefixPair C Λ i pre * huShiAtOne C Λ r rem else 0)]
  simp only [huShiAtOne, huShiFromRight, map_mul, evalOne_T, one_mul, map_list_sum,
    List.map_map, Function.comp_def, apply_ite evalOne, map_zero, evalOne_qIntU]

variable [Fintype I] {C Λ} (hC : ∀ j, ∑ i, A C i j = 0) (hΛ : ∑ i, Λ i = 1)

/-! ## Sum over all pairs of words -/

section

include hC hΛ

omit [DecidableEq I] in
private theorem sum_prefixPair (w : List I) : ∑ i, prefixPair C Λ i w = 1 := by
  induction w with
  | nil => simp [prefixPair, ← Nat.cast_sum, hΛ]
  | cons j w ih =>
    simp only [prefixPair, List.map_cons, List.sum_cons, add_comm (A C _ j), ← sub_sub]
    rw [Finset.sum_sub_distrib, hC, sub_zero]
    exact ih

-- Reinserting a colour at a fixed position leaves the preceding letters unchanged.
private theorem sum_delete (p : Fin (d + 1)) (r : List I) :
    (∑ t : Fin (d + 1) → I,
      prefixPair C Λ (t p) ((List.ofFn t).take p.val) *
        huShiAtOne C Λ r (List.ofFn (p.removeNth t))) =
      ∑ t : Fin d → I, huShiAtOne C Λ r (List.ofFn t) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => I) p), Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    take_insertNth, Fin.removeNth_insertNth, ← Finset.sum_mul, sum_prefixPair hC hΛ, one_mul]

private theorem sum_cons (d : ℕ) (r : List I) :
    (∑ i : I, ∑ t : Fin (d + 1) → I, huShiAtOne C Λ (i :: r) (List.ofFn t)) =
      ((d : ℤ) + 1) * ∑ t : Fin d → I, huShiAtOne C Λ r (List.ofFn t) := by
  rw [Finset.sum_comm]
  simp_rw [huShiAtOne_cons,
    Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := Fin (d + 1))),
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp_rw [sum_delete hC hΛ]
  simp

private theorem sum_huShiAtOne (d : ℕ) :
    (∑ r : Fin d → I, ∑ t : Fin d → I, huShiAtOne C Λ (List.ofFn r) (List.ofFn t)) =
      d.factorial := by
  induction d with
  | zero => simp [huShiAtOne, huShiFromRight]
  | succ d ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => I)), Fintype.sum_prod_type_right]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons, sum_cons hC hΛ, ← Finset.mul_sum,
      ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

end

/-! ## From word pairs to content blocks -/

-- Forgetting the common content gives an injection into pairs of unrestricted words.
private def word (ν : Sym ι d) (s : KLR.Seq (ν : Multiset ι)) : Fin d → ι :=
  fun j => s.1 (Fin.cast ν.2.symm j)

private theorem ofFn_word (ν : Sym ι d) (s : KLR.Seq (ν : Multiset ι)) :
    List.ofFn (word ν s) = List.ofFn s.1 :=
  (List.ofFn_congr ν.2 s.1).symm

private def words (x : Σ ν : Sym ι d, KLR.Seq (ν : Multiset ι) × KLR.Seq (ν : Multiset ι)) :
    (Fin d → ι) × (Fin d → ι) :=
  (word x.1 x.2.1, word x.1 x.2.2)

private theorem words_injective : Function.Injective (words (ι := ι) (d := d)) := by
  rintro ⟨ν, s, t⟩ ⟨μ, u, v⟩ he
  have hs := congrArg (fun p => List.ofFn p.1) he
  have ht := congrArg (fun p => List.ofFn p.2) he
  simp only [words, ofFn_word] at hs ht
  have hν : ν = μ := Sym.ext (by rw [← Seq.coe_ofFn s, hs, Seq.coe_ofFn])
  subst μ
  rw [show s = u from Subtype.ext (List.ofFn_injective hs),
    show t = v from Subtype.ext (List.ofFn_injective ht)]

-- A permutation matching the two words would exhibit their common content.
omit [Fintype I] in
private theorem zero_off_range (C : CartanDatum I) (Λ : I → ℕ) (s t : Fin d → I)
    (hoff : (s, t) ∉ Set.range words) :
    evalOne (huShiPolynomial C Λ (List.ofFn s) (List.ofFn t)) = 0 := by
  rw [huShiPolynomial_eq_sum_permutations, map_sum]
  apply Finset.sum_eq_zero
  intro w hw
  exfalso
  have he : s = t ∘ w := funext (Finset.mem_filter.mp hw).2
  have hc : (List.ofFn s : Multiset I) = ↑(List.ofFn t) := by
    rw [he, Multiset.coe_eq_coe]
    exact w.ofFn_comp_perm t
  apply hoff
  let ν : Sym I d := ⟨↑(List.ofFn s), by simp⟩
  refine ⟨⟨ν, Seq.ofList (List.ofFn s) rfl, Seq.ofList (List.ofFn t) hc.symm⟩, ?_⟩
  apply Prod.ext <;> apply List.ofFn_injective <;>
    simp only [words, ofFn_word]
  · exact Seq.ofFn_ofList (ν := (ν : Multiset I)) (List.ofFn s) rfl
  · exact Seq.ofFn_ofList (ν := (ν : Multiset I)) (List.ofFn t) hc.symm

include hC hΛ in
private theorem sum_blocks (d : ℕ) :
    (∑ ν : Sym I d, ∑ p : KLR.Seq (ν : Multiset I) × KLR.Seq (ν : Multiset I),
      evalOne (huShiPolynomial C Λ (List.ofFn p.1.1) (List.ofFn p.2.1))) =
      (d.factorial : ℤ) := by
  rw [← Fintype.sum_sigma']
  refine (Fintype.sum_of_injective words words_injective _
    (fun p => evalOne (huShiPolynomial C Λ (List.ofFn p.1) (List.ofFn p.2)))
    (fun p => zero_off_range C Λ p.1 p.2) ?_).trans ?_
  · intro x
    simp only [words, ofFn_word]
  · rw [Fintype.sum_prod_type]
    simp only [huShiPolynomial, ofFn_reverse]
    exact ((Equiv.arrowCongr (Fin.revPerm (n := d)) (Equiv.refl I)).sum_comp
      (fun r => ∑ t : Fin d → I, huShiAtOne C Λ (List.ofFn r) (List.ofFn t))).trans
        (sum_huShiAtOne hC hΛ d)

/-- The product of the cyclotomic KLR blocks on `d` strands has dimension `d!` over any field
when the parameters satisfy Rouquier's conditions, each Cartan column sums to zero
and the cyclotomic multiplicities sum to one. This is the Hu–Shi count used for the
level-one case of BK09 (1.6)–(1.15). -/
theorem finrank_eq_factorial {k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    (hQ : IsRouquierQ C Q) (hC : ∀ j, ∑ i, A C i j = 0) (hΛ : ∑ i, Λ i = 1) (d : ℕ) :
    Module.finrank k (Π ν : Sym I d,
      CycKLR k Q (fun i => Polynomial.X ^ Λ i) (ν : Multiset I)) = d.factorial := by
  have hfin : ∀ ν : Sym I d,
      FiniteDimensional k (CycKLR k Q (fun i => Polynomial.X ^ Λ i) (ν : Multiset I)) :=
    fun ν => finiteDimensional_of_isRouquierQ hQ Λ ν
  apply Nat.cast_injective (R := ℤ)
  rw [Module.finrank_pi_fintype, Nat.cast_sum, ← sum_blocks hC hΛ]
  apply Finset.sum_congr rfl
  intro ν _
  have := hfin ν
  rw [finrank_eq_sum_corner, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ => finrank_corner_eq_evalOne Λ hQ p.1 p.2

end Dimension

end BrundanKleshchev
