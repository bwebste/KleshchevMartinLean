/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.DotSeries
import KleshchevMartin.Bubbles.LastStrand

/-!
# The dot series under a last-strand inclusion

For the induction in `lem:bubble`, we split off the factor `(1 - y t)^{f j}` contributed
by a new strand of colour `j` with dot `y`. The coefficient identity holds after right
multiplication by the image of the unit under the inclusion.
-/

open Categorification Categorification.KLR Categorification.KLR.KLRAlgebra
open Categorification.KLR.CyclotomicAction Polynomial
namespace KleshchevMartin

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) (a : I → k[X])
  (j : I) {β δ : Multiset I} (h : {j} + β = δ)

private def oldPos (i : Fin β.card) : Fin δ.card :=
  ⟨i.val, by have := card_lastIncl j h; omega⟩

private def endPos : Fin δ.card :=
  ⟨β.card, by rw [card_lastIncl j h]; omega⟩

private theorem incl_pol (p : MvPolynomial (Fin β.card) k) (r : KLRAlgebra k Q β) :
    lastIncl Q j h (pol p * r) =
      pol (MvPolynomial.rename (oldPos j h) p) * lastIncl Q j h r := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C]
    change lastIncl Q j h (pol (algebraMap k _ c) * r) =
      pol (algebraMap k _ c) * _
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, map_smul, Algebra.smul_def]
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p i hp =>
    rw [mul_comm p, map_mul pol, pol_X, mul_assoc, map_mul,
      (isLeftBlock_lastIncl (Q := Q) j h).x_eq, mul_assoc, ← map_mul, one_mul, hp,
      map_mul, MvPolynomial.rename_X, map_mul, pol_X, mul_assoc]
    rfl

omit [DecidableEq I] in
private theorem split_word (s : Seq β) (t : Seq δ) (ht : Labels s (fun _ => j) t)
    (f : I → ℕ) :
    dotFactor k t f =
      (dotFactor k s f).map (MvPolynomial.rename (oldPos j h)).toRingHom *
      (1 - C (MvPolynomial.X (endPos j h)) * X) ^ f j := by
  let E := finCongr (card_lastIncl j h).symm
  unfold dotFactor
  rw [← Equiv.prod_comp E, Fin.prod_univ_castSucc, Polynomial.map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi : t.val (E i.castSucc) = s.val i := by
      rw [ht, dite_eq_left (show (E i.castSucc).val < β.card from i.isLt)]
      rfl
    rw [hi, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe]
    simp only [AlgHom.coe_toRingHom, MvPolynomial.rename_X]
    rfl
  · rw [ht, dite_eq_right (show ¬ (E (Fin.last β.card)).val < β.card from lt_irrefl _)]
    rfl

private theorem last_coeff (n d : ℕ) :
    ((1 - C (dotElt Q a j h) * X) ^ n).coeff d =
      CycKLR.mk k Q a δ (pol (((1 - C (MvPolynomial.X (endPos j h)) * X) ^ n :
        (MvPolynomial (Fin δ.card) k)[X]).coeff d)) := by
  let F := (CycKLR.mk k Q a δ).toRingHom.comp
    (pol (Q := Q) (ν := δ)).toRingHom
  change _ = F _
  rw [← coeff_map, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have hx : F (MvPolynomial.X (endPos j h)) = dotElt Q a j h := by
    change CycKLR.mk k Q a δ (pol _) = _
    rw [pol_X]
    rfl
  rw [hx]

/-- In `lem:bubble`, appending a strand contributes its single dot factor
on the image of the last-strand inclusion (Kang–Kashiwara, arXiv:1102.4677v4, §4.2). -/
theorem dotCoeff_lastEmb (f : I → ℕ) (d : ℕ) :
    dotCoeff k Q a δ f d * lastEmb Q a j h 1 =
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal d, lastEmb Q a j h (dotCoeff k Q a β f z.1) *
        ((1 - C (dotElt Q a j h) * X) ^ f j).coeff z.2 := by
  have hu : (1 : CycKLR k Q a β) = CycKLR.mk k Q a β (∑ s : Seq β, e s) := by
    rw [sum_e, map_one]
  rw [hu]
  simp only [dotCoeff, lastEmb_mk, last_coeff, ← map_mul, ← map_sum]
  apply congrArg (CycKLR.mk k Q a δ)
  simp only [map_sum, Finset.mul_sum, polNu_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨t, he, ht⟩ := (isLeftBlock_lastIncl (Q := Q) j h).e_eq s
  rw [he, ← Finset.sum_mul, ← polNu_apply, polNu_mul_e, split_word j h s t ht, coeff_mul, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [coeff_map, map_mul, incl_pol, he, mul_assoc, mul_assoc,
    (e_commute_pol (Q := Q) t _).eq]
  rfl

end KleshchevMartin
