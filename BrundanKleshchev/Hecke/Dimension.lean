/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Defs
import Categorification.TypeA.NormalForm
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.Perm

/-!
# Dimensions of the level-one Hecke algebras

For BK09 (3.6) and (4.6) at level one, both bases are indexed by permutations.
We identify the type A Coxeter group with the symmetric group by showing that
evaluation of Ellis's canonical words in the Coxeter group inverts the map to
permutations. This also works for zero or one strand, with no simple reflections.
-/

namespace BrundanKleshchev

open Categorification.TypeA Equiv

noncomputable section

namespace PermPresentation

private theorem sq_iff {G : Type*} [Group G] {x y : G} (hx : x⁻¹ = x) (hy : y⁻¹ = y) :
    (x * y) ^ 2 = 1 ↔ x * y = y * x := by
  rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, hx, hy]

private theorem cube_iff {G : Type*} [Group G] {x y : G} (hx : x⁻¹ = x) (hy : y⁻¹ = y) :
    (x * y) ^ 3 = 1 ↔ x * y * x = y * x * y := by
  have h : (x * y) ^ 3 = (x * y * x) * (y * x * y) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h, mul_eq_one_iff_eq_inv, mul_inv_rev, mul_inv_rev, hx, hy, ← mul_assoc]

variable (d : ℕ)

private theorem liftable :
    (CoxeterMatrix.A (d - 1)).IsLiftable (fun i => sadj d i.val) := by
  intro i j
  simp only [CoxeterMatrix.A, Matrix.of_apply]
  split
  · subst j
    simp
  split
  · rw [cube_iff (sadj_inv _ _) (sadj_inv _ _)]
    rename_i h
    rcases h with h | h
    · rw [← h]
      exact (sadj_braid (by omega)).symm
    · rw [← h]
      exact sadj_braid (by omega)
  · rw [sq_iff (sadj_inv _ _) (sadj_inv _ _)]
    exact sadj_comm d (by omega)

private def toPerm : (CoxeterMatrix.A (d - 1)).Group →* Perm (Fin d) :=
  (CoxeterMatrix.A (d - 1)).toCoxeterSystem.lift ⟨_, liftable d⟩

-- Extend the simple reflections by the identity, just as for `sadj`.
private def letter (i : ℕ) : (CoxeterMatrix.A (d - 1)).Group :=
  if h : i < d - 1 then (CoxeterMatrix.A (d - 1)).toCoxeterSystem.simple ⟨i, h⟩ else 1

private def eval (ρ : List ℕ) : (CoxeterMatrix.A (d - 1)).Group :=
  (ρ.map (letter d)).prod

private theorem eval_step {ρ σ : List ℕ} (h : BraidStep ρ σ) (hv : ValidWord d ρ) :
    eval d ρ = eval d σ := by
  let cs := (CoxeterMatrix.A (d - 1)).toCoxeterSystem
  cases h with
  | @comm α β a b hab =>
    have hb : b < d - 1 := Nat.lt_sub_of_add_lt (hv b (by simp))
    have ha : a < d - 1 := by omega
    let i : Fin (d - 1) := ⟨a, ha⟩
    let j : Fin (d - 1) := ⟨b, hb⟩
    have hm : CoxeterMatrix.A (d - 1) i j = 2 := by
      simp only [CoxeterMatrix.A, Matrix.of_apply, i, j, Fin.mk.injEq]
      split_ifs <;> omega
    have hp := cs.simple_mul_simple_pow i j
    rw [hm, sq_iff (cs.inv_simple i) (cs.inv_simple j)] at hp
    simp only [eval, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, letter, dite_eq_left ha, dite_eq_left hb]
    rw [hp]
  | braid α β a =>
    have hb : a + 1 < d - 1 := Nat.lt_sub_of_add_lt (hv (a + 1) (by simp))
    have ha : a < d - 1 := by omega
    let i : Fin (d - 1) := ⟨a, ha⟩
    let j : Fin (d - 1) := ⟨a + 1, hb⟩
    have hm : CoxeterMatrix.A (d - 1) i j = 3 := by
      simp [CoxeterMatrix.A, i, j]
    have hp := cs.simple_mul_simple_pow i j
    rw [hm, cube_iff (cs.inv_simple i) (cs.inv_simple j)] at hp
    simp only [eval, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, letter, dite_eq_left ha, dite_eq_left hb]
    rw [← mul_assoc (cs.simple i), ← mul_assoc (cs.simple j), hp]

private theorem eval_braid {ρ σ : List ℕ} (h : BraidEquiv ρ σ) (hv : ValidWord d ρ) :
    eval d ρ = eval d σ := by
  induction h with
  | rel _ _ h => exact eval_step d h hv
  | refl => rfl
  | symm _ _ h ih => exact (ih ((BraidEquiv.validWord_iff h).2 hv)).symm
  | trans _ _ _ h _ ih ih' => exact (ih hv).trans (ih' ((BraidEquiv.validWord_iff h).1 hv))

private theorem eval_canWord (ρ : List ℕ) (hv : ValidWord d ρ) :
    eval d ρ = eval d (canWord d (wordProd d ρ)) := by
  rcases braidEquiv_canWord_or_hasRepeat hv with h | ⟨σ, h, α, β, a, rfl⟩
  · exact eval_braid d h hv
  have hv' := h.validWord_iff.mp hv
  have ha : a < d - 1 := Nat.lt_sub_of_add_lt (hv' a (by simp))
  have hcancel : eval d (α ++ [a, a] ++ β) = eval d (α ++ β) := by
    simp only [eval, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, letter, dite_eq_left ha,
      CoxeterSystem.simple_mul_simple_self]
  rw [eval_braid d h hv, hcancel, h.wordProd_eq hv, wordProd_repeat]
  simp only [validWord_append] at hv'
  exact eval_canWord (α ++ β) (validWord_append.mpr ⟨hv'.1.1, hv'.2⟩)
termination_by ρ.length
decreasing_by
  rw [h.length_eq]
  simp

private theorem toPerm_eval (ρ : List ℕ) : toPerm d (eval d ρ) = wordProd d ρ := by
  have h : toPerm d ∘ letter d = sadj d := by
    funext i
    simp only [Function.comp_apply, letter]
    split
    · exact CoxeterSystem.lift_apply_simple _ (liftable d) _
    · rw [map_one, sadj_of_not_lt (by omega)]
  rw [eval, map_list_prod, List.map_map, h, wordProd]

private theorem bijective_toPerm : Function.Bijective (toPerm d) := by
  have hs : ∀ w, ∃ ρ, ValidWord d ρ ∧ eval d ρ = w := by
    intro w
    induction w using (CoxeterMatrix.A (d - 1)).toCoxeterSystem.simple_induction_left with
    | one => exact ⟨[], validWord_nil d, rfl⟩
    | mul_simple_left w i ih =>
      obtain ⟨ρ, hv, rfl⟩ := ih
      refine ⟨i.val :: ρ, validWord_cons.mpr ⟨by omega, hv⟩, ?_⟩
      simp only [eval, List.map_cons, List.prod_cons, letter, dite_eq_left i.isLt]
  constructor
  · apply Function.LeftInverse.injective (g := fun w => eval d (canWord d w))
    intro w
    obtain ⟨ρ, hv, rfl⟩ := hs w
    rw [toPerm_eval]
    exact (eval_canWord d ρ hv).symm
  · intro w
    exact ⟨eval d (canWord d w), by rw [toPerm_eval, wordProd_canWord]⟩

end PermPresentation

open PermPresentation

/-- The type A Coxeter system on the symmetric group in BK09 (3.4)–(3.5). -/
def permCoxeterSystem (d : ℕ) :
    CoxeterSystem (CoxeterMatrix.A (d - 1)) (Perm (Fin d)) :=
  ⟨(MulEquiv.ofBijective (toPerm d) (bijective_toPerm d)).symm⟩

/-- BK09 (4.6) at level one, using the standard basis indexed by permutations. -/
theorem finrank_iwahoriHecke (k : Type*) [Field k] (q : k) (d : ℕ) :
    Module.finrank k (IwahoriHecke k q d) = d.factorial := by
  let cs := permCoxeterSystem d
  rw [← (IwahoriHeckeAlgebra.equivHeckeAlgebra cs q).toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (IwahoriHeckeAlgebra.basis cs q),
    Fintype.card_perm, Fintype.card_fin]

/-- BK09 (3.6) at level one, using the group basis of the symmetric group algebra. -/
theorem finrank_symmetricGroupAlgebra (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (MonoidAlgebra k (Perm (Fin d))) = d.factorial := by
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Perm (Fin d)) k),
    Fintype.card_perm, Fintype.card_fin]

end

end BrundanKleshchev
