/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.DividedPowers

/-!
# Crystal functions on cyclotomic modules

We define `ε` and `φ` for `thm:crystal` and characterize the vanishing of `ε`.
The paper's `E_i` is Ellis's `globalF`. We extend a single module by zero before
iterating restriction on families.
-/

open CategoryTheory Limits Categorification KLR KLR.CyclotomicAction TwoRep

namespace KleshchevMartin.Crystal

open KleshchevMartin.DividedPowers
open scoped ZeroObject

noncomputable section

universe u v w t

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  {C : QuantumGroup.CartanDatum I} {X Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum C X Y) (Λ : X) (i : I)
  {β : Multiset I} (M : ModuleCat.{max (max u v) w} (CycKLR k Q a β))

private def placed : Modules.{u,v,w,t} Q a RD Λ :=
  fun _ δ => if h : β = δ.val then h ▸ M else 0

/-- Ordinary powers of restriction `E_i` in `thm:crystal`. -/
def restrictPow (m : ℕ) : Modules.{u,v,w,t} Q a RD Λ :=
  (restriction.{u,v,w,t} Q a RD Λ i).obj^[m] (placed RD Λ M)

private abbrev Space (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
    (x : X) := ∀ δ : WeightBlocks RD Λ x,
  ModuleCat.{max (max u v) w} (CycKLR k Q a δ.val)

private lemma transport {x y : X} (e : x = y) (N : Space.{u,v,w,t} RD Λ Q a x)
    (P : Multiset I → Prop) (h : ∀ δ, P δ.val → IsZero (N δ)) :
    ∀ δ : WeightBlocks RD Λ y, P δ.val →
      IsZero (((Pi.eqToEquivalence (Space.{u,v,w,t} RD Λ Q a) e).functor.obj N) δ) := by
  subst y
  exact h

private lemma step (m : ℕ) : restrictPow RD Λ i M (m+1) =
    (restriction Q a RD Λ i).obj (restrictPow RD Λ i M m) :=
  Function.iterate_succ_apply' _ _ _

private lemma support (m : ℕ) (x : X) (δ : WeightBlocks RD Λ x)
    (h : δ.val.card + m ≠ β.card) : IsZero (restrictPow RD Λ i M m x δ) := by
  induction m generalizing x with
  | zero =>
    have hn : β ≠ δ.val := fun e => h (by rw [e, Nat.add_zero])
    change IsZero (placed RD Λ M x δ)
    unfold placed
    rw [dite_eq_right hn]
    exact isZero_zero _
  | succ m ih =>
    rw [step]
    let e := sub_add_cancel (x + RD.iX i) (RD.iX i)
    exact transport.{u,v,w,t} (Q := Q) (a := a) RD Λ (add_sub_cancel_right x (RD.iX i))
      ((globalF.{u,v,w} Q a RD Λ i e).obj.obj (restrictPow RD Λ i M m (x + RD.iX i)))
      (fun b => b.card + m.succ ≠ β.card) (fun b hb =>
        (resBlock Q a RD Λ i e b _ rfl).map_isZero
          (ih _ (blockSucc RD Λ i e b) (by
            rw [blockSucc_val, Multiset.card_add, Multiset.card_singleton]
            omega))) δ h

/-- Each restriction in `thm:crystal` lowers the height by one. -/
theorem restrictPow_isZero_of_card_lt {m : ℕ} (h : β.card < m) :
    IsZero (restrictPow RD Λ i M m) := by
  apply (IsZero.iff_id_eq_zero _).2
  exact funext fun x => funext fun δ =>
    (IsZero.iff_id_eq_zero _).1 (support RD Λ i M m x δ (by omega))

private lemma bounded : BddAbove {m | ¬ IsZero (restrictPow RD Λ i M m)} :=
  ⟨β.card, fun _ hm => le_of_not_gt fun h => hm (restrictPow_isZero_of_card_lt RD Λ i M h)⟩

/-- ε in `thm:crystal`, with empty supremum zero. -/
def eps : ℕ := sSup {m | ¬ IsZero (restrictPow RD Λ i M m)}

/-- φ in `thm:crystal`. The paper's Λ − β is minus blockWeight. -/
def phi : ℤ := (eps RD Λ i M : ℤ) + RD.pair (RD.iY i) (-blockWeight RD Λ β)

/-- Every nonvanishing power is bounded by ε in `thm:crystal`. -/
theorem le_eps {m : ℕ} (h : ¬ IsZero (restrictPow RD Λ i M m)) : m ≤ eps RD Λ i M :=
  le_csSup (bounded RD Λ i M) h

/-- The maximum defining ε in `thm:crystal` is attained. -/
theorem not_isZero_restrictPow_eps (h : ¬ IsZero M) :
    ¬ IsZero (restrictPow RD Λ i M (eps RD Λ i M)) := by
  refine Nat.sSup_mem ?_ (bounded RD Λ i M)
  refine ⟨0, fun hz => h ?_⟩
  let δ : WeightBlocks RD Λ (blockWeight RD Λ β) := ⟨β, rfl⟩
  have he := congrFun (congrFun ((IsZero.iff_id_eq_zero _).1 hz) (blockWeight RD Λ β)) δ
  have hz' : IsZero (placed RD Λ M _ δ) := (IsZero.iff_id_eq_zero _).2 he
  simpa [placed, δ] using hz'

/-- Vanishing criterion for ε in `thm:crystal`. -/
theorem eps_eq_zero_iff : eps RD Λ i M = 0 ↔ IsZero (restrictPow RD Λ i M 1) := by
  constructor
  · intro h
    by_contra hn
    have := le_eps RD Λ i M hn
    omega
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply csSup_le'
    rintro (_ | m) hm
    · exact le_rfl
    · exfalso
      apply hm
      clear hm
      induction m with
      | zero => exact h
      | succ m ih =>
        rw [step]
        exact Functor.map_isZero _ ih

end

end KleshchevMartin.Crystal
