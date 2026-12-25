/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.SelfExtension

/-! # Block maps for `prop:splitting` and `prop:neighbour`

Extension by zero preserves identities and composition. -/

open CategoryTheory Limits Categorification KLR KLR.CyclotomicAction
open scoped ZeroObject

namespace KleshchevMartin

open Crystal
open AffineA (RD wt cyc)

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))} {D X Y : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
variable {x : Fin (n + 3) → ℤ} (b : WeightBlocks RD (wt κ) x)

lemma restrictPow_zero_self (M : ModuleCat.{v} (B b.val)) :
    restrictPow RD (wt κ) 0 M 0 x b = M := by
  change (if e : b.val = b.val then e ▸ M else (0 : ModuleCat (B b.val))) = M
  rw [dite_eq_left rfl]

private lemma mpr_heq {α β : Sort v} (h : α = β) (a : β) : HEq (h.mpr a) a := by
  subst β
  rfl

@[simp] lemma placedMap_self {U V : ModuleCat.{v} (B b.val)} (u : U →ₗ[B b.val] V) :
    placedMap u x b = eqToHom (restrictPow_zero_self b U) ≫ ModuleCat.ofHom u ≫
      eqToHom (restrictPow_zero_self b V).symm := by
  rw [conj_eqToHom_iff_heq']
  simp only [placedMap, ↓reduceDIte]
  exact (mpr_heq _ _).trans (mpr_heq _ _)

@[simp] lemma placedMap_of_ne (u : D →ₗ[B β] X) (h : β ≠ b.val) :
    placedMap u x b = 0 := by
  simp only [placedMap, dite_eq_right h]

/-- Placement preserves the identity in the block presentation of prop:splitting. -/
@[simp] lemma placedMap_id (M : ModuleCat.{v} (B β)) :
    placedMap (LinearMap.id : M →ₗ[B β] M) = 𝟙 (restrictPow RD (wt κ) 0 M 0) := by
  funext x b
  change placedMap (LinearMap.id : M →ₗ[B β] M) x b = 𝟙 (restrictPow RD (wt κ) 0 M 0 x b)
  by_cases h : β = b.val
  · subst β
    simp [ModuleCat.ofHom_id]
  · rw [placedMap_of_ne b _ h]
    have hz : IsZero (restrictPow RD (wt κ) 0 M 0 x b) := by
      change IsZero (if e : β = b.val then e ▸ M else (0 : ModuleCat (B b.val)))
      rw [dite_eq_right h]
      exact isZero_zero _
    exact hz.eq_of_src _ _

/-- Placement preserves composition in the block presentation of prop:splitting. -/
lemma placedMap_comp (u : D →ₗ[B β] X) (w : X →ₗ[B β] Y) :
    placedMap (w.comp u) = placedMap u ≫ placedMap w := by
  funext x b
  change placedMap (w.comp u) x b = placedMap u x b ≫ placedMap w x b
  by_cases h : β = b.val
  · subst β
    simp [ModuleCat.ofHom_comp]
  · simp [h]

end KleshchevMartin
