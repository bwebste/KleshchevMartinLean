/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.Corner
import BrundanKleshchev.KLR.DimensionQuiver

/-! # Assembly of the blocks in BK09 (1.3)–(1.4) -/

noncomputable section

open Categorification.KLR

attribute [local instance 1100] cornerAlgebra

namespace BrundanKleshchev

/-- Grouping a complete family of weight idempotents by content gives the complete
family of block idempotents of BK09 (1.3). -/
theorem blockIdempotents_of_content {I A : Type*} [Fintype I] [DecidableEq I] [Ring A]
    {d : ℕ} {w : (Fin d → I) → A} (hw : CompleteOrthogonalIdempotents w)
    {b : Sym I d → A}
    (hb : ∀ ν, b ν = ∑ i : Seq ν.val, w (i.val ∘ Fin.cast ν.property.symm)) :
    CompleteOrthogonalIdempotents b := by
  let content (i : Fin d → I) : Sym I d := ⟨Finset.univ.val.map i, by simp⟩
  have hf (ν : Sym I d) : b ν = ∑ i with content i = ν, w i := by
    have h (i : Fin d → I) : content i = ν ↔ Finset.univ.val.map i = ν.val :=
      Sym.coe_inj.symm
    rw [hb, Finset.filter_congr (fun i _ => h i)]
    rcases ν with ⟨ν, rfl⟩
    symm
    refine Finset.sum_subtype (p := fun i => Finset.univ.val.map i = ν)
      (F := inferInstanceAs (Fintype (Seq ν))) _ (fun i => ?_) w
    simp
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro ν μ hne
    rw [hf, hf, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j hj
    apply hw.ortho
    rintro rfl
    exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  · simp only [hf]
    rw [Finset.sum_fiberwise]
    exact hw.complete

/-- Sum the maps into the orthogonal corners of BK09 (1.4). -/
def sumCorners {ι : Type*} [Fintype ι] {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Algebra k (B i)] {e : ι → A}
    (he : CompleteOrthogonalIdempotents e) (f : ∀ i, B i →ₐ[k] (he.idem i).Corner) :
    (∀ i, B i) →ₐ[k] A where
  toFun x := ∑ i, (f i (x i)).val
  map_one' := by simp only [Pi.one_apply, map_one, Corner.val_one, he.complete]
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add, Corner.val_add, Finset.sum_add_distrib]
  map_mul' x y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.mul_apply, map_mul, Corner.val_mul, Finset.mul_sum, Finset.sum_eq_single i]
    · intro j _ hj
      rw [← Corner.val_mul_E (f i (x i)), ← Corner.E_mul_val (f j (y j)),
        mul_assoc, ← mul_assoc (e i), he.ortho hj.symm, zero_mul, mul_zero]
    · simp
  commutes' c := by
    simp only [Pi.algebraMap_apply, AlgHom.commutes]
    change (∑ i, algebraMap k A c * e i) = _
    rw [← Finset.mul_sum, he.complete, mul_one]

/-- A surjection from the level-one cyclotomic KLR algebra to an algebra of dimension
`d!` is an isomorphism. BK09 (3.6) and (4.6) give this dimension in the two Hecke cases. -/
theorem nonempty_algEquiv_of_surjective {m d : ℕ} {k A : Type*} [Field k] [Ring A]
    [Algebra k A] {f : CycKLRΛ₀ m k d →ₐ[k] A} (hf : Function.Surjective f)
    (hdim : Module.finrank k A = d.factorial) : Nonempty (CycKLRΛ₀ m k d ≃ₐ[k] A) := by
  have hklr := finrank_cycKLRΛ₀ m k d
  have : Module.Finite k (CycKLRΛ₀ m k d) :=
    Module.finite_of_finrank_pos (hklr.symm ▸ Nat.factorial_pos d)
  have : Module.Finite k A := Module.finite_of_finrank_pos (hdim.symm ▸ Nat.factorial_pos d)
  exact ⟨AlgEquiv.ofBijective f (OrzechProperty.bijective_of_surjective_of_finrank_le
    f.toLinearMap hf (hklr.trans hdim.symm).le)⟩

end BrundanKleshchev
