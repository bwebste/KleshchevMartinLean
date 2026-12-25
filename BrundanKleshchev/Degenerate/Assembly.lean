/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.BlockAssembly
import BrundanKleshchev.Degenerate.Distant
import BrundanKleshchev.Hecke.Dimension
import BrundanKleshchev.KLR.LiftBK
import BrundanKleshchev.Symmetric.JucysMurphy

/-!
# Assembly of the degenerate isomorphism

Given BK09 (1.14) and (1.15), apply the dictionary of `LiftBK` on each block.
Equation (3.42) recovers the simple transpositions in the image of the sum of
the block maps. The dimension formulas then give the Main Theorem at level one.
-/

noncomputable section

open Categorification.KLR Categorification.TypeA

-- Use the same corner algebra as in the definition of `DegenerateData.evalY`.
attribute [local instance 1100] cornerAlgebra

namespace BrundanKleshchev
namespace DegenerateData

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] [CharP k (m + 2)]

section Block

variable {ν : Multiset (Fin (m + 2))} (D : DegenerateData m k A ν.card)

/-- BK09 Theorem 3.2, relation (1.14) for the crossings of (3.32). -/
def PsiSq : Prop :=
  BKFamily.PsiSq D.e D.y D.ψ

/-- BK09 Theorem 3.2, relation (1.15) for the crossings of (3.32). -/
def Braid : Prop :=
  BKFamily.Braid D.e D.y D.ψ

variable (hsq : D.PsiSq) (hbraid : D.Braid)

/-- BK09 Theorem 3.2, conditional on the square and braid relations. -/
def bkFamily : BKFamily m k D.Block ν where
  e := D.e
  y := D.y
  ψ := D.ψ
  e_eq_zero := D.e_eq_zero
  y_zero_mul_e := D.y_zero_mul_e
  e_mul_e := D.e_mul_e
  sum_e := D.sum_e
  y_mul_e := D.y_mul_e
  ψ_mul_e := D.ψ_mul_e
  ψ_eq_zero := D.ψ_eq_zero
  y_comm := D.y_comm
  ψ_mul_y := D.ψ_mul_y
  ψ_comm := D.ψ_comm
  ψ_mul_y_succ := D.ψ_mul_y_succ
  y_succ_mul_ψ := D.y_succ_mul_ψ
  ψ_sq := hsq
  braid := hbraid

/-- The block map of BK09 Theorem 3.2, with Ellis's dots sent to `-y`. -/
abbrev rhoBlock : CycKLR k (Quiver.Q k) (Quiver.a k) ν →ₐ[k] D.Block :=
  (D.bkFamily hsq hbraid).lift

private theorem evalY_mem_range (f : MvPowerSeries (Fin ν.card) k) :
    D.evalY f ∈ (D.rhoBlock hsq hbraid).range :=
  (D.bkFamily hsq hbraid).adjoin_y_le_range_lift
    (evalNil_mem_adjoin k D.y (fun a b _ => D.y_comm a b) D.y_nilpotent f)

/-- BK09 (3.42) on one weight, by cancellation in (3.32). -/
private theorem recover_s_weight (r : ℕ) (hr : r + 1 < ν.card) (i : Seq ν) :
    let a : Fin ν.card := ⟨r, by omega⟩
    let b : Fin ν.card := ⟨r + 1, hr⟩
    ((D.ψ r * D.q a b i - D.p a b i) * D.e i).val = D.s r * D.weightIdem i.val := by
  intro a b
  have hq : D.q a b i * D.e i = D.e i * D.q a b i := D.evalY_e _ _
  rw [sub_mul, mul_assoc, hq, ← mul_assoc, D.ψ_mul_e_eq i r hr, mul_assoc, ← hq,
    ← mul_assoc, mul_assoc (D.blockPhi r hr), D.qInv_mul_q, mul_one,
    Corner.val_sub, D.phi_eq_s_add_p, Corner.val_mul, val_e, add_mul, add_sub_cancel_right]

/-- BK09 (3.42) gives a preimage of the restriction of `s r` to the block. -/
private theorem exists_preimage_s (r : ℕ) (hr : r + 1 < ν.card) :
    ∃ x, (D.rhoBlock hsq hbraid x).val = D.s r * D.blockIdem := by
  let a : Fin ν.card := ⟨r, by omega⟩
  let b : Fin ν.card := ⟨r + 1, hr⟩
  have h : (∑ i, (D.ψ r * D.q a b i - D.p a b i) * D.e i) ∈
      (D.rhoBlock hsq hbraid).range := by
    apply Subalgebra.sum_mem
    intro i _
    have hψ : D.ψ r ∈ (D.rhoBlock hsq hbraid).range :=
      ⟨_, (D.bkFamily hsq hbraid).lift_ψ r⟩
    have he : D.e i ∈ (D.rhoBlock hsq hbraid).range :=
      ⟨_, (D.bkFamily hsq hbraid).lift_e i⟩
    exact mul_mem (sub_mem (mul_mem hψ (D.evalY_mem_range hsq hbraid _))
      (D.evalY_mem_range hsq hbraid _)) he
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp h
  refine ⟨x, ?_⟩
  rw [hx, Corner.val_sum]
  unfold DegenerateData.blockIdem
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => D.recover_s_weight r hr i

end Block

variable (D : DegenerateData m k A d)

/-- Transport the strand count to the cardinality of a content in BK09 (1.3). -/
def atContent (ν : Sym (Fin (m + 2)) d) : DegenerateData m k A ν.val.card :=
  ν.property.symm ▸ D

omit [CharP k (m + 2)] in
private theorem atContent_s (ν : Sym (Fin (m + 2)) d) (r : ℕ) :
    (D.atContent ν).s r = D.s r := by
  rcases ν with ⟨ν, rfl⟩
  rfl

/-- The idempotents of BK09 (1.3) partition the weights by their unique content. -/
theorem blockIdempotents :
    CompleteOrthogonalIdempotents (fun ν => (D.atContent ν).blockIdem) := by
  apply blockIdempotents_of_content D.completeOrthogonalIdempotents
  rintro ⟨ν, rfl⟩
  rfl

variable (hsq : ∀ ν, (D.atContent ν).PsiSq) (hbraid : ∀ ν, (D.atContent ν).Braid)

/-- The sum of the block maps of BK09 Theorem 3.2 over all contents of size `d`. -/
def rho : CycKLRΛ₀ m k d →ₐ[k] A :=
  sumCorners D.blockIdempotents fun ν => (D.atContent ν).rhoBlock (hsq ν) (hbraid ν)

/-- BK09 (3.42), summed over the contents of all weights. -/
theorem s_mem_range_rho (r : ℕ) (hr : r + 1 < d) : D.s r ∈ (D.rho hsq hbraid).range := by
  choose x hx using fun ν : Sym (Fin (m + 2)) d =>
    (D.atContent ν).exists_preimage_s (hsq ν) (hbraid ν) r (by rwa [ν.property])
  refine ⟨x, ?_⟩
  change (∑ ν, ((D.atContent ν).rhoBlock (hsq ν) (hbraid ν) (x ν)).val) = _
  simp only [hx, atContent_s, ← Finset.mul_sum, D.blockIdempotents.complete, mul_one]

end DegenerateData

section SymmetricGroup

variable (m : ℕ) (k : Type*) [Field k] [CharP k (m + 2)] (d : ℕ)

/-- Surjectivity of the map of BK09 Theorem 3.2 at level one, by (3.42). -/
theorem symmetricGroup_rho_surjective
    (hsq : ∀ ν, ((symmetricData m k d).atContent ν).PsiSq)
    (hbraid : ∀ ν, ((symmetricData m k d).atContent ν).Braid) :
    Function.Surjective ((symmetricData m k d).rho hsq hbraid) := by
  let f := (symmetricData m k d).rho hsq hbraid
  intro x
  change x ∈ f.range
  induction x using MonoidAlgebra.induction_on with
  | of w =>
    obtain ⟨l, hl, rfl⟩ := exists_validWord d w
    rw [wordProd, map_list_prod, List.map_map]
    apply list_prod_mem
    intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    exact (symmetricData m k d).s_mem_range_rho hsq hbraid r (hl r hr)
  | add _ _ hx hy => exact add_mem hx hy
  | smul c _ hx => exact f.range.smul_mem hx c

/-- BK09 Main Theorem in the degenerate case at level one, conditional on
Theorem 3.2, relations (1.14) and (1.15) for the Jucys–Murphy data. -/
theorem brundanKleshchev_symmetricGroup_of
    (hsq : ∀ ν, ((symmetricData m k d).atContent ν).PsiSq)
    (hbraid : ∀ ν, ((symmetricData m k d).atContent ν).Braid) :
    Nonempty (CycKLRΛ₀ m k d ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin d))) :=
  nonempty_algEquiv_of_surjective (symmetricGroup_rho_surjective m k d hsq hbraid)
    (finrank_symmetricGroupAlgebra k d)

end SymmetricGroup
end BrundanKleshchev
