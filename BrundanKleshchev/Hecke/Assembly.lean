/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Common.BlockAssembly
import BrundanKleshchev.Hecke.Dimension
import BrundanKleshchev.Hecke.JucysMurphy
import BrundanKleshchev.Hecke.KLGenerators

/-!
# Assembly of the nondegenerate isomorphism

Given BK09 (1.14) and (1.15), apply the dictionary of `LiftBK` on each block.
Equation (4.43) recovers the Hecke generators in the image of the sum of the
block maps. The dimension formulas then give the Main Theorem at level one.
-/

noncomputable section

open Categorification.KLR IsIdempotentElem.Corner

attribute [local instance 1100] cornerAlgebra

namespace BrundanKleshchev
open Hecke

namespace HeckeData

variable {m d : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k}

section Block

variable (ν : Multiset (Fin (m + 2))) (D : HeckeData m k q A ν.card)
  (hq : IsPrimitiveRoot q (m + 2))

/-- BK09 Theorem 4.2, relation (1.14) for the crossings of (4.38). -/
def PsiSq : Prop :=
  BKFamily.PsiSq (D.e ν hq) (D.y ν hq) (D.ψ ν hq)

/-- BK09 Theorem 4.2, relation (1.15) for the crossings of (4.38). -/
def Braid : Prop :=
  BKFamily.Braid (D.e ν hq) (D.y ν hq) (D.ψ ν hq)

variable (hsq : D.PsiSq ν hq) (hbraid : D.Braid ν hq)

/-- BK09 Theorem 4.2, conditional on the square and braid relations. -/
def bkFamily : BKFamily m k (D.Block ν hq) ν where
  e := D.e ν hq
  y := D.y ν hq
  ψ := D.ψ ν hq
  e_eq_zero := D.e_eq_zero ν hq
  y_zero_mul_e := D.y_zero_mul_e ν hq
  e_mul_e := D.e_mul_e ν hq
  sum_e := D.sum_e ν hq
  y_mul_e := D.y_mul_e ν hq
  ψ_mul_e := D.ψ_mul_e ν hq
  ψ_eq_zero := D.ψ_eq_zero ν hq
  y_comm := D.y_comm ν hq
  ψ_mul_y := D.ψ_mul_y ν hq
  ψ_comm := D.ψ_comm ν hq
  ψ_mul_y_succ := D.ψ_mul_y_succ ν hq
  y_succ_mul_ψ := D.y_succ_mul_ψ ν hq
  ψ_sq := hsq
  braid := hbraid

/-- The block map of BK09 Theorem 4.2, with Ellis's dots sent to `-y`. -/
abbrev rhoBlock : CycKLR k (Quiver.Q k) (Quiver.a k) ν →ₐ[k] D.Block ν hq :=
  (D.bkFamily ν hq hsq hbraid).lift

private theorem ev_mem_range (f : MvPowerSeries (Fin ν.card) k) :
    D.ev ν hq f ∈ (D.rhoBlock ν hq hsq hbraid).range :=
  (D.bkFamily ν hq hsq hbraid).adjoin_y_le_range_lift
    (evalNil_mem_adjoin k (D.y ν hq) (fun a b _ => D.y_comm ν hq a b) (D.y_nilpotent ν hq) f)

/-- BK09 (4.43) on one weight, by cancellation in (4.38). -/
private theorem recover_T_weight (r : ℕ) (hr : r + 1 < ν.card) (i : Seq ν) :
    let a : Fin ν.card := ⟨r, by omega⟩
    let b : Fin ν.card := ⟨r + 1, hr⟩
    cornerVal _ ((D.ψ ν hq r * D.ev ν hq (Q q (i.lbl a) (i.lbl b) a b) -
      D.ev ν hq (P q (i.lbl a) (i.lbl b) a b)) * D.e ν hq i) = D.T r * D.weightIdem hq i.val := by
  intro a b
  have hc := (D.e_ev ν hq i (Q q (i.lbl a) (i.lbl b) a b)).eq
  rw [sub_mul, mul_assoc, ← hc, ← mul_assoc, D.ψ_e ν hq r hr i, mul_assoc, hc,
    ← mul_assoc, mul_assoc (D.blockPhi ν hq r hr), ← map_mul,
    MvPowerSeries.inv_mul_cancel _ (constantCoeff_Q (i.lbl a) (i.lbl b) a b hq),
    map_one, mul_one, map_sub, D.incl_blockPhi_e, map_mul, D.incl_e,
    add_mul, add_sub_cancel_right]

/-- BK09 (4.43) gives a preimage of the restriction of `T r` to the block. -/
private theorem exists_preimage_T (r : ℕ) (hr : r + 1 < ν.card) :
    ∃ x, (D.rhoBlock ν hq hsq hbraid x).val = D.T r * D.blockIdem ν hq := by
  let a : Fin ν.card := ⟨r, by omega⟩
  let b : Fin ν.card := ⟨r + 1, hr⟩
  have h : (∑ i : Seq ν, (D.ψ ν hq r * D.ev ν hq (Q q (i.lbl a) (i.lbl b) a b) -
      D.ev ν hq (P q (i.lbl a) (i.lbl b) a b)) * D.e ν hq i) ∈
      (D.rhoBlock ν hq hsq hbraid).range := by
    apply Subalgebra.sum_mem
    intro i _
    have hψ : D.ψ ν hq r ∈ (D.rhoBlock ν hq hsq hbraid).range :=
      ⟨_, (D.bkFamily ν hq hsq hbraid).lift_ψ r⟩
    have he : D.e ν hq i ∈ (D.rhoBlock ν hq hsq hbraid).range :=
      ⟨_, (D.bkFamily ν hq hsq hbraid).lift_e i⟩
    exact mul_mem (sub_mem (mul_mem hψ (D.ev_mem_range ν hq hsq hbraid _))
      (D.ev_mem_range ν hq hsq hbraid _)) he
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp h
  refine ⟨x, ?_⟩
  rw [hx, Corner.val_sum]
  unfold HeckeData.blockIdem
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => D.recover_T_weight ν hq r hr i

end Block

variable (D : HeckeData m k q A d) (hq : IsPrimitiveRoot q (m + 2))

/-- Transport the strand count to the cardinality of a content in BK09 (1.3). -/
def atContent (ν : Sym (Fin (m + 2)) d) : HeckeData m k q A ν.val.card :=
  ν.property.symm ▸ D

private theorem atContent_T (ν : Sym (Fin (m + 2)) d) (r : ℕ) :
    (D.atContent ν).T r = D.T r := by
  rcases ν with ⟨ν, rfl⟩
  rfl

/-- The idempotents of BK09 (1.3) partition the weights by their unique content. -/
theorem blockIdempotents :
    CompleteOrthogonalIdempotents (fun ν => (D.atContent ν).blockIdem ν.val hq) := by
  apply blockIdempotents_of_content (D.completeOrthogonalIdempotents hq)
  rintro ⟨ν, rfl⟩
  rfl

variable (hsq : ∀ ν, (D.atContent ν).PsiSq ν.val hq)
  (hbraid : ∀ ν, (D.atContent ν).Braid ν.val hq)

/-- The sum of the block maps of BK09 Theorem 4.2 over all contents of size `d`. -/
def rho : CycKLRΛ₀ m k d →ₐ[k] A :=
  sumCorners (D.blockIdempotents hq) fun ν =>
    (D.atContent ν).rhoBlock ν.val hq (hsq ν) (hbraid ν)

/-- BK09 (4.43), summed over the contents of all weights. -/
theorem T_mem_range_rho (r : ℕ) (hr : r + 1 < d) :
    D.T r ∈ (D.rho hq hsq hbraid).range := by
  choose x hx using fun ν : Sym (Fin (m + 2)) d =>
    (D.atContent ν).exists_preimage_T ν.val hq (hsq ν) (hbraid ν) r (by rwa [ν.property])
  refine ⟨x, ?_⟩
  change (∑ ν, ((D.atContent ν).rhoBlock ν.val hq (hsq ν) (hbraid ν) (x ν)).val) = _
  simp only [hx, atContent_T, ← Finset.mul_sum, (D.blockIdempotents hq).complete, mul_one]

end HeckeData

section IwahoriHecke

variable (m : ℕ) (k : Type*) [Field k] (q : k) (hq : IsPrimitiveRoot q (m + 2)) (d : ℕ)
  (hsq : ∀ ν, ((heckeData m k q hq d).atContent ν).PsiSq ν.val hq)
  (hbraid : ∀ ν, ((heckeData m k q hq d).atContent ν).Braid ν.val hq)

/-- Surjectivity of the map of BK09 Theorem 4.2 at level one, by (4.43). -/
theorem hecke_rho_surjective :
    Function.Surjective ((heckeData m k q hq d).rho hq hsq hbraid) := by
  let f := (heckeData m k q hq d).rho hq hsq hbraid
  suffices wordSpan q d ≤ f.range.toSubmodule from fun x => this (mem_wordSpan x)
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hl, rfl⟩
  change (l.map (hT q d)).prod ∈ f.range
  apply list_prod_mem
  intro g hg
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
  exact (heckeData m k q hq d).T_mem_range_rho hq hsq hbraid r (hl r hr)

include hsq hbraid in
/-- BK09 Main Theorem in the nondegenerate case at level one, conditional on
Theorem 4.2, relations (1.14) and (1.15) for the Jucys–Murphy data. -/
theorem brundanKleshchev_hecke_of :
    Nonempty (CycKLRΛ₀ m k d ≃ₐ[k] IwahoriHecke k q d) :=
  nonempty_algEquiv_of_surjective (hecke_rho_surjective m k q hq d hsq hbraid)
    (finrank_iwahoriHecke k q d)

end IwahoriHecke
end BrundanKleshchev
