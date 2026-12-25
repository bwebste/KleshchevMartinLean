/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Bridge.AffineA
import Categorification.KLR.CrossingRescale

/-!
# From `KleshchevMartin`'s linear orientation to BK's cyclic orientation

For `e = m + 3 ≥ 3`, `KleshchevMartin`'s `AffineA.Q` orients each edge from the
smaller residue to the larger. BK09 (1.14) uses `i → i + 1` modulo `e`. Reversing
the edge between `0` and `m + 2` negates both ordered polynomials on that edge
(`bkQ.eq_affineA`). Since a crossing square uses both orders, `bkSign` negates
only the crossing with ordered labels `(m + 2, 0)`.

For each content `ν`, `bkEquiv` carries the `AffineA.Q` block to the `bkQ` block
with the same cyclotomic polynomials `AffineA.a`. It fixes idempotents and dots.
The general dictionary for BK09 (1.6)–(1.15) is in `LiftBK`, where `y = -x`
and strand `r` corresponds to BK's strand `r + 1`.
-/

open Categorification Categorification.KLR KLRAlgebra

noncomputable section

namespace BrundanKleshchev

variable {m : ℕ} (k : Type*) [CommRing k]
local notation "I" => Fin (m + 3)
local notation "last" => Fin.last (m + 2)

/-- BK09 (1.14) in Ellis's dot coordinates, with the cyclic orientation. -/
def bkQ (i j : I) : MvPolynomial (Fin 2) k :=
  if i = j then 0 else
  if j = i + 1 then MvPolynomial.X 0 - MvPolynomial.X 1 else
  if i = j + 1 then MvPolynomial.X 1 - MvPolynomial.X 0 else 1

namespace bkQ

private theorem next_iff (i j : I) :
    j = i + 1 ↔ j.val = i.val + 1 ∨ i = last ∧ j = 0 := by
  rw [Fin.ext_iff, Fin.val_add_one]
  simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero]
  split <;> omega

/-- BK09 (1.14). Only the edge joining the last residue to zero changes sign. -/
theorem eq_affineA (i j : I) :
    bkQ k i j = if (i = last ∧ j = 0) ∨ (j = last ∧ i = 0) then
      -AffineA.Q k i j else AffineA.Q k i j := by
  simp only [bkQ, AffineA.Q, SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add',
    next_iff]
  simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.lt_def]
  split_ifs <;> first | rfl | exact (neg_sub _ _).symm | omega

/-- Symmetry of the parameters of BK09 (1.14) under interchange of variables. -/
theorem hQ : KLRSymm (bkQ (m := m) k) := by
  intro i j h
  rw [eq_affineA, eq_affineA, AffineA.hQ k i j h]
  simp only [or_comm]
  split <;> simp

open Polynomial

/-- Unit leading coefficients for the polynomials in BK09 (1.14). -/
theorem hlead (i j : I) (h : i ≠ j) :
    ∃ c : k, IsUnit c ∧ (polyInY (bkQ k i j)).leadingCoeff = C c := by
  obtain ⟨c, hc, he⟩ := AffineA.hlead k i j h
  rw [eq_affineA]
  split
  · refine ⟨-c, hc.neg, ?_⟩
    simp only [polyInY, map_neg, leadingCoeff_neg] at he ⊢
    rw [he]
  · exact ⟨c, hc, he⟩

/-- The degrees in BK09 (1.14) are those of the same cycle Cartan datum. -/
theorem hdeg [Nontrivial k] (i j : I) (h : j ≠ i) :
    ((polyInY (bkQ k j i)).natDegree : ℤ) =
      -(AffineA.RD (m := m)).pair ((AffineA.RD (m := m)).iY i) ((AffineA.RD (m := m)).iX j) := by
  rw [← AffineA.hdeg k i j h, eq_affineA]
  split <;> simp [polyInY]

/-- The difference powers in BK09 (1.14) have unit coefficients. -/
theorem hQlin (i j : I) (h : i ≠ j) :
    ∃ c : k, IsUnit c ∧ bkQ k i j = MvPolynomial.C c *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^
        (-(AffineA.RD (m := m)).pair ((AffineA.RD (m := m)).iY i)
          ((AffineA.RD (m := m)).iX j)).toNat := by
  obtain ⟨c, hc, he⟩ := AffineA.hQlin k i j h
  rw [eq_affineA, he]
  split
  · exact ⟨-c, hc.neg, by rw [map_neg, neg_mul]⟩
  · exact ⟨c, hc, rfl⟩

end bkQ

/-- Rescale the ordered crossing `(m + 2, 0)` by `-1` to obtain BK09 (1.14). -/
def bkSign (i j : I) : kˣ := if i = last ∧ j = 0 then -1 else 1

private theorem bkSign_self (i : I) : bkSign k i i = 1 :=
  ite_eq_right (by simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega)

/-- The product of the two crossing signs in BK09 (1.14). -/
theorem bkSign_mul (i j : I) :
    bkSign k i j * bkSign k j i =
      if (i = last ∧ j = 0) ∨ (j = last ∧ i = 0) then -1 else 1 := by
  simp only [bkSign, Fin.ext_iff, Fin.val_last, Fin.val_zero]
  split_ifs <;> first | omega | simp

private theorem rescale_Q (i j : I) :
    AffineA.Q k i j = MvPolynomial.C ((bkSign k i j * bkSign k j i : kˣ) : k) * bkQ k i j := by
  rw [bkSign_mul, bkQ.eq_affineA]
  split <;> simp

section Descent

variable {k} {ν : Multiset (Fin (m + 3))}
  {Q Q' : Fin (m + 3) → Fin (m + 3) → MvPolynomial (Fin 2) k}
  (f : KLRAlgebra k Q ν ≃ₐ[k] KLRAlgebra k Q' ν)
  (hf : ∀ i, f (cycElt Q (AffineA.a k) i) = cycElt Q' (AffineA.a k) i)

private def descend : CycKLR k Q (AffineA.a k) ν →ₐ[k] CycKLR k Q' (AffineA.a k) ν :=
  CycKLR.lift ((CycKLR.mk k Q' (AffineA.a k) ν).comp f.toAlgHom) fun i => by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hf, CycKLR.mk_cycElt]

private theorem descend_mk (u : KLRAlgebra k Q ν) :
    descend f hf (CycKLR.mk k Q (AffineA.a k) ν u) =
      CycKLR.mk k Q' (AffineA.a k) ν (f u) := by
  rw [descend, CycKLR.lift_mk, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

private def descendEquiv :
    CycKLR k Q (AffineA.a k) ν ≃ₐ[k] CycKLR k Q' (AffineA.a k) ν :=
  AlgEquiv.ofAlgHom (descend f hf)
    (descend f.symm fun i => by rw [← hf]; exact f.symm_apply_apply _)
    (by
      apply CycKLR.algHom_ext
      apply AlgHom.ext
      intro u
      simp only [AlgHom.comp_apply, descend_mk, AlgEquiv.apply_symm_apply, AlgHom.id_apply])
    (by
      apply CycKLR.algHom_ext
      apply AlgHom.ext
      intro u
      simp only [AlgHom.comp_apply, descend_mk, AlgEquiv.symm_apply_apply, AlgHom.id_apply])

end Descent

variable (ν : Multiset (Fin (m + 3)))
local notation "π₀" => CycKLR.mk k (AffineA.Q k) (AffineA.a k) ν
local notation "π₁" => CycKLR.mk k (bkQ k) (AffineA.a k) ν

/-- The block equivalence from `KleshchevMartin`'s linear orientation to the cyclic
orientation of BK09 (1.14). The rescaling fixes the cyclotomic generators of the
ideal in (1.6), so it descends to the level-one quotient. -/
def bkEquiv : CycKLR k (AffineA.Q k) (AffineA.a k) ν ≃ₐ[k]
    CycKLR k (bkQ k) (AffineA.a k) ν :=
  descendEquiv (rescale (bkSign_self k) (fun i j _ => rescale_Q k i j)) fun i => by
    unfold cycElt
    split
    · rw [map_mul, ← Polynomial.aeval_algHom_apply, rescale_x, rescale_e]
    · exact map_zero _

private theorem bkEquiv_mk (u : KLRAlgebra k (AffineA.Q k) ν) :
    bkEquiv k ν (π₀ u) = π₁ (rescale (bkSign_self k) (fun i j _ => rescale_Q k i j) u) :=
  descend_mk _ _ u

/-- The idempotents in BK09 (1.7) are unchanged. -/
@[simp] theorem bkEquiv_e (i : Seq ν) : bkEquiv k ν (π₀ (e i)) = π₁ (e i) := by
  rw [bkEquiv_mk, rescale_e]

/-- The change of orientation fixes the dots in BK09 (1.8). -/
@[simp] theorem bkEquiv_x (r : Fin ν.card) : bkEquiv k ν (π₀ (x r)) = π₁ (x r) := by
  rw [bkEquiv_mk, rescale_x]

/-- The image of a crossing for the change of signs in BK09 (1.14). -/
@[simp] theorem bkEquiv_ψ (r : ℕ) :
    bkEquiv k ν (π₀ (ψ r)) = π₁ (rescaleψ (bkQ k) (bkSign k) r) := by
  rw [bkEquiv_mk, rescale_ψ]

/-- Simplify a rescaled crossing in BK09 (1.14) after distributing the quotient map. -/
@[simp] theorem bk_rescaleψ_mul_e (r : ℕ) (i : Seq ν) :
    π₁ (rescaleψ (bkQ k) (bkSign k) r) * π₁ (e i) =
      crossScale (bkSign k) r i • (π₁ (ψ r) * π₁ (e i)) := by
  rw [← map_mul, rescaleψ_mul_e, map_smul, map_mul]

/-- On an idempotent, the crossing in BK09 (1.14) picks up just its ordered sign. -/
theorem bkEquiv_ψ_mul_e (r : ℕ) (i : Seq ν) :
    bkEquiv k ν (π₀ (ψ r * e i)) =
      crossScale (bkSign k) r i • (π₁ (ψ r) * π₁ (e i)) := by
  simp

end BrundanKleshchev
