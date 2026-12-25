/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.Mixed

/-!
# Distant crossings in BK09 Theorem 3.2

An element that commutes with two dots commutes with their rational
normalizing factors. Apply this first to a distant intertwiner, then to
a distant crossing.
-/

noncomputable section

open Categorification Categorification.KLR Categorification.TypeA MvPowerSeries

namespace BrundanKleshchev.DegenerateData

variable {m : ℕ} {k A : Type*} [Field k] [Ring A] [Algebra k A] [CharP k (m + 2)]
  {ν : Multiset (Fin (m + 2))} (D : DegenerateData m k A ν.card)

variable (a b : Fin ν.card) (i : Seq ν)

private theorem commute_qInv {z : D.Block} (ha : Commute z (D.y a))
    (hb : Commute z (D.y b)) : Commute z (D.qInv a b i) := by
  have hp : Commute z (D.p a b i) := by
    by_cases h : i.lbl a = i.lbl b
    · rw [p, pSeries, ite_eq_left h, map_one]
      exact Commute.one_right _
    let f := denominator k a b (i.lbl a) (i.lbl b)
    have he : Commute z (D.evalY f) := by
      unfold f
      rw [denominator, c_eq_algebraMap, map_sub, map_add,
        AlgHom.commutes, evalY_X, evalY_X]
      exact (Commute.add_right (Algebra.commutes _ z).symm ha).sub_right hb
    have h₁ : D.evalY f * D.p a b i = 1 := by
      rw [p, ← map_mul, denominator_mul_p k a b _ _ h, map_one]
    have h₂ : D.p a b i * D.evalY f = 1 := by
      rw [p, ← map_mul, mul_comm, map_mul]
      exact h₁
    exact Commute.units_inv_right (u := ⟨_, _, h₁, h₂⟩) he
  have hq : Commute z (D.q a b i) := by
    unfold q qSeries
    split_ifs
    · rw [map_sub, map_add, map_one, evalY_X, evalY_X]
      exact ((Commute.one_right z).add_right hb).sub_right ha
    · rw [map_neg]
      exact hp.neg_right
    · rw [map_mul, map_neg, map_sub, map_one]
      exact hp.neg_right.mul_right ((Commute.one_right z).sub_right hp)
    · rw [map_one]
      exact Commute.one_right _
    · rw [map_sub, map_one]
      exact (Commute.one_right z).sub_right hp
  exact Commute.units_inv_right (u := ⟨_, _, D.q_mul_qInv a b i, D.qInv_mul_q a b i⟩) hq

variable (r : ℕ) (hr : r + 1 < ν.card) (s : ℕ)

private theorem commute_ψ {z : D.Block}
    (h : r + 1 < s ∨ s + 1 < r)
    (hz : ∀ j, z * D.e j = D.e (sadj ν.card s • j) * z)
    (hy : ∀ t : Fin ν.card, t.val ≠ s → t.val ≠ s + 1 → z * D.y t = D.y t * z)
    (hf : z * D.blockPhi r hr = D.blockPhi r hr * z) :
    z * D.ψ r = D.ψ r * z := by
  let l : Fin ν.card := ⟨r, by omega⟩
  let t : Fin ν.card := ⟨r + 1, hr⟩
  apply D.ext_e
  intro j
  have hc := D.commute_qInv l t j (z := z)
    (hy l (by dsimp [l]; omega) (by dsimp [l]; omega))
    (hy t (by dsimp [t]; omega) (by dsimp [t]; omega))
  have he : D.qInv l t (sadj ν.card s • j) = D.qInv l t j := by
    simp only [qInv, Seq.lbl, Seq.smul_apply, ← Equiv.Perm.inv_def, sadj_inv,
      sadj_apply_of_ne (k := s) l (by dsimp [l]; omega) (by dsimp [l]; omega),
      sadj_apply_of_ne (k := s) t (by dsimp [t]; omega) (by dsimp [t]; omega)]
  rw [mul_assoc, D.ψ_mul_e_eq j r hr, mul_assoc (D.ψ r), hz, ← mul_assoc (D.ψ r),
    D.ψ_mul_e_eq _ r hr, he, ← mul_assoc, ← mul_assoc, hf, mul_assoc _ z, hc.eq]
  simp only [mul_assoc, hz]

private theorem blockPhi_ψ (hs : s + 1 < ν.card) (h : r + 1 < s) :
    D.blockPhi s hs * D.ψ r = D.ψ r * D.blockPhi s hs := by
  apply D.commute_ψ r (by omega) s (Or.inl h) (fun j => D.blockPhi_mul_e j s hs) (D.blockPhi_y s hs)
  apply Corner.ext
  rw [blockPhi_mul_val, blockPhi_mul_val]
  change _ * (_ * D.blockIdem) = _ * (_ * D.blockIdem)
  rw [← mul_assoc, ← mul_assoc, D.phi_comm r (by omega) s hs (Or.inl h)]

/-- BK09 Theorem 3.2, (1.11), including crossings extended by zero. -/
theorem ψ_comm (h : r + 1 < s) : D.ψ r * D.ψ s = D.ψ s * D.ψ r := by
  by_cases hs : s + 1 < ν.card
  · exact D.commute_ψ s hs r (Or.inr h) (D.ψ_mul_e r) (D.ψ_mul_y r)
      (D.blockPhi_ψ r s hs h).symm
  · simp [D.ψ_eq_zero s (by omega)]

end BrundanKleshchev.DegenerateData
