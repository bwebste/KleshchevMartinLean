/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.Eigen
import BrundanKleshchev.Hecke.Intertwiner

/-!
# The eigenvalue induction for multiplicative Jucys–Murphy elements

Abstract form of BK09 §4.1 (citing [G, Lemma 4.7]): let `T, X, Y, Xi, Yi` be elements of a
`k`-algebra `A` with `T² = (q - 1) T + q`, `T X T = q Y`, `X Y = Y X`, `Xi`, `Yi` inverse to `X`,
`Y`, and `q` a primitive `(m + 2)`-th root of unity.  If `X` is annihilated by a product of powers
of `X - q^i` (`i < m + 2`), so is `Y`.  The proof passes to a faithful finite-dimensional
representation over an algebraically closed field `K` (`φ`) and uses the intertwiner
`Θ = intertwiner q T Y Xi` (BK09 (4.10)–(4.12)) via `eigenvalue_mem_of_intertwiner`.
-/

namespace BrundanKleshchev.Hecke

open Module

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

theorem range_stable_mul {m : ℕ} {q : k} (hq : IsPrimitiveRoot q (m + 2)) :
    ∀ a ∈ Set.range (fun i : Fin (m + 2) => algebraMap k K (q ^ i.val)),
      algebraMap k K q * a ∈ Set.range (fun i : Fin (m + 2) => algebraMap k K (q ^ i.val)) := by
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨(i.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩, ?_⟩
  simp only
  rw [← pow_eq_pow_mod _ hq.pow_eq_one, pow_succ', map_mul]

theorem range_stable_inv {m : ℕ} {q : k} (hq : IsPrimitiveRoot q (m + 2)) :
    ∀ a ∈ Set.range (fun i : Fin (m + 2) => algebraMap k K (q ^ i.val)),
      (algebraMap k K q)⁻¹ * a ∈
        Set.range (fun i : Fin (m + 2) => algebraMap k K (q ^ i.val)) := by
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨(i.val + (m + 1)) % (m + 2), Nat.mod_lt _ (by omega)⟩, ?_⟩
  simp only
  have h1 : (algebraMap k K q)⁻¹ = algebraMap k K (q ^ (m + 1)) := by
    have : q ^ (m + 1) * q = 1 := by rw [← pow_succ]; exact hq.pow_eq_one
    rw [inv_eq_of_mul_eq_one_left]
    rw [← map_mul, this, map_one]
  rw [h1, ← pow_eq_pow_mod _ hq.pow_eq_one, ← map_mul, ← pow_add, add_comm]

variable {A : Type*} [Ring A] [Algebra k A] [IsAlgClosed K] {V : Type*} [AddCommGroup V]
  [Module K V] [Module k V] [IsScalarTower k K V] [FiniteDimensional K V]

/-- The induction step for [G, Lemma 4.7] via BK09 (4.10)–(4.12). If a product of powers
of `X - q^i` vanishes, then a product of powers of `Y - q^i` vanishes for `Y = q⁻¹ T X T`. -/
theorem annihilated_step {m : ℕ} {q : k} (hq : IsPrimitiveRoot q (m + 2))
    {T X Y Xi Yi : A}
    (hT : T * T = (q - 1) • T + algebraMap k A q) (hTXT : T * X * T = algebraMap k A q * Y)
    (hXY : X * Y = Y * X) (hXXi : X * Xi = 1) (hXiX : Xi * X = 1) (hYYi : Y * Yi = 1)
    (hYiY : Yi * Y = 1) (φ : A →ₐ[k] Module.End K V) (hφ : Function.Injective φ)
    (hX : ∃ N : ℕ, ((List.finRange (m + 2)).map fun i => (X - algebraMap k A (q ^ i.val)) ^ N).prod
      = 0) :
    ∃ N : ℕ, ((List.finRange (m + 2)).map fun i => (Y - algebraMap k A (q ^ i.val)) ^ N).prod
      = 0 := by
  obtain ⟨N0, hN0⟩ := hX
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hq0' : algebraMap k K q ≠ 0 := by simpa using hq0
  have hφc : ∀ x : k, φ (algebraMap k A x) = (algebraMap k K x) • (1 : Module.End K V) :=
    fun x => by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, algebraMap_smul]
  set c : Fin (m + 2) → K := fun i => algebraMap k K (q ^ i.val) with hc
  have hmap : ∀ (Z : A) (N : ℕ),
      φ (((List.finRange (m + 2)).map fun i => (Z - algebraMap k A (q ^ i.val)) ^ N).prod)
        = ((List.finRange (m + 2)).map fun i => (φ Z - c i • 1) ^ N).prod := by
    intro Z N
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    show φ ((Z - algebraMap k A (q ^ i.val)) ^ N) = (φ Z - c i • 1) ^ N
    rw [map_pow, map_sub, hφc]
  have hXev : ∀ a, (φ X).HasEigenvalue a → a ∈ Set.range c := by
    intro a ha
    have h0 : ((List.finRange (m + 2)).map fun i => (φ X - c i • 1) ^ N0).prod = 0 := by
      rw [← hmap, hN0, map_zero]
    obtain ⟨i, hi⟩ := eigenvalue_of_prod_eq_zero h0 ha
    exact ⟨i, hi.symm⟩
  have hXY' : φ X * φ Y = φ Y * φ X := by rw [← map_mul, ← map_mul, hXY]
  have hΘ : φ (intertwiner q T Y Xi) * φ Y = φ X * φ (intertwiner q T Y Xi) := by
    rw [← map_mul, ← map_mul, intertwiner_mul_Y hq0 hT hTXT hXY hXXi hXiX]
  have hΘ2 : φ (intertwiner q T Y Xi) * φ (intertwiner q T Y Xi)
      = (1 - algebraMap k K q • (φ Y * φ Xi)) * (1 - algebraMap k K q • (φ X * φ Yi)) := by
    have := congrArg φ (intertwiner_sq hq0 hT hTXT hXXi hXiX hYYi hYiY)
    simpa [map_mul, map_sub, map_smul, algebraMap_smul] using this
  have hYev := eigenvalue_mem_of_intertwiner hq0' (Set.range c) (range_stable_mul hq)
    (range_stable_inv hq) hXY' (by rw [← map_mul, hXiX, map_one])
    (by rw [← map_mul, hYiY, map_one]) hΘ hΘ2 hXev
  obtain ⟨N, hN⟩ := prod_eq_zero_of_eigenvalues (φ Y) c (fun b hb => by
    obtain ⟨i, hi⟩ := hYev b hb
    exact ⟨i, hi.symm⟩)
  exact ⟨N, hφ (by rw [hmap, hN, map_zero])⟩

end BrundanKleshchev.Hecke
