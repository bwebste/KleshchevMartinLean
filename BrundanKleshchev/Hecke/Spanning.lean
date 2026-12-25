/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.Dimension
import BrundanKleshchev.Hecke.HeckeFamily
import Mathlib.Algebra.Algebra.Operations

/-!
# Generation and dimension of the Iwahori–Hecke algebra

Products of the generators span `H_d(q)` by the presentation. Thus recovering the generators
by BK09 (4.43) suffices for surjectivity. Finite dimensionality follows separately from the
dimension formula (4.6) at level one.
-/

namespace BrundanKleshchev.Hecke

open Categorification.TypeA
open scoped Pointwise

variable {k : Type*} [Field k] {q : k} {d : ℕ}

/-- The product of the generators of BK09 (4.1) along a word. -/
noncomputable def wordT (q : k) (d : ℕ) (ρ : List ℕ) : IwahoriHecke k q d :=
  (ρ.map (hT q d)).prod

theorem wordT_append (ρ σ : List ℕ) : wordT q d (ρ ++ σ) = wordT q d ρ * wordT q d σ := by
  simp [wordT]

/-- The span of all valid words in the generators `T r` of BK09 (4.1). -/
noncomputable def wordSpan (q : k) (d : ℕ) : Submodule k (IwahoriHecke k q d) :=
  Submodule.span k {x | ∃ ρ, ValidWord d ρ ∧ x = wordT q d ρ}

theorem mul_mem_wordSpan {x y : IwahoriHecke k q d} (hx : x ∈ wordSpan q d)
    (hy : y ∈ wordSpan q d) : x * y ∈ wordSpan q d := by
  suffices wordSpan q d * wordSpan q d ≤ wordSpan q d from this (Submodule.mul_mem_mul hx hy)
  rw [wordSpan, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, _, ⟨σ, hσ, rfl⟩, rfl⟩
  exact ⟨ρ ++ σ, validWord_append.mpr ⟨hρ, hσ⟩, (wordT_append ρ σ).symm⟩

/-- Products of the generators span `H_d(q)`, as used in the surjectivity proof via BK09 (4.43). -/
theorem mem_wordSpan (x : IwahoriHecke k q d) : x ∈ wordSpan q d := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp [ValidWord], ?_⟩)
    simp [wordT]
  | grade1 i =>
    refine Submodule.subset_span ⟨[i], ?_, ?_⟩
    · intro z hz
      obtain rfl : z = i := by simpa using hz
      have := i.2
      omega
    · have := i.2
      simp only [wordT, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [hT_of_lt (by omega)]
      rfl
  | mul a b ha hb => rw [map_mul]; exact mul_mem_wordSpan ha hb
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

/-- BK09 (4.6) at level one gives finite dimensionality of `H_d(q)` for every `q`. -/
theorem finiteDimensional_iwahoriHecke (k : Type*) [Field k] (q : k) (d : ℕ) :
    FiniteDimensional k (IwahoriHecke k q d) :=
  Module.finite_of_finrank_pos (by rw [finrank_iwahoriHecke]; exact Nat.factorial_pos _)

end BrundanKleshchev.Hecke
