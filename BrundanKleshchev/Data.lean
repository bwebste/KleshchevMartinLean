/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Defs

/-!
# Level-one Hecke data

The construction of the Brundan–Kleshchev map `R^{Λ₀}(ν) → H` only uses a few relations between
the Jucys–Murphy elements and the Coxeter generators of `H`.  This file packages them, so that the
construction ([BK09, §3.3, §4.3]) can be carried out once for abstract data, and the concrete
algebras (`kS_d`, `H_d(q)`) only have to be shown to carry such data.

Indexing is zero-based, as in categorification-lean's `KLRAlgebra`: strands are `0, …, d - 1`,
`x r` is BK's `x_{r+1}` and `s r` is BK's `s_{r+1}`, which swaps strands `r` and `r + 1`.  Values
of `x r` for `r ≥ d` and of `s r` for `r + 1 ≥ d` are irrelevant.

* `DegenerateData m k A d`: elements `s r`, `x r` of `A` satisfying the relations (3.2)–(3.5) of
  BK's degenerate affine Hecke algebra together with the level-one cyclotomic relation `x 0 = 0`,
  and such that each `x r` is annihilated by a product of powers of `x r - i`, `i` a residue in
  `ℤ/(m+2)ℤ` (BK cite [K1, Lemma 7.1.2] for this).
* `HeckeData m k q A d`: elements `T r`, `X r` of `A` satisfying the relations (4.2)–(4.5) of BK's
  affine Hecke algebra together with the level-one cyclotomic relation `X 0 = 1`, and such that
  each `X r` is annihilated by a product of powers of `X r - q ^ i`, `i < m + 2` (BK cite
  [G, Lemma 4.7]).
-/

namespace BrundanKleshchev

/-- Degenerate affine Hecke relations at level one ([BK09, (3.2)–(3.5)] and `x_1 = 0`), with the
eigenvalues of the `x r` among the residues `0, 1, …, m + 1` of `k`. -/
structure DegenerateData (m : ℕ) (k A : Type*) [Field k] [Ring A] [Algebra k A] (d : ℕ) where
  /-- BK's `s_{r+1}`. -/
  s : ℕ → A
  /-- BK's `x_{r+1}`. -/
  x : ℕ → A
  x_zero : x 0 = 0
  x_comm : ∀ r t, x r * x t = x t * x r
  s_mul_self : ∀ r, r + 1 < d → s r * s r = 1
  braid : ∀ r, r + 2 < d → s r * s (r + 1) * s r = s (r + 1) * s r * s (r + 1)
  s_comm : ∀ r t, r + 1 < t → t + 1 < d → s r * s t = s t * s r
  s_x_succ : ∀ r, r + 1 < d → s r * x (r + 1) = x r * s r + 1
  s_x_comm : ∀ r t, r + 1 < d → t < d → t ≠ r → t ≠ r + 1 → s r * x t = x t * s r
  /-- The eigenvalues of `x r` are residues ([K1, Lemma 7.1.2]). -/
  annihilated : ∀ r, r < d → ∃ N : ℕ,
    ((List.finRange (m + 2)).map fun i => (x r - algebraMap k A (i.val : k)) ^ N).prod = 0

/-- Affine Hecke relations at level one ([BK09, (4.2)–(4.5)] and `X_1 = 1`), with the eigenvalues
of the `X r` among `1, q, …, q ^ (m + 1)`. -/
structure HeckeData (m : ℕ) (k : Type*) [Field k] (q : k) (A : Type*) [Ring A] [Algebra k A]
    (d : ℕ) where
  /-- BK's `T_{r+1}`. -/
  T : ℕ → A
  /-- BK's `X_{r+1}`. -/
  X : ℕ → A
  /-- BK's `X_{r+1}^{-1}`. -/
  Xinv : ℕ → A
  X_mul_Xinv : ∀ r, X r * Xinv r = 1
  Xinv_mul_X : ∀ r, Xinv r * X r = 1
  X_zero : X 0 = 1
  X_comm : ∀ r t, X r * X t = X t * X r
  T_X_T : ∀ r, r + 1 < d → T r * X r * T r = algebraMap k A q * X (r + 1)
  T_X_comm : ∀ r t, r + 1 < d → t < d → t ≠ r → t ≠ r + 1 → T r * X t = X t * T r
  T_mul_self : ∀ r, r + 1 < d → T r * T r = (q - 1) • T r + algebraMap k A q
  braid : ∀ r, r + 2 < d → T r * T (r + 1) * T r = T (r + 1) * T r * T (r + 1)
  T_comm : ∀ r t, r + 1 < t → t + 1 < d → T r * T t = T t * T r
  /-- The eigenvalues of `X r` are powers of `q` ([G, Lemma 4.7]). -/
  annihilated : ∀ r, r < d → ∃ N : ℕ,
    ((List.finRange (m + 2)).map fun i => (X r - algebraMap k A (q ^ i.val)) ^ N).prod = 0

end BrundanKleshchev
