/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.MainTheorem
import BrundanKleshchev.KLR.DimensionQuiver
import KleshchevMartin.MainTheorem
import KleshchevMartinConjecture.Conditions
import KleshchevMartinConjecture.Transfer

/-!
# Self-extensions of simple modules of `kS_d` and `H_d(q)`, `e ≥ 3`

Kleshchev and Martin conjectured that a simple module of a symmetric group in odd characteristic has no
nonsplit self-extension.  `KleshchevMartin` proves the corresponding statement for the level-one cyclotomic
KLR algebras `R^{Λ₀}(β)` of type `A^{(1)}_{e-1}`, `e ≥ 3`, for any KLR parameters `Q` satisfying its standing
conditions (`KleshchevMartin.theoremA_unconditional`).  BK's parameters satisfy them
(`KleshchevMartinConjecture.Conditions`), and the Brundan–Kleshchev isomorphisms
`R^{Λ₀}_d ≅ kS_d` (`char k = e`) and `R^{Λ₀}_d ≅ H_d(q)` (`q` a primitive `e`-th root of unity) carry the
statement to the group algebra and the Hecke algebra (`KleshchevMartinConjecture.Transfer`).

Since these algebras are finite-dimensional, so is every simple module and every self-extension of one; the
statements below need no finiteness hypothesis.
-/

open Categorification.KLR BrundanKleshchev

noncomputable section

namespace KleshchevMartinConjecture

universe v

/-- `KleshchevMartin`'s Theorem A for one block `R^{Λ₀}(ν)` of BK's quiver, `e = m + 3`: every
self-extension of a simple module splits. -/
theorem selfExtSplits_block (m : ℕ) (k : Type v) [Field k] (d : ℕ) (ν : Sym (Fin (m + 1 + 2)) d) :
    SelfExtSplits.{_, v} (CycKLR k (Quiver.Q (m := m + 1) k) (Quiver.a (m := m + 1) k)
      (ν : Multiset (Fin (m + 1 + 2)))) := by
  have : Module.Finite k (CycKLRΛ₀ (m + 1) k d) :=
    Module.finite_of_finrank_pos ((finrank_cycKLRΛ₀ (m + 1) k d).symm ▸ Nat.factorial_pos d)
  have hν : Module.Finite k (CycKLR k (Quiver.Q (m := m + 1) k) (Quiver.a (m := m + 1) k)
      (ν : Multiset (Fin (m + 1 + 2)))) :=
    Module.Finite.of_surjective (LinearMap.proj (R := k) (φ := fun ν : Sym (Fin (m + 1 + 2)) d =>
      CycKLR k (Quiver.Q (m := m + 1) k) (Quiver.a (m := m + 1) k) (ν : Multiset (Fin (m + 1 + 2))))
      ν) (fun x => ⟨Pi.single ν x, by rw [LinearMap.proj_apply, Pi.single_eq_same]⟩)
  have : Module.Finite k (CycKLR k (Quiver.Q (m := m + 1) k) (KleshchevMartin.AffineA.a (m := m) k)
      (ν : Multiset (Fin (m + 1 + 2)))) := hν
  show SelfExtSplits.{_, v} (CycKLR k (Quiver.Q (m := m + 1) k)
    (KleshchevMartin.AffineA.a (m := m) k) (ν : Multiset (Fin (m + 1 + 2))))
  exact SelfExtSplits.of_finite k _ (fun E => KleshchevMartin.theoremA_unconditional (n := m)
    (quiver_hQ k) (quiver_hlead k) (quiver_hdeg k) (quiver_hQlin k) E)

/-- `KleshchevMartin`'s Theorem A for `R^{Λ₀}_d = ∏_ν R^{Λ₀}(ν)` of BK's quiver, `e = m + 3`. -/
theorem selfExtSplits_cycKLRΛ₀ (m : ℕ) (k : Type v) [Field k] (d : ℕ) :
    SelfExtSplits.{_, v} (CycKLRΛ₀ (m + 1) k d) :=
  SelfExtSplits.pi (A := fun ν : Sym (Fin (m + 1 + 2)) d =>
    CycKLR k (Quiver.Q (m := m + 1) k) (Quiver.a (m := m + 1) k) (ν : Multiset (Fin (m + 1 + 2))))
    (selfExtSplits_block m k d)

/-- **Self-extensions of simple `kS_d`-modules split** in characteristic `e = m + 3 ≥ 3` (the
Kleshchev–Martin conjecture): if `D` is a simple `kS_d`-module and `0 → D → X → D → 0` is exact, then the
sequence splits.  `KleshchevMartin`'s Theorem A transported along BK's isomorphism
`R^{Λ₀}_d ≅ kS_d`. -/
theorem symmetricGroup (m : ℕ) (k : Type v) [Field k] [CharP k (m + 3)] (d : ℕ)
    {D X : Type v} [AddCommGroup D] [Module (MonoidAlgebra k (Equiv.Perm (Fin d))) D]
    [IsSimpleModule (MonoidAlgebra k (Equiv.Perm (Fin d))) D]
    [AddCommGroup X] [Module (MonoidAlgebra k (Equiv.Perm (Fin d))) X]
    (f : D →ₗ[MonoidAlgebra k (Equiv.Perm (Fin d))] X)
    (g : X →ₗ[MonoidAlgebra k (Equiv.Perm (Fin d))] D)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    ∃ s : D →ₗ[MonoidAlgebra k (Equiv.Perm (Fin d))] X, g.comp s = LinearMap.id := by
  have : CharP k (m + 1 + 2) := ‹CharP k (m + 3)›
  obtain ⟨φ⟩ := brundanKleshchev_symmetricGroup (m + 1) k d
  exact SelfExtSplits.of_ringEquiv φ.symm.toRingEquiv (selfExtSplits_cycKLRΛ₀ m k d)
    D X f g hf hg hfg

/-- **Self-extensions of simple `H_d(q)`-modules split** for `q` a primitive `e`-th root of unity,
`e = m + 3 ≥ 3`: if `D` is a simple `H_d(q)`-module and `0 → D → X → D → 0` is exact, then the sequence
splits.  `KleshchevMartin`'s Theorem A transported along BK's isomorphism `R^{Λ₀}_d ≅ H_d(q)`. -/
theorem hecke (m : ℕ) (k : Type v) [Field k] (q : k) (hq : IsPrimitiveRoot q (m + 3)) (d : ℕ)
    {D X : Type v} [AddCommGroup D] [Module (IwahoriHecke k q d) D]
    [IsSimpleModule (IwahoriHecke k q d) D]
    [AddCommGroup X] [Module (IwahoriHecke k q d) X]
    (f : D →ₗ[IwahoriHecke k q d] X) (g : X →ₗ[IwahoriHecke k q d] D)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    ∃ s : D →ₗ[IwahoriHecke k q d] X, g.comp s = LinearMap.id := by
  obtain ⟨φ⟩ := brundanKleshchev_hecke (m + 1) k q hq d
  exact SelfExtSplits.of_ringEquiv φ.symm.toRingEquiv (selfExtSplits_cycKLRΛ₀ m k d)
    D X f g hf hg hfg

end KleshchevMartinConjecture
