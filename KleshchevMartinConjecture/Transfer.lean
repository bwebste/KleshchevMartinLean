/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.SimpleModule.Basic
import KleshchevMartin.Theorem.SelfExtension

/-!
# Split self-extensions of simple modules, and how the property transfers

`SelfExtSplits A` says that every self-extension `0 → D → X → D → 0` of a simple `A`-module `D` splits,
that is, `Ext¹_A(D, D) = 0`.  It passes

* along ring isomorphisms (`SelfExtSplits.of_ringEquiv`),
* to finite products of rings (`SelfExtSplits.pi`): a simple module of `∏ i, A i` is a module over a
  single factor, and so is each of its self-extensions;
* from the finite-dimensional form of `KleshchevMartin`'s Theorem A
  (`KleshchevMartin.theoremA_unconditional`) to all modules, for a finite-dimensional algebra
  (`SelfExtSplits.of_finite`): simple modules and their self-extensions are then finite-dimensional.

The first two come from one argument (`splits_of_surjective`): if `R`-modules are restrictions of
`S`-modules along a surjective ring map `R → S`, the `R`- and `S`-submodules agree.
-/

universe u v

noncomputable section

namespace KleshchevMartinConjecture

/-- Every self-extension of a simple `A`-module splits, that is, `Ext¹_A(D, D) = 0` for every simple
`A`-module `D` (modules in universe `v`). -/
def SelfExtSplits (A : Type u) [Ring A] : Prop :=
  ∀ (D X : Type v) [AddCommGroup D] [Module A D] [AddCommGroup X] [Module A X]
    [IsSimpleModule A D] (f : D →ₗ[A] X) (g : X →ₗ[A] D), Function.Injective f →
    Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    ∃ s : D →ₗ[A] X, g.comp s = LinearMap.id

section Surjective

variable {R S : Type*} [Ring R] [Ring S] (π : R →+* S)

/-- An `S`-submodule, as an `R`-submodule, when `R` acts through `π : R → S`. -/
private def restrictSub {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    (hM : ∀ (r : R) (x : M), r • x = π r • x) (N : Submodule S M) : Submodule R M where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' r x hx := by
    rw [hM]
    exact N.smul_mem _ hx

/-- A simple `R`-module on which `R` acts through `π : R → S` is a simple `S`-module. -/
private theorem isSimpleModule_of_surjective {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    (hM : ∀ (r : R) (x : M), r • x = π r • x) [IsSimpleModule R M] : IsSimpleModule S M := by
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  have : Nontrivial (Submodule S M) := (Submodule.nontrivial_iff S).mpr inferInstance
  refine { eq_bot_or_eq_top := fun N => ?_ }
  rcases IsSimpleOrder.eq_bot_or_eq_top (restrictSub π hM N) with h | h
  · left
    ext x
    simpa [restrictSub] using SetLike.ext_iff.mp h x
  · right
    ext x
    simpa [restrictSub] using SetLike.ext_iff.mp h x

/-- An `R`-linear map between modules on which `R` acts through a surjection `π : R → S` is
`S`-linear. -/
private def toS (hπ : Function.Surjective π) {M N : Type*} [AddCommGroup M] [Module R M]
    [Module S M] [AddCommGroup N] [Module R N] [Module S N]
    (hM : ∀ (r : R) (x : M), r • x = π r • x) (hN : ∀ (r : R) (x : N), r • x = π r • x)
    (f : M →ₗ[R] N) : M →ₗ[S] N where
  toFun := f
  map_add' := f.map_add
  map_smul' s x := by
    obtain ⟨r, rfl⟩ := hπ s
    rw [RingHom.id_apply, ← hM, f.map_smul, hN]

/-- An `S`-linear map is `R`-linear when `R` acts through `π : R → S`. -/
private def ofS {M N : Type*} [AddCommGroup M] [Module R M] [Module S M] [AddCommGroup N]
    [Module R N] [Module S N] (hM : ∀ (r : R) (x : M), r • x = π r • x)
    (hN : ∀ (r : R) (x : N), r • x = π r • x) (f : M →ₗ[S] N) : M →ₗ[R] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    rw [RingHom.id_apply, hM, f.map_smul, hN]

/-- If `R` acts on `D` and `X` through a surjection `π : R → S` and `S` has split self-extensions,
then the self-extension `0 → D → X → D → 0` splits. -/
private theorem splits_of_surjective (hπ : Function.Surjective π) (h : SelfExtSplits.{_, v} S)
    {D X : Type v} [AddCommGroup D] [Module R D] [Module S D] [AddCommGroup X] [Module R X]
    [Module S X] (hD : ∀ (r : R) (x : D), r • x = π r • x)
    (hX : ∀ (r : R) (x : X), r • x = π r • x) [IsSimpleModule R D]
    (f : D →ₗ[R] X) (g : X →ₗ[R] D) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) : ∃ s : D →ₗ[R] X, g.comp s = LinearMap.id := by
  have := isSimpleModule_of_surjective π hD
  obtain ⟨s, hs⟩ := h D X (toS π hπ hD hX f) (toS π hπ hX hD g) hf hg (by
    ext x
    simpa [toS, LinearMap.mem_range, LinearMap.mem_ker] using SetLike.ext_iff.mp hfg x)
  exact ⟨ofS π hD hX s, LinearMap.ext fun x => LinearMap.congr_fun hs x⟩

end Surjective

/-- Split self-extensions transfer along ring isomorphisms. -/
theorem SelfExtSplits.of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    (h : SelfExtSplits.{_, v} B) : SelfExtSplits.{_, v} A := by
  intro D X _ _ _ _ _ f g hf hg hfg
  let _ : Module B D := Module.compHom D e.symm.toRingHom
  let _ : Module B X := Module.compHom X e.symm.toRingHom
  exact splits_of_surjective e.toRingHom e.surjective h
    (fun r x => by
      change r • x = e.symm (e r) • x
      rw [e.symm_apply_apply])
    (fun r x => by
      change r • x = e.symm (e r) • x
      rw [e.symm_apply_apply])
    f g hf hg hfg

section Pi

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Ring (A i)]

/-- The unit of the factor `A i`, a central idempotent of `∏ j, A j`. -/
private theorem single_one_mul (i : ι) (r : ∀ j, A j) :
    (Pi.single i 1 : ∀ j, A j) * r = Pi.single i (r i) := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [hl]

private theorem mul_single_one (i : ι) (r : ∀ j, A j) :
    r * (Pi.single i 1 : ∀ j, A j) = Pi.single i (r i) := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [hl]

private theorem single_one_mul_single_one {i j : ι} (hij : j ≠ i) :
    (Pi.single j 1 : ∀ l, A l) * Pi.single i 1 = 0 := by
  rw [single_one_mul, Pi.single_eq_of_ne hij, Pi.single_zero]

private theorem single_one_mul_self (i : ι) :
    (Pi.single i 1 : ∀ l, A l) * Pi.single i 1 = Pi.single i 1 := by
  rw [single_one_mul, Pi.single_eq_same]

/-- A module over `∏ j, A j` on which the unit of `A i` acts as the identity, as an `A i`-module. -/
private abbrev moduleOfSingle (i : ι) {M : Type*} [AddCommGroup M] [Module (∀ j, A j) M]
    (hM : ∀ x : M, (Pi.single i 1 : ∀ j, A j) • x = x) : Module (A i) M where
  smul a x := (Pi.single i a : ∀ j, A j) • x
  one_smul x := hM x
  mul_smul a b x := by
    change (Pi.single i (a * b) : ∀ j, A j) • x = Pi.single i a • Pi.single i b • x
    rw [Pi.single_mul, mul_smul]
  smul_zero a := smul_zero _
  smul_add a x y := smul_add _ _ _
  add_smul a b x := by
    change (Pi.single i (a + b) : ∀ j, A j) • x = Pi.single i a • x + Pi.single i b • x
    rw [Pi.single_add, add_smul]
  zero_smul x := by
    change (Pi.single i 0 : ∀ j, A j) • x = 0
    rw [Pi.single_zero, zero_smul]

/-- On a module where the unit of `A i` acts as the identity, `∏ j, A j` acts through `A i`. -/
private theorem smul_eq_single {i : ι} {M : Type*} [AddCommGroup M] [Module (∀ j, A j) M]
    (hM : ∀ x : M, (Pi.single i 1 : ∀ j, A j) • x = x) (r : ∀ j, A j) (x : M) :
    r • x = (Pi.single i (r i) : ∀ j, A j) • x := by
  conv_lhs => rw [← hM x, smul_smul, mul_single_one]

variable [Fintype ι]

/-- Split self-extensions pass to finite products of rings. -/
theorem SelfExtSplits.pi (h : ∀ i, SelfExtSplits.{_, v} (A i)) :
    SelfExtSplits.{_, v} (∀ i, A i) := by
  intro D X _ _ _ _ _ f g hf hg hfg
  have hsum : ∀ {M : Type v} [AddCommGroup M] [Module (∀ j, A j) M] (x : M),
      ∑ j, (Pi.single j 1 : ∀ l, A l) • x = x := by
    intro M _ _ x
    rw [← Finset.sum_smul]
    have : ∑ j, (Pi.single j 1 : ∀ l, A l) = 1 := by
      simpa using Finset.univ_sum_single (1 : ∀ l, A l)
    rw [this, one_smul]
  -- Some factor's unit acts as the identity on `D`.
  obtain ⟨i, hiD⟩ : ∃ i, ∀ x : D, (Pi.single i 1 : ∀ j, A j) • x = x := by
    let K : ι → Submodule (∀ j, A j) D := fun j =>
      { carrier := {x | (Pi.single j 1 : ∀ l, A l) • x = 0}
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at *
          rw [smul_add, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := by
          intro r x hx
          simp only [Set.mem_ofPred_eq] at *
          rw [smul_smul, single_one_mul, ← mul_single_one, mul_smul, hx, smul_zero] }
    have : Nontrivial D := IsSimpleModule.nontrivial (∀ j, A j) D
    by_contra hne
    push Not at hne
    have hK : ∀ j, K j = ⊤ := by
      intro j
      rcases IsSimpleOrder.eq_bot_or_eq_top (K j) with hb | ht
      · exfalso
        obtain ⟨x, hx⟩ := hne j
        apply hx
        have hmem : (Pi.single j 1 : ∀ l, A l) • x - x ∈ K j := by
          change (Pi.single j 1 : ∀ l, A l) • ((Pi.single j 1 : ∀ l, A l) • x - x) = 0
          rw [smul_sub, smul_smul, single_one_mul_self, sub_self]
        rw [hb, Submodule.mem_bot, sub_eq_zero] at hmem
        exact hmem
      · exact ht
    obtain ⟨x, hx⟩ := exists_ne (0 : D)
    apply hx
    rw [← hsum x]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : x ∈ K j := by rw [hK j]; exact Submodule.mem_top
    exact this
  -- The other units act as zero on `X`, so the unit of `A i` acts as the identity there too.
  have hjD : ∀ j, j ≠ i → ∀ x : D, (Pi.single j 1 : ∀ l, A l) • x = 0 := by
    intro j hj x
    rw [← hiD x, smul_smul, single_one_mul_single_one hj, zero_smul]
  have hjX : ∀ j, j ≠ i → ∀ y : X, (Pi.single j 1 : ∀ l, A l) • y = 0 := by
    intro j hj y
    have hker : (Pi.single j 1 : ∀ l, A l) • y ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, g.map_smul, hjD j hj]
    rw [← hfg] at hker
    obtain ⟨z, hz⟩ := hker
    calc (Pi.single j 1 : ∀ l, A l) • y
        = (Pi.single j 1 : ∀ l, A l) • (Pi.single j 1 : ∀ l, A l) • y := by
          rw [smul_smul, single_one_mul_self]
      _ = (Pi.single j 1 : ∀ l, A l) • f z := by rw [hz]
      _ = f ((Pi.single j 1 : ∀ l, A l) • z) := (f.map_smul _ _).symm
      _ = 0 := by rw [hjD j hj, f.map_zero]
  have hiX : ∀ y : X, (Pi.single i 1 : ∀ j, A j) • y = y := by
    intro y
    conv_rhs => rw [← hsum y]
    rw [Finset.sum_eq_single i (fun j _ hj => hjX j hj y) (by simp)]
  let _ : Module (A i) D := moduleOfSingle i hiD
  let _ : Module (A i) X := moduleOfSingle i hiX
  exact splits_of_surjective (Pi.evalRingHom A i)
    (fun a => ⟨Pi.single i a, Pi.single_eq_same i a⟩) (h i)
    (smul_eq_single hiD) (smul_eq_single hiX) f g hf hg hfg

end Pi

/-- For a finite-dimensional algebra, the finite-dimensional form of `KleshchevMartin`'s Theorem A
(the shape of `KleshchevMartin.theoremA_unconditional`) gives split self-extensions for all modules:
simple modules are cyclic, hence finite-dimensional, and so are their self-extensions. -/
theorem SelfExtSplits.of_finite (k : Type v) [Field k] (A : Type*) [Ring A] [Algebra k A]
    [Module.Finite k A]
    (h : ∀ {D X : ModuleCat.{v} A} {f : D →ₗ[A] X} {g : X →ₗ[A] D} [IsSimpleModule A D],
      KleshchevMartin.SelfExtension f g →
      letI := Module.restrictScalars k A D
      letI := Module.restrictScalars k A X
      FiniteDimensional k D → FiniteDimensional k X → ∃ s : D →ₗ[A] X, g.comp s = LinearMap.id) :
    SelfExtSplits.{_, v} A := by
  intro D X _ _ _ _ _ f g hf hg hfg
  let _ : Module k D := Module.restrictScalars k A D
  let _ : Module k X := Module.restrictScalars k A X
  have : IsScalarTower k A D := IsScalarTower.restrictScalars k A D
  have : IsScalarTower k A X := IsScalarTower.restrictScalars k A X
  have hD : FiniteDimensional k D := by
    have : Nontrivial D := IsSimpleModule.nontrivial A D
    obtain ⟨x, hx⟩ := exists_ne (0 : D)
    exact Module.Finite.of_surjective ((LinearMap.toSpanSingleton A D x).restrictScalars k)
      ((isSimpleModule_iff_toSpanSingleton_surjective.mp ‹_›).2 x hx)
  have hX : FiniteDimensional k X := by
    refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker (g.restrictScalars k) ?_ ?_⟩
    · exact IsNoetherian.noetherian _
    · have hrange : (⊤ ⊓ LinearMap.ker (g.restrictScalars k) : Submodule k X) =
          Submodule.map (f.restrictScalars k) ⊤ := by
        ext y
        simpa [LinearMap.mem_ker, LinearMap.mem_range] using (SetLike.ext_iff.mp hfg y).symm
      rw [hrange]
      exact Module.Finite.fg_top.map _
  exact h (D := ModuleCat.of A D) (X := ModuleCat.of A X) (f := f) (g := g) ⟨hf, hg, hfg⟩ hD hX

end KleshchevMartinConjecture
