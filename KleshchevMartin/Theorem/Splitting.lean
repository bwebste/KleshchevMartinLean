/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.Induction
import KleshchevMartin.Crystal.EFMultiplicity

/-! # Proof of `prop:splitting`

The divided adjunction turns a section into a surjection onto the nonsplit
self-extension. The EF multiplicity and semisimple lifting then force the series
at the splitting index to be nonzero. -/

open Categorification Categorification.KLR Polynomial KLR.CyclotomicAction

namespace KleshchevMartin
noncomputable section

open CategoryTheory Crystal KleshchevMartin.DividedPowers
open AffineA (RD wt cyc cyc_eq)
open CategoryTheory.Limits
open scoped ZeroObject

universe v

/-! ## Module-level lemmas -/

section Modules

variable {A D X P V U : Type*} [Ring A] [AddCommGroup D] [Module A D]
  [AddCommGroup V] [Module A V] [AddCommGroup U] [Module A U] [AddCommGroup X] [Module A X] [AddCommGroup P] [Module A P]

/-- A nonsplit self-extension is uniserial: a map whose composite with the quotient
is onto is itself onto (paper, prop:splitting step (3)). -/
theorem surjective_of_comp [IsSimpleModule A D] {f : D →ₗ[A] X} {g : X →ₗ[A] D}
    (E : SelfExtension f g) (ns : ¬ ∃ s : D →ₗ[A] X, g.comp s = LinearMap.id)
    (θ : P →ₗ[A] X) (h : Function.Surjective (g.comp θ)) : Function.Surjective θ := by
  have hker : ∀ x, x ∈ LinearMap.ker g ↔ ∃ d, f d = x := fun x => by
    rw [← LinearMap.mem_range, E.exact]
  by_cases hk : LinearMap.ker g ≤ LinearMap.range θ
  · intro x
    obtain ⟨p, hp⟩ := h (g x)
    have : x - θ p ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (hp.symm)
    obtain ⟨q, hq⟩ := hk this
    exact ⟨p + q, by rw [map_add, hq, add_sub_cancel]⟩
  · exfalso
    have disj : ∀ w ∈ LinearMap.range θ, g w = 0 → w = 0 := by
      intro w hw hgw
      by_contra hne
      apply hk
      intro z hz
      obtain ⟨d, rfl⟩ := (hker z).mp hz
      obtain ⟨d0, hd0⟩ := (hker w).mp (LinearMap.mem_ker.mpr hgw)
      have hd0ne : d0 ≠ 0 := fun h0 => hne (by rw [← hd0, h0, map_zero])
      obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hd0ne d
      have : f d = a • w := by
        rw [← hd0, ← map_smul, ← ha]; rfl
      rw [this]
      exact Submodule.smul_mem _ a hw
    let gY : LinearMap.range θ →ₗ[A] D := g.domRestrict (LinearMap.range θ)
    have hinj : Function.Injective gY := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (disj w.1 w.2 hw)
    have hsurj : Function.Surjective gY := by
      intro d
      obtain ⟨p, hp⟩ := h d
      exact ⟨⟨θ p, p, rfl⟩, hp⟩
    let e := LinearEquiv.ofBijective gY ⟨hinj, hsurj⟩
    exact ns ⟨(LinearMap.range θ).subtype.comp e.symm.toLinearMap, by
      ext d
      exact e.apply_symm_apply d⟩

/-- A surjection out of a semisimple module has a right inverse on every map
(semisimple lifting in paper, prop:splitting step (4)). -/
theorem exists_lift_of_surjective [IsSemisimpleModule A P]
    (ε : P →ₗ[A] V) (hε : Function.Surjective ε) (α : U →ₗ[A] V) :
    ∃ l : U →ₗ[A] P, ε.comp l = α := by
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker ε)
  have hinj : Function.Injective (ε.domRestrict C) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : (c : P) ∈ LinearMap.ker ε := hc
    have h2 : (c : P) ∈ C := c.2
    exact Subtype.ext ((Submodule.disjoint_def.mp hC.disjoint) _ h1 h2)
  have hsurj : Function.Surjective (ε.domRestrict C) := by
    intro v
    obtain ⟨p, rfl⟩ := hε v
    have : p ∈ LinearMap.ker ε ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp this
    exact ⟨⟨c, hc⟩, by simp [LinearMap.mem_ker.mp hy]⟩
  let e := LinearEquiv.ofBijective (ε.domRestrict C) ⟨hinj, hsurj⟩
  exact ⟨C.subtype.comp (e.symm.toLinearMap.comp α), by
    ext u
    exact e.apply_symm_apply (α u)⟩

/-- A self-extension of a nonzero simple module is not a quotient of a simple module. -/
theorem no_surjection_from_simple [IsSimpleModule A D]
    {f : D →ₗ[A] V} {g : V →ₗ[A] D} (E : SelfExtension f g) [IsSimpleModule A U]
    (ε : U →ₗ[A] V) (hε : Function.Surjective ε) : False := by
  have := IsSimpleModule.nontrivial A D
  rcases eq_bot_or_eq_top (LinearMap.ker ε) with h | h
  · let e := LinearEquiv.ofBijective ε ⟨LinearMap.ker_eq_bot.mp h, hε⟩
    have : IsSimpleModule A V := IsSimpleModule.congr e.symm
    obtain ⟨d, hd⟩ := exists_ne (0 : D)
    rcases eq_bot_or_eq_top (LinearMap.range f) with h' | h'
    · apply hd
      apply E.inj
      have : f d ∈ LinearMap.range f := ⟨d, rfl⟩
      rw [h'] at this
      simpa using this
    · obtain ⟨x, rfl⟩ := E.surj d
      apply hd
      have : x ∈ LinearMap.ker g := by rw [← E.exact, h']; trivial
      exact this
  · obtain ⟨d, hd⟩ := exists_ne (0 : D)
    obtain ⟨x, rfl⟩ := E.surj d
    obtain ⟨u, rfl⟩ := hε x
    have : u ∈ LinearMap.ker ε := by rw [h]; trivial
    apply hd
    rw [LinearMap.mem_ker.mp this, map_zero]

end Modules

/-! ## The series and the polynomial action -/

section Series

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
variable {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
variable {hQ : KLRSymm Q}
    {hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat}
variable [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]

/-- If the series at `l` vanishes, every element of the algebra generated by the
coefficients of `p_l` acts on `X` by a scalar (paper, prop:splitting step (4)). -/
theorem adjoin_acts_by_scalar (E : SelfExtension f g) (l : I)
    (h0 : blockSeries hQ hQlin E l = 0) (c : B β)
    (hc : c ∈ Algebra.adjoin k (Set.range (z k Q (cyc k κ) β l))) :
    ∃ t : k, ∀ y : X, c • y = algebraMap k (B β) t • y := by
  let := Module.restrictScalars k (B β) D
  let := Module.restrictScalars k (B β) X
  let := IsScalarTower.restrictScalars k (B β) D
  let := IsScalarTower.restrictScalars k (B β) X
  have hp := SelfExtension.p_coeff κ (cyc_eq k κ) (fun j l h => by
    obtain ⟨c, hc, eq⟩ := hQlin j l h
    exact ⟨c, _, hc, eq⟩) hQ E l
  have hs : ∀ r, SelfExtension.series κ (cyc_eq k κ) (fun j l h => by
    obtain ⟨c, hc, eq⟩ := hQlin j l h
    exact ⟨c, _, hc, eq⟩) hQ E l r = 0 := fun r => congrFun h0 r
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    refine ⟨if r = 0 then 1 else 0, fun y => ?_⟩
    have h := hp r y
    rw [hs r, zero_smul, add_zero] at h
    rw [algebraMap_smul]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using h
    · have hr' : r ≠ 0 := hr.ne'
      simp only [hr', ↓reduceIte, zero_smul] at h ⊢
      exact ((isUnit_one.neg.pow r).smul_eq_zero).mp h
  | algebraMap r => exact ⟨r, fun y => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, fun z => by rw [add_smul, hs, ht, map_add, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨t * s, fun z => ?_⟩
    rw [mul_smul, ht, ← mul_smul, ← Algebra.commutes, mul_smul, hs, ← mul_smul, ← map_mul]

/-- Paper, prop:splitting step (4): if `ν θ` lifts through a surjection `θ : P → X` from a module
whose endomorphisms are central polynomials in the coefficients of `p_i`, the series at `i`
is nonzero. -/
theorem series_ne_zero (E : SelfExtension f g) (i : I)
    {P : ModuleCat.{v} (B β)} (hP : polynomialAction i P) (θ : P →ₗ[B β] X)
    (hθ : Function.Surjective θ) (ψ : P →ₗ[B β] P)
    (hψ : ∀ y, θ (ψ y) = SelfExtension.nu f g (θ y)) :
    blockSeries hQ hQlin E i ≠ 0 := by
  intro h0
  let := Module.restrictScalars k (B β) X
  let := IsScalarTower.restrictScalars k (B β) X
  obtain ⟨c, hc, hcψ⟩ := hP (ModuleCat.ofHom ψ)
  obtain ⟨t, ht⟩ := adjoin_acts_by_scalar E i h0 c hc
  have hnu : ∀ z : X, SelfExtension.nu f g z = t • z := by
    intro z
    obtain ⟨y, rfl⟩ := hθ z
    have e1 : ψ y = c • y := hcψ y
    rw [← hψ, e1, map_smul, ht, ← algebraMap_smul (B β) t]
  have h2 : ∀ z : X, SelfExtension.nu f g (SelfExtension.nu f g z) = 0 := fun z => by
    have := LinearMap.congr_fun (SelfExtension.nu_sq E) z
    simpa [sq] using this
  have := IsSimpleModule.nontrivial (B β) D
  obtain ⟨d, hd⟩ := exists_ne (0 : D)
  obtain ⟨x, hx⟩ := E.surj d
  have hx0 : x ≠ 0 := fun h => hd (by rw [← hx, h, map_zero])
  have h3 : t • t • x = 0 := by
    rw [← hnu, ← hnu, h2]
  have ht0 : t = 0 := by
    rcases smul_eq_zero.mp h3 with h | h
    · exact h
    · exact (smul_eq_zero.mp h).resolve_right hx0
  have h4 := hnu x
  rw [ht0, zero_smul] at h4
  apply hd
  have : f (g x) = 0 := h4
  rw [hx] at this
  exact (map_eq_zero_iff f E.inj).mp this

/-- A self-extension with a section has vanishing series (paper, prop:splitting step (1)). -/
theorem series_eq_zero_of_section (E : SelfExtension f g) (j : I)
    (sec : ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id) :
    blockSeries hQ hQlin E j = 0 := by
  let := Module.restrictScalars k (B β) D
  let := Module.restrictScalars k (B β) X
  let := IsScalarTower.restrictScalars k (B β) D
  let := IsScalarTower.restrictScalars k (B β) X
  funext r
  by_contra ne
  exact SelfExtension.nonsplit κ (cyc_eq k κ) (fun j l h => by
    obtain ⟨c, hc, eq⟩ := hQlin j l h
    exact ⟨c, _, hc, eq⟩) hQ E j r ne sec

end Series

/-! ## Placed families -/

section Placed

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
local notation "pl" => restrictPow RD (wt κ) 0

/-- The block `γ` at its own weight. -/
abbrev blk (γ : Multiset I) : WeightBlocks RD (wt κ) (blockWeight RD (wt κ) γ) := ⟨γ, rfl⟩

variable {γ : Multiset (Fin (n + 3))} {U V W : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)}

theorem placedMap_zero : placedMap (0 : U →ₗ[B γ] V) = 0 := by
  funext x b
  by_cases h : γ = b.val
  · subst h
    rw [placedMap_self]
    simp
  · rw [placedMap_of_ne b _ h]
    rfl

theorem placedMap_add (u u' : U →ₗ[B γ] V) :
    placedMap (u + u') = placedMap u + placedMap u' := by
  funext x b
  change placedMap (u + u') x b = placedMap u x b + placedMap u' x b
  by_cases h : γ = b.val
  · subst h
    simp [placedMap_self]
  · rw [placedMap_of_ne b _ h, placedMap_of_ne b _ h, placedMap_of_ne b _ h]
    simp

theorem placedMap_injective {u u' : U →ₗ[B γ] V} (h : placedMap u = placedMap u') : u = u' := by
  have e := congr_fun (congr_fun h (blockWeight RD (wt κ) γ)) (blk γ)
  rw [placedMap_self (blk γ) u, placedMap_self (blk γ) u'] at e
  simp only [cancel_epi, cancel_mono] at e
  exact congrArg ModuleCat.Hom.hom e

theorem exists_placedMap (φ : pl U 0 ⟶ pl V 0) : ∃ v : U →ₗ[B γ] V, placedMap v = φ := by
  refine ⟨(eqToHom (restrictPow_zero_self (blk γ) U).symm ≫ φ _ (blk γ) ≫
    eqToHom (restrictPow_zero_self (blk γ) V)).hom, ?_⟩
  funext x b
  by_cases h : γ = b.val
  · obtain ⟨bv, hbv⟩ := b
    subst hbv
    subst h
    refine (placedMap_self (blk γ) _).trans ?_
    simp
  · rw [placedMap_of_ne b _ h]
    exact (placed_support 0 U x b (Ne.symm h)).eq_of_src _ _ |>.symm

theorem placedMap_sum {ι : Type*} (s : Finset ι) (u : ι → (U →ₗ[B γ] V)) :
    placedMap (∑ j ∈ s, u j) = ∑ j ∈ s, placedMap (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using placedMap_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, placedMap_add, ih]

theorem not_isZero_component [IsSimpleModule (B γ) U] :
    ¬ IsZero (pl U 0 (blockWeight RD (wt κ) γ) (blk γ)) := by
  have := IsSimpleModule.nontrivial (B γ) U
  intro h
  exact not_subsingleton U (ModuleCat.isZero_iff_subsingleton.mp
    (h.of_iso (eqToIso (restrictPow_zero_self (blk γ) U)).symm))

theorem placed_block_eq {γ' : Multiset (Fin (n + 3))} {U' : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ')}
    [IsSimpleModule (B γ) U] (e : pl U 0 ≅ pl U' 0) : γ = γ' := by
  by_contra ne
  exact not_isZero_component (U := U)
    ((placed_support 0 U' _ (blk γ) ne).of_iso (Pi.isoApp (Pi.isoApp e _) (blk γ)))

theorem eq_zero_of_component {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (φ : M ⟶ pl U 0)
    (h : φ (blockWeight RD (wt κ) γ) (blk γ) = 0) : φ = 0 := by
  funext x b
  by_cases hb : γ = b.val
  · obtain ⟨bv, hbv⟩ := b
    subst hbv
    subst hb
    exact h
  · exact (placed_support 0 U x b (Ne.symm hb)).eq_of_tgt _ _

theorem epi_of_surjective_component {x : Fin (n + 3) → ℤ} (b : WeightBlocks RD (wt κ) x)
    {U : ModuleCat.{v} (CycKLR k Q (cyc k κ) b.val)} {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (φ : M ⟶ pl U 0)
    (h : Function.Surjective (φ x b ≫ eqToHom (restrictPow_zero_self b U)).hom) : Epi φ := by
  refine ⟨fun {Z} h1 h2 w => ?_⟩
  funext x' b'
  by_cases hb : b.val = b'.val
  · obtain ⟨bv, rfl⟩ := b
    obtain ⟨bv', rfl⟩ := b'
    change bv = bv' at hb
    subst hb
    have e := congr_fun (congr_fun w _) ⟨bv, rfl⟩
    have hg : Function.Surjective (φ _ ⟨bv, rfl⟩).hom := by
      intro z
      obtain ⟨y, hy⟩ := h ((eqToIso (restrictPow_zero_self ⟨bv, rfl⟩ U)).toLinearEquiv z)
      refine ⟨y, ?_⟩
      apply (eqToIso (restrictPow_zero_self ⟨bv, rfl⟩ U)).toLinearEquiv.injective
      exact hy
    have : Epi (φ _ ⟨bv, rfl⟩) := (ModuleCat.epi_iff_surjective _).mpr hg
    exact (cancel_epi (φ _ ⟨bv, rfl⟩)).1 e
  · exact (placed_support 0 U x' b' (Ne.symm hb)).eq_of_src _ _

theorem eqToHom_hom_symm {R : Type*} [Ring R] {A A' : ModuleCat.{v} R} (E : A = A') (y : A') :
    (eqToHom E).hom ((eqToHom E.symm).hom y) = y := by
  subst E
  rfl

/-- The linear component of a morphism into a placed family, at the block of the placement. -/
def lin {x : Fin (n + 3) → ℤ} (b : WeightBlocks RD (wt κ) x)
    {U : ModuleCat.{v} (CycKLR k Q (cyc k κ) b.val)} {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (φ : M ⟶ pl U 0) : ↑(M x b) →ₗ[CycKLR k Q (cyc k κ) b.val] ↑U :=
  (φ x b ≫ eqToHom (restrictPow_zero_self b U)).hom

theorem lin_comp_placed {x : Fin (n + 3) → ℤ} (b : WeightBlocks RD (wt κ) x)
    {X D : ModuleCat.{v} (CycKLR k Q (cyc k κ) b.val)} {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (φ : M ⟶ pl X 0) (g : X →ₗ[CycKLR k Q (cyc k κ) b.val] D) :
    lin b (φ ≫ placedMap g) = g.comp (lin b φ) := by
  apply LinearMap.ext
  intro z
  change (eqToHom (restrictPow_zero_self b D)).hom ((placedMap g x b).hom ((φ x b).hom z)) =
    g ((eqToHom (restrictPow_zero_self b X)).hom ((φ x b).hom z))
  rw [placedMap_self b g]
  exact eqToHom_hom_symm (restrictPow_zero_self b D) _

theorem lin_comp_left {x : Fin (n + 3) → ℤ} (b : WeightBlocks RD (wt κ) x)
    {U : ModuleCat.{v} (CycKLR k Q (cyc k κ) b.val)} {M M' : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (ψ : M' ⟶ M) (θ : M ⟶ pl U 0) :
    lin b (ψ ≫ θ) = (lin b θ).comp (ψ x b).hom :=
  LinearMap.ext fun _ => rfl

theorem placed_id_ne_zero [IsSimpleModule (B γ) U] :
    (𝟙 (pl U 0) : pl U 0 ⟶ pl U 0) ≠ 0 := fun h =>
  not_isZero_component (U := U)
    ((IsZero.iff_id_eq_zero _).2 (congr_fun (congr_fun h (blockWeight RD (wt κ) γ)) (blk γ)))

theorem eq_zero_of_lin_eq_zero {x : Fin (n + 3) → ℤ} (b : WeightBlocks RD (wt κ) x)
    {U : ModuleCat.{v} (CycKLR k Q (cyc k κ) b.val)} {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (φ : M ⟶ pl U 0) (h : lin b φ = 0) : φ x b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (eqToIso (restrictPow_zero_self b U)).toLinearEquiv.injective
  have := LinearMap.congr_fun h z
  exact this.trans (map_zero (eqToIso (restrictPow_zero_self b U)).toLinearEquiv).symm

/-- Paper, prop:splitting step (3): the block component of a map `θ` into `X` whose composite
with the quotient is nonzero is onto, by uniseriality. -/
theorem lin_surjective {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
    [IsSimpleModule (B β) D] {f : D →ₗ[B β] X} {g : X →ₗ[B β] D} (E : SelfExtension f g)
    (ns : ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id)
    {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (θ : M ⟶ pl X 0) (hθ : θ ≫ placedMap g ≠ 0) :
    Function.Surjective (lin (blk β) θ) := by
  have hg : Function.Surjective (g.comp (lin (blk β) θ)) := by
    by_contra hns
    have h0 : g.comp (lin (blk β) θ) = 0 := by
      rcases eq_bot_or_eq_top (LinearMap.range (g.comp (lin (blk β) θ))) with h | h
      · exact LinearMap.range_eq_bot.mp h
      · exact absurd (LinearMap.range_eq_top.mp h) hns
    apply hθ
    apply eq_zero_of_component
    apply eq_zero_of_lin_eq_zero (blk β)
    exact (lin_comp_placed (blk β) θ g).trans h0
  exact surjective_of_comp E ns _ hg

end Placed

/-! ## The adjunction argument (paper, prop:splitting step (2)) -/

section Adjoint

variable {C : Type*} [Category* C] {F G : C ⥤ C} (adj : F ⊣ G)
  {pD pX pU pV : C} (pf : pD ⟶ pX) (pg : pX ⟶ pD) (pu : pU ⟶ pV) (pw : pV ⟶ pU)
  (ps : pU ⟶ pV) (d : G.obj pD ≅ pU) (x : G.obj pX ≅ pV)
  (sq1 : G.map pf ≫ x.hom = d.hom ≫ pu) (sq2 : G.map pg ≫ d.hom = x.hom ≫ pw)
  (hs : ps ≫ pw = 𝟙 pU)

include sq2 hs in
/-- The map `θ : F U → X` adjoint to the section has nonzero composite with `g`. -/
theorem adj_theta_comp :
    adj.homEquiv pU pD (((adj.homEquiv pU pX).symm (ps ≫ x.inv)) ≫ pg) = d.inv := by
  have key : x.inv ≫ G.map pg = pw ≫ d.inv := by
    calc x.inv ≫ G.map pg = x.inv ≫ (G.map pg ≫ d.hom) ≫ d.inv := by simp
      _ = x.inv ≫ (x.hom ≫ pw) ≫ d.inv := by rw [sq2]
      _ = pw ≫ d.inv := by simp
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, key,
    ← Category.assoc, hs, Category.id_comp]

include sq1 sq2 hs in
/-- Any `ψ` lifting `ν` through `θ` on the adjoint side gives an endomorphism of `F U`
with `ψ ≫ θ = θ ≫ (placed ν)`. -/
theorem adj_theta_lift (ψ : F.obj pU ⟶ F.obj pU)
    (hψ : adj.homEquiv pU (F.obj pU) ψ ≫ G.map ((adj.homEquiv pU pX).symm (ps ≫ x.inv)) =
      pu ≫ x.inv) :
    ψ ≫ (adj.homEquiv pU pX).symm (ps ≫ x.inv) = (adj.homEquiv pU pX).symm (ps ≫ x.inv) ≫ pg ≫ pf := by
  have key : x.inv ≫ G.map pg = pw ≫ d.inv := by
    calc x.inv ≫ G.map pg = x.inv ≫ (G.map pg ≫ d.hom) ≫ d.inv := by simp
      _ = x.inv ≫ (x.hom ≫ pw) ≫ d.inv := by rw [sq2]
      _ = pw ≫ d.inv := by simp
  have key1 : d.inv ≫ G.map pf = pu ≫ x.inv := by
    calc d.inv ≫ G.map pf = d.inv ≫ (G.map pf ≫ x.hom) ≫ x.inv := by simp
      _ = d.inv ≫ (d.hom ≫ pu) ≫ x.inv := by rw [sq1]
      _ = pu ≫ x.inv := by simp
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, hψ, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Functor.map_comp]
  calc pu ≫ x.inv = (ps ≫ pw) ≫ pu ≫ x.inv := by rw [hs, Category.id_comp]
    _ = ps ≫ pw ≫ d.inv ≫ G.map pf := by rw [← key1]; simp
    _ = ps ≫ (x.inv ≫ G.map pg) ≫ G.map pf := by rw [key]; simp
    _ = (ps ≫ x.inv) ≫ G.map pg ≫ G.map pf := by simp

variable {K : C} (j : G.obj (F.obj pU) ≅ K) (lam : pU ⟶ K)

include sq1 sq2 hs in
/-- If a map `lam : U → K` lifts the `pu` through the epimorphism `j⁻¹ ≫ G θ ≫ x`, then `ν`
lifts to an endomorphism of `F U` along `θ`. -/
theorem adj_lift_exists
    (hlam : lam ≫ (j.inv ≫ G.map ((adj.homEquiv pU pX).symm (ps ≫ x.inv)) ≫ x.hom) = pu) :
    ∃ ψ : F.obj pU ⟶ F.obj pU,
      ψ ≫ (adj.homEquiv pU pX).symm (ps ≫ x.inv) =
        (adj.homEquiv pU pX).symm (ps ≫ x.inv) ≫ pg ≫ pf := by
  refine ⟨(adj.homEquiv _ _).symm (lam ≫ j.inv), ?_⟩
  refine adj_theta_lift adj pf pg pu pw ps d x sq1 sq2 hs _ ?_
  rw [Equiv.apply_symm_apply, Category.assoc, ← hlam]
  simp

end Adjoint

/-! ## Lifting through a surjection from copies of a simple module -/

section Lifting

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
local notation "pl" => restrictPow RD (wt κ) 0
variable {γ : Multiset (Fin (n + 3))} {U V : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)}

/-- The sum map `U^c → V` of `c` linear maps. -/
def sumMap {c : ℕ} (v : Fin c → (U →ₗ[B γ] V)) : (Fin c → U) →ₗ[B γ] V :=
  ∑ r, (v r).comp (LinearMap.proj r)

theorem sumMap_apply {c : ℕ} (v : Fin c → (U →ₗ[B γ] V)) (z : Fin c → U) :
    sumMap v z = ∑ r, v r (z r) := by
  simp [sumMap, LinearMap.sum_apply]

/-- An epimorphism from copies of `U` onto `V` gives a surjection `U^c → V` on blocks. -/
theorem sum_surjective {c : ℕ} (ε : (⨁ fun _ : Fin c => pl U 0) ⟶ pl V 0) [Epi ε]
    (v : Fin c → (U →ₗ[B γ] V)) (hv : ∀ r, placedMap (v r) = biproduct.ι _ r ≫ ε) :
    Function.Surjective (sumMap v) := by
  classical
  by_contra hns
  let R := LinearMap.range (sumMap v)
  have hR : R ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.mp h)
  let W : ModuleCat.{v} (B γ) := ModuleCat.of (B γ) (V ⧸ R)
  have h0 : ε ≫ placedMap (D := V) (X := W) R.mkQ = 0 := by
    apply biproduct.hom_ext'
    intro r
    have hz : R.mkQ.comp (v r) = 0 := by
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single r y, ?_⟩
      rw [sumMap_apply, Finset.sum_eq_single r]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [Limits.comp_zero, ← Category.assoc, ← hv r]
    have hc := placedMap_comp (D := U) (X := V) (Y := W) (v r) R.mkQ
    rw [hz, placedMap_zero] at hc
    exact hc.symm
  have h1 : placedMap (D := V) (X := W) R.mkQ = 0 :=
    (cancel_epi ε).1 (h0.trans (Limits.comp_zero).symm)
  have h2 : R.mkQ = 0 := placedMap_injective (h1.trans placedMap_zero.symm)
  apply hR
  rw [← Submodule.ker_mkQ R, h2, LinearMap.ker_zero]

/-- Semisimple lifting in the category of families (paper, prop:splitting step (4)). -/
theorem exists_lift_biproduct [IsSimpleModule (B γ) U] {c : ℕ}
    (ε : (⨁ fun _ : Fin c => pl U 0) ⟶ pl V 0) [Epi ε] (u : U →ₗ[B γ] V) :
    ∃ lam : pl U 0 ⟶ (⨁ fun _ : Fin c => pl U 0), lam ≫ ε = placedMap u := by
  classical
  choose v hv using fun r : Fin c => exists_placedMap (biproduct.ι (fun _ : Fin c => pl U 0) r ≫ ε)
  have hS := sum_surjective ε v hv
  obtain ⟨l, hl⟩ := exists_lift_of_surjective (sumMap v) hS u
  refine ⟨biproduct.lift fun r => placedMap ((LinearMap.proj r : (Fin c → U) →ₗ[B γ] U).comp l), ?_⟩
  have hε : ε = biproduct.desc fun r => biproduct.ι (fun _ : Fin c => pl U 0) r ≫ ε := by
    apply biproduct.hom_ext'
    intro r
    simp
  have hu : ∑ r, (v r).comp ((LinearMap.proj r : (Fin c → U) →ₗ[B γ] U).comp l) = u := by
    rw [← hl]
    apply LinearMap.ext
    intro y
    rw [LinearMap.comp_apply, sumMap_apply]
    simp [LinearMap.sum_apply]
  calc _ = _ := by rw [hε, biproduct.lift_desc]
    _ = ∑ r : Fin c, placedMap ((v r).comp ((LinearMap.proj r : (Fin c → U) →ₗ[B γ] U).comp l)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [← hv r, placedMap_comp]
    _ = placedMap u := by rw [← hu, placedMap_sum]

/-- No self-extension of a simple module is a quotient of one copy of a simple module. -/
theorem not_epi_single [IsSimpleModule (B γ) U] {u : U →ₗ[B γ] V} {w : V →ₗ[B γ] U}
    (E : SelfExtension u w) (ε : (⨁ fun _ : Fin 1 => pl U 0) ⟶ pl V 0) [Epi ε] : False := by
  classical
  choose v hv using fun r : Fin 1 => exists_placedMap (biproduct.ι (fun _ : Fin 1 => pl U 0) r ≫ ε)
  have hS := sum_surjective ε v hv
  refine no_surjection_from_simple E (v 0) fun y => ?_
  obtain ⟨z, hz⟩ := hS y
  refine ⟨z 0, ?_⟩
  rw [sumMap_apply] at hz
  simpa using hz

end Lifting

/-! ## The categorical bridge and the proof of prop:splitting -/

section Final

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
local notation "pl" => restrictPow RD (wt κ) 0

/-- Isomorphic placed simples have the same `ε` and `φ`. -/
theorem eps_phi_of_placed_iso {γ γ' : Multiset (Fin (n + 3))}
    {U : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)} {U' : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ')}
    [IsSimpleModule (B γ) U] (e : pl U 0 ≅ pl U' 0) (i : I) :
    eps RD (wt κ) i U = eps RD (wt κ) i U' ∧ phi RD (wt κ) i U = phi RD (wt κ) i U' := by
  have h : γ = γ' := placed_block_eq e
  subst h
  let u : U ≅ U' := eqToIso (restrictPow_zero_self (blk γ) U).symm ≪≫
    Pi.isoApp (Pi.isoApp e _) (blk γ) ≪≫ eqToIso (restrictPow_zero_self (blk γ) U')
  exact ⟨eps_iso i u, phi_iso i u⟩

variable {hQ : KLRSymm Q}
    {hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c}
    {hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j)}
    {hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat}

/-- Paper, prop:splitting: the simple `U` in the divided restriction of `D` has `εᵢ U = 0` and
`φᵢ U = εᵢ D + φᵢ D` (H1). -/
theorem fiber_props {β : Multiset (Fin (n + 3))} {D : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
    [IsSimpleModule (B β) D] (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (i : I)
    {γ : Multiset (Fin (n + 3))} {U : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)}
    [IsSimpleModule (B γ) U]
    (d : (dividedE Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)).obj (pl D 0) ≅ pl U 0) :
    eps RD (wt κ) i U = 0 ∧ phi RD (wt κ) i U = eps RD (wt κ) i D + phi RD (wt κ) i D ∧ 0 ≤ phi RD (wt κ) i D := by
  obtain ⟨hp, ⟨γ1, U1, ⟨e1⟩, hU1, hε1, hφ1⟩, -⟩ := H.h1 i β D inferInstance
  have e : pl U 0 ≅ pl U1 0 := d.symm ≪≫ e1
  obtain ⟨h1, h2⟩ := eps_phi_of_placed_iso e i
  exact ⟨h1.trans hε1, h2.trans hφ1, hp⟩

/-- In step (1) of `prop:splitting`, every presentation of the divided restriction
`Eᵢ^{(εᵢ D)}` preserves the series at each colour `l ≠ i`. -/
def SeriesRestriction (hQ : KLRSymm Q)
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat) : Prop :=
  ∀ {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
    {f : D →ₗ[B β] X} {g : X →ₗ[B β] D} [IsSimpleModule (B β) D]
    (E : SelfExtension f g) (i : I) {γ : Multiset (Fin (n + 3))}
    {U V : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)} [IsSimpleModule (B γ) U]
    {u : U →ₗ[B γ] V} {w : V →ₗ[B γ] U} (E' : SelfExtension u w)
    (d : (dividedE Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)).obj (pl D 0) ≅ pl U 0)
    (x : (dividedE Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)).obj (pl X 0) ≅ pl V 0),
    (dividedE Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)).map (placedMap f) ≫ x.hom = d.hom ≫ placedMap u →
    (dividedE Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)).map (placedMap g) ≫ d.hom = x.hom ≫ placedMap w →
    ∀ l, l ≠ i → blockSeries hQ hQlin E' l = blockSeries hQ hQlin E l

variable (Q) in
/-- Preservation of epimorphisms by divided restriction in step (3) of `prop:splitting`. -/
def DividedEExact : Prop :=
  ∀ (i : I) (m : ℕ), (dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m).PreservesEpimorphisms

attribute [local instance] Abelian.hasFiniteBiproducts

variable {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
variable {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
variable [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]

/-- Paper, prop:splitting step (4): lifting `ν` along a surjection from a module with polynomial
endomorphisms forces `c_i(X) ≠ 0`. -/
theorem series_of_lift (E : SelfExtension f g) (i : I) {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (hP : polynomialAction i (M (blockWeight RD (wt κ) β) (blk β))) (θ : M ⟶ pl X 0)
    (hsurj : Function.Surjective (lin (blk β) θ)) (ψ : M ⟶ M)
    (hlift : ψ ≫ θ = θ ≫ placedMap g ≫ placedMap f) : blockSeries hQ hQlin E i ≠ 0 := by
  have e : placedMap g ≫ placedMap f = placedMap (f.comp g) := (placedMap_comp g f).symm
  have hψθ : lin (blk β) (ψ ≫ θ) = (f.comp g).comp (lin (blk β) θ) :=
    ((congrArg (fun φ => lin (blk β) φ) hlift).trans
      (congrArg (fun φ => lin (blk β) (θ ≫ φ)) e)).trans (lin_comp_placed (blk β) θ (f.comp g))
  have hψθ' := (lin_comp_left (blk β) ψ θ).symm.trans hψθ
  exact series_ne_zero E i hP (lin (blk β) θ) hsurj
    (ψ (blockWeight RD (wt κ) β) (blk β)).hom fun y => LinearMap.congr_fun hψθ' y

/-- Paper, prop:splitting steps (2)–(4): the categorical bridge.  Given a presentation of the
divided restriction of `E` with a section, the adjoint `θ : F U → X` of the section is onto, and
`ν` lifts along it to an endomorphism of `F U`, whence `c_i(X) ≠ 0`; if `E F U` were a single
copy of `U`, the epimorphism `E θ` would exhibit `V` as a quotient of the simple `U`. -/
theorem splitting_bridge (E : SelfExtension f g)
    (ns : ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id) (i : I) (m : ℕ)
    {γ : Multiset (Fin (n + 3))} {U V : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)}
    [IsSimpleModule (B γ) U] {u : U →ₗ[B γ] V} {w : V →ₗ[B γ] U} (E' : SelfExtension u w)
    (d : (dividedE Q (cyc k κ) RD (wt κ) i m).obj (pl D 0) ≅ pl U 0)
    (x : (dividedE Q (cyc k κ) RD (wt κ) i m).obj (pl X 0) ≅ pl V 0)
    (sq1 : (dividedE Q (cyc k κ) RD (wt κ) i m).map (placedMap f) ≫ x.hom = d.hom ≫ placedMap u)
    (sq2 : (dividedE Q (cyc k κ) RD (wt κ) i m).map (placedMap g) ≫ d.hom = x.hom ≫ placedMap w)
    (s : U →ₗ[B γ] V) (hs : w.comp s = LinearMap.id)
    (hex : (dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m).PreservesEpimorphisms)
    (hP : polynomialAction i
      (((dividedF Q (cyc k κ) RD (wt κ) i m).obj (pl U 0)) (blockWeight RD (wt κ) β) (blk β)))
    {c : ℕ} (j : (dividedE Q (cyc k κ) RD (wt κ) i m).obj ((dividedF Q (cyc k κ) RD (wt κ) i m).obj (pl U 0)) ≅
      ⨁ fun _ : Fin c => pl U 0) :
    c ≠ 1 ∧ blockSeries hQ hQlin E i ≠ 0 := by
  classical
  let adj := dividedAdjunction Q (cyc k κ) RD (wt κ) i m
  have hs' : placedMap s ≫ placedMap w = 𝟙 (pl U 0) := by
    rw [← placedMap_comp, hs, placedMap_id]
  let θ : (dividedF Q (cyc k κ) RD (wt κ) i m).obj (pl U 0) ⟶ pl X 0 :=
    (adj.homEquiv _ _).symm (placedMap s ≫ x.inv)
  have hdinv := adj_theta_comp adj (placedMap g) (placedMap w) (placedMap s) d x sq2 hs'
  have hθg : θ ≫ placedMap g ≠ 0 := by
    intro h0
    have : (dividedE Q (cyc k κ) RD (wt κ) i m).IsRightAdjoint := adj.isRightAdjoint
    have h1 : d.inv = 0 := by
      rw [← hdinv]
      change adj.homEquiv _ _ (θ ≫ placedMap g) = 0
      rw [h0, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
    apply placed_id_ne_zero (U := U)
    rw [← d.inv_hom_id, h1, Limits.zero_comp]
  have hsurj : Function.Surjective (lin (blk β) θ) := lin_surjective E ns θ hθg
  have hθe : Epi θ := epi_of_surjective_component (blk β) θ hsurj
  have hGe : Epi ((dividedE Q (cyc k κ) RD (wt κ) i m).map θ) := Functor.map_epi _ θ
  have hxe : Epi x.hom := inferInstance
  have hje : Epi j.inv := inferInstance
  let ε : (⨁ fun _ : Fin c => pl U 0) ⟶ pl V 0 :=
    j.inv ≫ (dividedE Q (cyc k κ) RD (wt κ) i m).map θ ≫ x.hom
  have hε : Epi ε := by
    change Epi (j.inv ≫ (dividedE Q (cyc k κ) RD (wt κ) i m).map θ ≫ x.hom)
    exact epi_comp' hje (epi_comp' hGe hxe)
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact not_epi_single E' ε
  · obtain ⟨lam, hlam⟩ := exists_lift_biproduct ε u
    obtain ⟨ψ, hlift⟩ := adj_lift_exists adj (placedMap f) (placedMap g) (placedMap u)
      (placedMap w) (placedMap s) d x sq1 sq2 hs' j lam hlam
    exact series_of_lift E i hP θ hsurj ψ hlift

variable (hQ hlead hdeg hQlin)

/-- Proof of `prop:splitting` from the EF multiplicity, invariance of the series away
from `i` and preservation of epimorphisms by divided restriction. The splitting index
supplies a block presentation with a section. -/
theorem splitting_of (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (ns : ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id)
    (i : I) (hi : splittingIndex f g i)
    (he : EFSemisimple (κ := κ) Q hQ hlead hdeg hQlin)
    (hsr : SeriesRestriction (κ := κ) hQ hQlin) (hex : DividedEExact (κ := κ) Q) :
    (∀ l, l ≠ i → blockSeries hQ hQlin E l = 0) ∧
    blockSeries hQ hQlin E i ≠ 0 ∧ 0 < phi RD (wt κ) i D := by
  classical
  obtain ⟨-, γ, U, V, hUs, u, w, E', d, x, sq1, sq2, s, hs⟩ := hi
  have := hUs
  have hseries : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0 := fun l hl =>
    (hsr E i E' d x sq1 sq2 l hl).symm.trans (series_eq_zero_of_section E' l ⟨s, hs⟩)
  obtain ⟨hε0, hφU, hphi⟩ := fiber_props (γ := γ) (U := U) H i d
  have hmle : ((eps RD (wt κ) i D : ℕ) : ℤ) ≤ phi RD (wt κ) i U := by omega
  obtain ⟨j⟩ := he i γ U hUs hε0 (eps RD (wt κ) i D) hmle
  have hP := (H.h2 i γ U hUs hε0 _ hmle).2 (blockWeight RD (wt κ) β) (blk β)
  obtain ⟨hc, hser⟩ := splitting_bridge E ns i (eps RD (wt κ) i D) E' d x sq1 sq2 s hs
    (hex i _) hP j
  refine ⟨hseries, hser, ?_⟩
  by_contra hneg
  have h0 : phi RD (wt κ) i D = 0 := by omega
  apply hc
  have : (phi RD (wt κ) i U).toNat = eps RD (wt κ) i D := by
    rw [hφU, h0]
    simp
  rw [this]
  exact Nat.choose_self _

end Final

end
end KleshchevMartin
