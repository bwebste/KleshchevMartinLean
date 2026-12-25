/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.AffineA
import KleshchevMartin.Crystal.Basic
import KleshchevMartin.Bubbles.Central
import Categorification.KLR.Cor319
import Categorification.KLR.CyclotomicFinite

/-! # Self-extensions and splitting indices for `prop:splitting`

We show that the quotient followed by the inclusion squares to zero and use this
endomorphism to define the scalar series of a self-extension. A nonzero coefficient
rules out a section. -/

open Categorification.KLR Categorification.KLR.KLRAlgebra MvPolynomial

namespace KleshchevMartin

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k} {β : Multiset I}

/-- Paper `prop:splitting`. An ungraded short exact sequence with equal ends. -/
structure SelfExtension {A D X : Type*} [Ring A] [AddCommGroup D] [Module A D]
    [AddCommGroup X] [Module A X] (f : D →ₗ[A] X) (g : X →ₗ[A] D) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective g
  exact : LinearMap.range f = LinearMap.ker g

namespace SelfExtension

section
variable {A D X : Type*} [Ring A] [AddCommGroup D] [Module A D]
  [AddCommGroup X] [Module A X] {f : D →ₗ[A] X} {g : X →ₗ[A] D}
  (E : SelfExtension f g)

/-- Paper `prop:splitting`. The quotient followed by the inclusion. -/
def nu (f : D →ₗ[A] X) (g : X →ₗ[A] D) := f.comp g

include E in
/-- Paper `prop:splitting`. Exactness gives ν² = 0. -/
theorem nu_sq : nu f g ^ 2 = 0 := by
  rw [sq]
  ext x
  have h : f (g x) ∈ LinearMap.ker g := E.exact ▸
    (show f (g x) ∈ LinearMap.range f from ⟨_, rfl⟩)
  exact (congrArg f (LinearMap.mem_ker.mp h)).trans (map_zero f)

include E in
private theorem descend [Algebra k A] {b : A} (hb : b ∈ Subalgebra.center k A)
    (hd : ∀ d : D, b • d = 0) :
    ∃ t : D →ₗ[A] D, ∀ x, f (t (g x)) = b • x := by
  have aux (d : D) : ∃ y, ∀ x, g x = d → f y = b • x := by
    obtain ⟨x, rfl⟩ := E.surj d
    have hx : b • x ∈ LinearMap.range f := by
      rw [E.exact, LinearMap.mem_ker, map_smul, hd]
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, fun w hw => hy.trans ?_⟩
    have hw' : x - w ∈ LinearMap.range f := by
      rw [E.exact, LinearMap.mem_ker, map_sub, hw, sub_self]
    obtain ⟨v, hv⟩ := hw'
    rw [← sub_eq_zero, ← smul_sub, ← hv, ← map_smul, hd, map_zero]
  choose t ht using aux
  refine ⟨{ toFun := t, map_add' := ?_, map_smul' := ?_ }, fun x => ht _ x rfl⟩
  · intro u v
    obtain ⟨x, rfl⟩ := E.surj u
    obtain ⟨y, rfl⟩ := E.surj v
    apply E.inj
    rw [ht _ (x + y) (map_add g x y), map_add, ht _ x rfl, ht _ y rfl, smul_add]
  · intro c u
    obtain ⟨x, rfl⟩ := E.surj u
    change t (c • g x) = c • t (g x)
    apply E.inj
    rw [ht _ (c • x) (map_smul g c x), map_smul, ht _ x rfl, ← mul_smul,
      ← mul_smul, Subalgebra.mem_center_iff.mp hb c]

end

variable (n : I → ℕ) (hn : ∀ i, a i = Polynomial.X ^ n i)
  (hlin : ∀ i j, i ≠ j → ∃ (c : k) (d : ℕ), IsUnit c ∧
    Q i j = C c * (X 0 - X 1) ^ d) (hQ : KLRSymm Q)
  {D : Type*} [AddCommGroup D] [Module k D] [Module (CycKLR k Q a β) D] [IsScalarTower k (CycKLR k Q a β) D]
  [IsSimpleModule (CycKLR k Q a β) D]

omit [DecidableEq I] in
include hlin in
private theorem offDiag (i j : I) (h : i ≠ j) : Q i j ≠ 0 := by
  obtain ⟨c, d, hc, he⟩ := hlin i j h
  rw [he]
  exact mul_ne_zero (C_ne_zero.mpr hc.ne_zero)
    (pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne (by decide : (0 : Fin 2) ≠ 1))))

include hn hlin hQ in
private theorem scalar (t : D →ₗ[CycKLR k Q a β] D) : ∃ c : k, ∀ d, t d = c • d := by
  have := IsSimpleModule.nontrivial (CycKLR k Q a β) D
  have : Module.Finite k (CycKLR k Q a β) := CycKLR.module_finite (by
    intro i j hij
    obtain ⟨c, d, hc, he⟩ := hlin i j hij
    simp only [he, polyInY, map_mul, map_pow, map_sub, aeval_X, aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, ← neg_sub,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow,
      Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]
    exact (hc.map Polynomial.C).mul (isUnit_one.neg.pow d))
    (fun i => by rw [hn]; exact Polynomial.monic_X_pow _)
  obtain ⟨v, hv⟩ := exists_ne (0 : D)
  have : Module.Finite k D := Module.Finite.of_surjective
    ((LinearMap.toSpanSingleton (CycKLR k Q a β) D v).restrictScalars k)
    (IsSimpleModule.toSpanSingleton_surjective (CycKLR k Q a β) hv)
  let π := CycKLR.mk k Q a β
  let : Module (KLRAlgebra k Q β) D := Module.compHom D π.toRingHom
  have act (r : KLRAlgebra k Q β) (d : D) : r • d = π r • d := rfl
  have : IsScalarTower k (KLRAlgebra k Q β) D :=
    ⟨fun c r d => by rw [act, act, map_smul, smul_assoc]⟩
  have : IsSimpleModule (KLRAlgebra k Q β) D := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
    intro m hm y
    obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective (CycKLR k Q a β) hm y
    obtain ⟨r, rfl⟩ := CycKLR.mk_surjective b
    exact ⟨r, hb⟩
  obtain ⟨P, hp, hp'⟩ := exists_factor_of_klrSymm hQ (offDiag hlin)
  refine exists_eq_smul_of_isSimpleModule hp hp' (ν := β) ?_
    { toFun := t, map_add' := map_add t, map_smul' := fun r d => map_smul t (π r) d }
  have nil : ∃ N : ℕ, ∀ b, π (x b) ^ N = 0 := by
    unfold π
    rw [funext hn]
    apply CycKLR.exists_pow_x_eq_zero
    intro i j hij
    obtain ⟨c, d, hc, he⟩ := hlin i j hij
    refine ⟨c * (-1) ^ d, d, hc.mul (isUnit_one.neg.pow d), ?_⟩
    simp [he, mul_assoc, hc.ne_zero]
    rw [neg_pow]
  obtain ⟨N, hN⟩ := nil
  exact fun b => ⟨N, fun d => by rw [act, map_pow, hN, zero_smul]⟩

/-- Paper `prop:splitting`. The kernel of the central action on D. -/
def centralKernel (k A D : Type*) [Field k] [Ring A] [Algebra k A]
    [AddCommGroup D] [Module A D] : Submodule k A where
  carrier := {b | b ∈ Subalgebra.center k A ∧ ∀ d : D, b • d = 0}
  zero_mem' := ⟨zero_mem _, zero_smul _⟩
  add_mem' := fun ⟨hb, h⟩ ⟨hc, h'⟩ => ⟨add_mem hb hc, fun d => by rw [add_smul, h, h', add_zero]⟩
  smul_mem' := by
    rintro c b ⟨hb, h⟩
    refine ⟨Subalgebra.smul_mem _ hb c, fun d => ?_⟩
    rw [Algebra.smul_def, mul_smul, h, smul_zero]

variable {X : Type*} [AddCommGroup X] [Module k X] [Module (CycKLR k Q a β) X] [IsScalarTower k (CycKLR k Q a β) X]
  {f : D →ₗ[CycKLR k Q a β] X} {g : X →ₗ[(CycKLR k Q a β)] D} (E : SelfExtension f g)

omit [Module k D] [IsScalarTower k (CycKLR k Q a β) D] [IsScalarTower k (CycKLR k Q a β) X] in
include E in
private theorem unique {c d : k} (h : ∀ x, c • nu f g x = d • nu f g x) : c = d := by
  have := IsSimpleModule.nontrivial (CycKLR k Q a β) D
  obtain ⟨v, hv⟩ := exists_ne (0 : D)
  obtain ⟨x, hx⟩ := E.surj v
  apply smul_left_injective k (m := nu f g x) _ (h x)
  simpa [nu, hx, map_eq_zero_iff f E.inj] using hv

include E hn hlin hQ in
private theorem existsScalar (b : centralKernel k (CycKLR k Q a β) D) :
    ∃ c : k, ∀ x, b.val • x = c • nu f g x := by
  obtain ⟨t, ht⟩ := E.descend b.property.1 b.property.2
  obtain ⟨c, hc⟩ := scalar n hn hlin hQ t
  exact ⟨c, fun x => by rw [← ht, hc, f.map_smul_of_tower]; rfl⟩

/-- Paper `prop:splitting`. The central action to first order, using
Khovanov–Lauda I, arXiv:0803.4121v2, Corollary 3.19. -/
noncomputable def chi : centralKernel k (CycKLR k Q a β) D →ₗ[k] k where
  toFun b := (existsScalar n hn hlin hQ E b).choose
  map_add' b c := by
    apply E.unique
    intro x
    rw [← (existsScalar n hn hlin hQ E (b + c)).choose_spec, add_smul,
      ← (existsScalar n hn hlin hQ E b).choose_spec,
      ← (existsScalar n hn hlin hQ E c).choose_spec]
    exact add_smul b.val c.val x
  map_smul' c b := by
    apply E.unique
    intro x
    rw [← (existsScalar n hn hlin hQ E (c • b)).choose_spec]
    exact (smul_assoc c b.val x).trans
      ((congrArg (c • ·) ((existsScalar n hn hlin hQ E b).choose_spec x)).trans
        (mul_smul _ _ _).symm)

/-- Paper `prop:splitting`. Characterization and uniqueness of the scalar. -/
theorem chi_eq_iff (b : centralKernel k (CycKLR k Q a β) D) (c : k) :
    chi n hn hlin hQ E b = c ↔ ∀ x, b.val • x = c • nu f g x := by
  have h : ∀ x, b.val • x = chi n hn hlin hQ E b • nu f g x :=
    (existsScalar n hn hlin hQ E b).choose_spec
  exact ⟨fun e => e ▸ h, fun h' => E.unique fun x => (h x).symm.trans (h' x)⟩

private noncomputable def positive (l : I) (r : ℕ) : centralKernel k (CycKLR k Q a β) D :=
  ⟨z k Q a β l (r + 1), z_mem_center hQ (offDiag hlin) a β l _,
    z_smul_eq_zero n hn hlin hQ β l (Nat.succ_pos r)⟩

/-- Paper `prop:splitting`. Coefficients indexed by powers of u⁻¹. -/
noncomputable def series (l : I) : ℕ → k
  | 0 => 0
  | r + 1 => (-1 : k) ^ (r + 1) * chi n hn hlin hQ E (positive n hn hlin hQ l r)

private theorem z_zero (l : I) : z k Q a β l 0 = 1 := by
  unfold z
  rw [polNu_apply]
  have h (s : Seq β) :
      (∑ t ∈ (Finset.univ.filter fun b => s.1 b = l).powersetCard 0,
        ∏ b ∈ t, MvPolynomial.X b : MvPolynomial (Fin β.card) k) = 1 := by simp
  suffices (∑ s : Seq β, pol (∑ t ∈ (Finset.univ.filter fun b => s.1 b = l).powersetCard 0,
      ∏ b ∈ t, MvPolynomial.X b) * e s : KLRAlgebra k Q β) = 1 from
    (congrArg (CycKLR.mk k Q a β) this).trans (map_one _)
  simp only [h, map_one, one_mul, sum_e]

/-- Paper `prop:splitting`. Coefficient of u^(b_l - r) in the action of
p_l(u) = u^b_l (1 + c_l(X)(u) ν), including the leading term. -/
theorem p_coeff (l : I) (r : ℕ) (x : X) :
    (-1 : k) ^ r • (z k Q a β l r • x) =
      (if r = 0 then x else 0) + series n hn hlin hQ E l r • nu f g x := by
  cases r with
  | zero => simp [z_zero, series]
  | succ r =>
    have h := (chi_eq_iff n hn hlin hQ E (positive n hn hlin hQ l r) _).mp rfl x
    simp only [positive] at h
    simp [series, h, mul_smul, positive]

/-- Paper `prop:splitting`. A nonzero coefficient rules out a section. -/
theorem nonsplit (l : I) (r : ℕ) (hr : series n hn hlin hQ E l r ≠ 0) :
    ¬ ∃ s : D →ₗ[CycKLR k Q a β] X, g.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  cases r with
  | zero => exact hr rfl
  | succ r =>
    apply hr
    have := IsSimpleModule.nontrivial (CycKLR k Q a β) D
    obtain ⟨d, hd⟩ := exists_ne (0 : D)
    have h := p_coeff n hn hlin hQ E l (r + 1) (s d)
    have hg : g (s d) = d := LinearMap.congr_fun hs d
    rw [← map_smul, z_smul_eq_zero n hn hlin hQ β l (Nat.succ_pos r), map_zero,
      smul_zero, ite_eq_right (Nat.succ_ne_zero r), zero_add, nu, LinearMap.comp_apply, hg] at h
    exact (smul_eq_zero.mp h.symm).resolve_right (fun e => hd (E.inj (e.trans (map_zero f).symm)))

end SelfExtension
end KleshchevMartin

/-! ## Ungraded self-extensions at arbitrary dominant weight -/

namespace KleshchevMartin
noncomputable section

open Categorification
open CategoryTheory Crystal KleshchevMartin.DividedPowers
open AffineA (RD wt cyc cyc_eq)
open CategoryTheory.Limits
open scoped ZeroObject

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}

/-- Extend a block map by zero, using the same placement as power zero in Crystal. -/
def placedMap (u : D →ₗ[B β] X) :
    restrictPow RD (wt κ) 0 D 0 ⟶ restrictPow RD (wt κ) 0 X 0 := by
  intro x b
  by_cases h : β = b.val
  · subst β
    change (if e : b.val = b.val then e ▸ D else (0 : ModuleCat (B b.val))) ⟶
      (if e : b.val = b.val then e ▸ X else (0 : ModuleCat (B b.val)))
    rw [dite_eq_left (Eq.refl b.val), dite_eq_left (Eq.refl b.val)]
    exact ModuleCat.ofHom u
  · exact 0

/-- A common block presentation of the image sequence. Both squares use the same
identification of the end terms, so the coefficient of ν is preserved. -/
def representedExtension (T : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ) ⥤ Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (f : D →ₗ[B β] X) (g : X →ₗ[B β] D)
    (P : ∀ (γ : Multiset I) (U V : ModuleCat.{v} (B γ)), IsSimpleModule (B γ) U →
      ∀ (u : U →ₗ[B γ] V) (w : V →ₗ[B γ] U), SelfExtension u w → Prop) : Prop :=
  ∃ (γ : Multiset I) (U V : ModuleCat.{v} (B γ)) (h : IsSimpleModule (B γ) U)
    (u : U →ₗ[B γ] V) (w : V →ₗ[B γ] U) (E : SelfExtension u w)
    (d : T.obj (restrictPow RD (wt κ) 0 D 0) ≅ restrictPow RD (wt κ) 0 U 0)
    (x : T.obj (restrictPow RD (wt κ) 0 X 0) ≅ restrictPow RD (wt κ) 0 V 0),
    T.map (placedMap f) ≫ x.hom = d.hom ≫ placedMap u ∧
    T.map (placedMap g) ≫ d.hom = x.hom ≫ placedMap w ∧ P γ U V h u w E

/-- In prop:splitting an active colour splits when the represented divided
restriction sequence has a section in its common block. -/
def splittingIndex (f : D →ₗ[B β] X) (g : X →ₗ[B β] D) (i : I) : Prop :=
  0 < eps RD (wt κ) i D ∧
  representedExtension (dividedE Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)) f g
    (fun γ U V _ _ w _ => ∃ s : U →ₗ[B γ] V, w.comp s = LinearMap.id)

variable  {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
variable (hQ : KLRSymm Q)
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
/-- The series defined via χ and ν in `prop:splitting`, with the canonical
scalar restriction from the cyclotomic algebra to the ground field. -/
def blockSeries [IsSimpleModule (B β) D] (E : SelfExtension f g) (i : I) : ℕ → k :=
  letI := Module.restrictScalars k (B β) D
  letI := Module.restrictScalars k (B β) X
  letI := IsScalarTower.restrictScalars k (B β) D
  letI := IsScalarTower.restrictScalars k (B β) X
  SelfExtension.series κ (cyc_eq k κ) (fun j l h => by
    obtain ⟨c, hc, eq⟩ := hQlin j l h
    exact ⟨c, _, hc, eq⟩) hQ E i

end
end KleshchevMartin
