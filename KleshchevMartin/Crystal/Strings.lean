/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.EFMultiplicity
import KleshchevMartin.Theorem.Splitting
import Categorification.TwoRep.KrullSchmidt
import Categorification.KLR.CyclotomicAction.Projective
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple

/-! # Strings starting at a highest weight simple (thm:crystal(1))

For unequal powers, the summands in the EF count need not be simple. We cancel
in each finite module category by Krull–Schmidt. At the endpoint we use both
ordinary adjunctions and the natural factorial decompositions to detect maps.
-/

open CategoryTheory Limits Categorification KLR Sl2
open KleshchevMartin.DividedPowers KleshchevMartin.Crystal

namespace KleshchevMartin
noncomputable section
open EFCounting TwoRep KrullSchmidtCat
attribute [local instance] Abelian.hasFiniteBiproducts
universe v

section Cancellation
variable (k : Type*) [Field k]

-- As in TwoRep.nonempty_iso_of_of_eq, split off matching indecomposables.
-- Here the classes agree only after multiplying by a positive integer.
include k in
private theorem cancelClass {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [HomFinite k C] {X Y : C} {d : ℕ} (hd : 0 < d)
    (h : d • SplitK0.of X = d • SplitK0.of Y) : Nonempty (X ≅ Y) := by
  induction hn : Module.finrank k (X ⟶ X) using Nat.strong_induction_on generalizing X Y with
  | _ n ih =>
    have eq {Z : C} (hz : IsIndec Z) :
        multK k hz (SplitK0.of X) = multK k hz (SplitK0.of Y) := by
      have e := congrArg (multK k hz) h
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at e
      exact mul_left_cancel₀ (by omega : (d : ℤ) ≠ 0) e
    by_cases hx : IsZero X
    · by_cases hy : IsZero Y
      · exact ⟨hx.iso hy⟩
      obtain ⟨Z, f, g, hz, fg⟩ := exists_indec_retract k hy
      obtain ⟨W, ⟨e⟩⟩ := exists_iso_biprod_of_retract f g fg
      have := multK_pos_of_iso_biprod k hz e
      rw [← eq hz, SplitK0.of_isZero hx, map_zero] at this
      exact (lt_irrefl _ this).elim
    obtain ⟨Z, f, g, hz, fg⟩ := exists_indec_retract k hx
    obtain ⟨A, ⟨e⟩⟩ := exists_iso_biprod_of_retract f g fg
    have hp := multK_pos_of_iso_biprod k hz e
    rw [eq hz, multK_of] at hp
    obtain ⟨u, w, uw⟩ := exists_retract_of_mult_pos k hz hp
    obtain ⟨D, ⟨l⟩⟩ := exists_iso_biprod_of_retract u w uw
    rw [SplitK0.of_eq_add_of_iso e, SplitK0.of_eq_add_of_iso l, smul_add, smul_add] at h
    have lt : Module.finrank k (A ⟶ A) < n := by
      rw [← hn]
      exact finrank_end_lt k (biprod.inr ≫ e.inv) (e.hom ≫ biprod.snd)
        (biprod.inl ≫ e.inv) (e.hom ≫ biprod.fst) (by simp) (by simp) (by simp) (by simp) hz.1
    obtain ⟨a⟩ := ih _ lt (add_left_cancel h) rfl
    exact ⟨e ≪≫ biprod.mapIso (Iso.refl Z) a ≪≫ l.symm⟩

open scoped ModuleCat.Algebra
variable {R : Type v} [Ring R]

private theorem fgHomFinite [Algebra k R] [Module.Finite k R] :
    HomFinite k (FGModuleCat.{v} R) where
  finiteDimensional X Y := by
    have : Module.Finite R X.obj := X.property
    have : Module.Finite R Y.obj := Y.property
    have : Module.Finite k X.obj := Module.Finite.trans R _
    have : Module.Finite k Y.obj := Module.Finite.trans R _
    let f : (X ⟶ Y) →ₗ[k] (X.obj →ₗ[k] Y.obj) :=
      { toFun := fun g => g.hom.hom.restrictScalars k
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact Module.Finite.of_injective f fun _ _ h =>
      (ModuleCat.isFG R).ι.map_injective (ModuleCat.hom_ext
        (LinearMap.restrictScalars_injective k h))

private theorem finiteCopies (Y : ModuleCat.{v} R) [Module.Finite R Y] (n : ℕ) :
    Module.Finite R ↑(copies n Y : ModuleCat.{v} R) :=
  Module.Finite.equiv (ModuleCat.biproductIsoPi (fun _ : Fin n => Y)).symm.toLinearEquiv

private theorem finiteSummand {X Y : ModuleCat.{v} R} [Module.Finite R Y]
    (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) : Module.Finite R X :=
  Module.Finite.of_surjective g.hom fun x => ⟨f x, congrArg (fun u : X ⟶ X => u x) h⟩

include k in
private theorem cancelModule [Algebra k R] [Module.Finite k R]
    (X Y : ModuleCat.{v} R) [Module.Finite R Y] {d s b : ℕ} (hd : 0 < d)
    (e : copies d X ⊞ copies s Y ≅ copies (d*b+s) Y) :
    Nonempty (X ≅ copies b Y) := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  have := fgHomFinite k (R := R)
  have := finiteCopies Y (d*b+s)
  let j : Fin d := ⟨0, hd⟩
  have hx := finiteSummand (biproduct.ι (fun _ : Fin d => X) j ≫ biprod.inl ≫ e.hom)
    (e.inv ≫ biprod.fst ≫ biproduct.π (fun _ : Fin d => X) j) (by simp)
  let A : FGModuleCat R := ⟨X, hx⟩
  let D : FGModuleCat R := ⟨Y, inferInstanceAs (Module.Finite R Y)⟩
  let G := (ModuleCat.isFG R).ι
  let l : copies d A ⊞ copies s D ≅ copies (d*b+s) D :=
    G.preimageIso (mapBiprodIso G _ _ ≪≫ biprod.mapIso (mapCopies G A d)
      (mapCopies G D s) ≪≫ e ≪≫ (mapCopies G D _).symm)
  have cl (Z : FGModuleCat R) (m : ℕ) : SplitK0.of (copies m Z) = m • SplitK0.of Z := by
    simp [copies, SplitK0.of_biproduct]
  have h := SplitK0.of_iso l
  rw [SplitK0.of_biprod, cl, cl, cl, add_smul, mul_smul, ← cl D b] at h
  obtain ⟨w⟩ := cancelClass k hd (add_right_cancel h)
  exact ⟨G.mapIso w ≪≫ mapCopies G D b⟩
end Cancellation

open AffineA (RD wt cyc)
open KLR.CyclotomicAction
open scoped ZeroObject

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable (Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k)
local notation "B" => CycKLR k Q (cyc k κ)
private abbrev StringModules := Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)
local notation "Fam" => StringModules (κ := κ) Q
local notation "Res" => restriction Q (cyc k κ) RD (wt κ)
local notation "Ind" => induction Q (cyc k κ) RD (wt κ)
local notation "DE" => dividedE Q (cyc k κ) RD (wt κ)
local notation "DF" => dividedF Q (cyc k κ) RD (wt κ)

variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

private abbrev fibre (x : I → ℤ) := ∀ b : WeightBlocks RD (wt κ) x, ModuleCat.{v} (B b.val)

private abbrev blockEval (x : I → ℤ) (b : WeightBlocks RD (wt κ) x) :
    Fam ⥤ ModuleCat.{v} (B b.val) :=
  Pi.eval (fibre Q) x ⋙ Pi.eval (fun c : WeightBlocks RD (wt κ) x => ModuleCat.{v} (B c.val)) b

private def FiniteBlocks (M : Fam) : Prop :=
  ∀ x (b : WeightBlocks RD (wt κ) x), Module.Finite (B b.val) (M x b)

include hlead in
private theorem cancelFamily (X Y : Fam) (hy : FiniteBlocks Q Y)
    {d s b : ℕ} (hd : 0 < d) (e : copies d X ⊞ copies s Y ≅ copies (d*b+s) Y) :
    Nonempty (X ≅ copies b Y) := by
  refine ⟨Pi.isoMk fun x => Pi.isoMk fun δ => ?_⟩
  let G := blockEval Q x δ
  have : Module.Finite k (B δ.val) := CycKLR.module_finite (by
    intro i j hij
    obtain ⟨c, hc, he⟩ := hlead i j hij
    rw [he]
    exact hc.map Polynomial.C) (AffineA.cyc_monic k κ)
  have : Module.Finite (B δ.val) (G.obj Y) := hy x δ
  have f := cancelModule k (G.obj X) (G.obj Y) (s := s) (b := b) hd
    ((biprod.mapIso (mapCopies G X d) (mapCopies G Y s)).symm ≪≫
      (mapBiprodIso G (copies d X) (copies s Y)).symm ≪≫ G.mapIso e ≪≫ mapCopies G Y _)
  exact f.some ≪≫ (mapCopies G Y b).symm

variable (i : Fin (n + 3)) {β : Multiset (Fin (n + 3))} (U : ModuleCat.{v} (CycKLR k Q (cyc k κ) β))
    (hu : IsSimpleModule (CycKLR k Q (cyc k κ) β) U) (he : eps RD (wt κ) i U = 0)

include hu in
private theorem finiteOrdinary (m : ℕ) :
    FiniteBlocks Q ((Epow (Ind i) m).obj (restrictPow RD (wt κ) i U 0)) := by
  induction m with
  | zero =>
    intro x b
    change Module.Finite (B b.val) (restrictPow RD (wt κ) i U 0 x b)
    by_cases h : b.val = β
    · subst β
      have eq : restrictPow RD (wt κ) i U 0 x b = U := dite_eq_left rfl
      erw [eq]
      have := IsSimpleModule.nontrivial (B b.val) U
      obtain ⟨u, h⟩ := exists_ne (0 : U)
      exact Module.Finite.of_surjective (LinearMap.toSpanSingleton (B b.val) U u)
        (IsSimpleModule.toSpanSingleton_surjective _ h)
    exact (finite_projective_of_isZero (placed_support i U x b h)).1
  | succ m ih =>
    intro x b
    let e := sub_add_cancel x (RD.iX i)
    let V := (Epow (Ind i) m).obj (restrictPow RD (wt κ) i U 0) (x - RD.iX i)
    let J := {c // blockSucc RD (wt κ) i e c = b}
    let W := fun p : J => (indBlock Q (cyc k κ) RD (wt κ) i e p.val b p.property).obj (V p.val)
    change Module.Finite (B b.val) ↑(⨁ W : ModuleCat.{v} (B b.val))
    cases isEmpty_or_nonempty J with
    | inl h => exact (finite_projective_of_isZero
        (isZero_biproduct_of_forall fun p : J => isEmptyElim p)).1
    | inr h =>
      let : Unique J := uniqueOfSubsingleton h.some
      have : Module.Finite (B (default : J).val.val) (V (default : J).val) := ih _ _
      have : Module.Finite (B b.val) (W default) := InductionAlong.Ind.finite _ _
      exact Module.Finite.equiv (biproductUniqueIso W).symm.toLinearEquiv

private def factorialIso {C : Type*} [Category* C] [Abelian C] {X Y : C} {m : ℕ}
    (h : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = m.factorial ∧
      Nonempty ((⨁ fun _ : J => Y) ≅ X)) : X ≅ copies m.factorial Y :=
  Classical.choice (by
    obtain ⟨J, _, _, hj, ⟨e⟩⟩ := h
    exact ⟨e.symm ≪≫ biproduct.whiskerEquiv (Fintype.equivFinOfCardEq hj) (fun _ => Iso.refl Y)⟩)

private def factorialF (m : ℕ) (M : Fam) :
    (Epow (Ind i) m).obj M ≅ copies m.factorial ((DF i m).obj M) :=
  factorialIso (exists_iso_biproduct_dividedF Q (cyc k κ) RD (wt κ) i m M)

private def factorialE (m : ℕ) (M : Fam) :
    (Epow (Res i) m).obj M ≅ copies m.factorial ((DE i m).obj M) :=
  factorialIso (exists_iso_biproduct_dividedE Q (cyc k κ) RD (wt κ) i m M)

include hu in
private theorem finiteDivided (m : ℕ) :
    FiniteBlocks Q ((DF i m).obj (restrictPow RD (wt κ) i U 0)) := by
  intro x b
  let G := blockEval Q x b
  let M : Fam := restrictPow RD (wt κ) i U 0
  let X := (DF i m).obj M
  let e := G.mapIso (factorialF Q i m M) ≪≫ mapCopies G X m.factorial
  let j : Fin m.factorial := ⟨0, Nat.factorial_pos _⟩
  exact @finiteSummand (B b.val) _ (G.obj X) (G.obj ((Epow (Ind i) m).obj M))
    (finiteOrdinary Q i U hu m x b)
    (biproduct.ι (fun _ : Fin m.factorial => G.obj X) j ≫ e.inv)
    (e.hom ≫ biproduct.π (fun _ : Fin m.factorial => G.obj X) j) (by
      erw [Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_self])

include hQ hlead hdeg hu he in
/-- One ordinary EF step in thm:crystal(1), including the endpoint, by
Kang–Kashiwara (arXiv:1102.4677v4, Thm 5.2) and finite module cancellation. -/
theorem efStringStep (p : ℕ) (hp : (p : ℤ) = phi RD (wt κ) i U) (r : ℕ) (hr : r ≤ p) :
    let M : Fam := restrictPow RD (wt κ) i U 0
    Nonempty ((Res i).obj ((Epow (Ind i) (r+1)).obj M) ≅
      copies ((r+1)*(p-r)) ((Epow (Ind i) r).obj M)) := by
  obtain ⟨s, ⟨e⟩⟩ := efStablePower Q hQ hlead hdeg i U he p hp r hr
  apply cancelFamily Q hlead _ _ (finiteOrdinary Q i U hu r) (s := s) (d := 1) (by decide)
  rw [one_mul]
  exact biprod.mapIso (oneCopy _) (Iso.refl _) ≪≫ e

private theorem coefficient (p t r : ℕ) :
    (t+(r+1)).factorial * (r+1).factorial * (p-t).choose (r+1) =
    (t+r+1)*(p-(t+r)) * ((t+r).factorial * r.factorial * (p-t).choose r) := by
  rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ, ← Nat.sub_sub]
  calc
    _ = (t+r+1) * (t+r).factorial * r.factorial *
          ((p-t).choose (r+1) * (r+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private theorem ordinaryCount {C : Type*} [Category* C] [Abelian C]
    (E F : C ⥤ C) [E.Additive] (M Y : C) (p t r : ℕ) (hr : t+r ≤ p)
    (base : (Epow F t).obj M ≅ copies t.factorial Y)
    (step : ∀ j ≤ p, Nonempty (E.obj ((Epow F (j+1)).obj M) ≅
      copies ((j+1)*(p-j)) ((Epow F j).obj M))) :
    Nonempty ((Epow E r).obj ((Epow F (t+r)).obj M) ≅
      copies ((t+r).factorial * r.factorial * (p-t).choose r) Y) := by
  induction r with
  | zero =>
    rw [Nat.choose_zero_right, Nat.factorial_zero, mul_one, mul_one]
    exact ⟨base⟩
  | succ r ih =>
    obtain ⟨e⟩ := step (t+r) (by omega)
    obtain ⟨f⟩ := ih (by omega)
    let G := Epow E r
    have : G.Additive := powAdditive E r
    rw [powComm, coefficient, ← Nat.add_assoc]
    exact ⟨G.mapIso e ≪≫ mapCopies G _ _ ≪≫
      biproduct.mapIso (fun _ => f) ≪≫ multCopies Y _ _⟩

include hQ hlead hdeg hu he in
/-- Unequal divided EF powers in thm:crystal(1), extending prop:splitting.
The two factorials come from Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13.
The ordinary count uses Kang–Kashiwara, arXiv:1102.4677v4, Thm 5.2. -/
theorem efString (r b : ℕ) (hr : r ≤ b) (hb : (b : ℤ) ≤ phi RD (wt κ) i U) :
    let M : Fam := restrictPow RD (wt κ) i U 0
    Nonempty ((DE i r).obj ((DF i b).obj M) ≅
      copies (((phi RD (wt κ) i U).toNat - b + r).choose r) ((DF i (b-r)).obj M)) := by
  let M : Fam := restrictPow RD (wt κ) i U 0
  let p := (phi RD (wt κ) i U).toNat
  let Y := (DF i (b-r)).obj M
  let G := Epow (Res i) r
  have : G.Additive := powAdditive _ _
  have hp : (p : ℤ) = phi RD (wt κ) i U := Int.toNat_of_nonneg (by omega)
  have h := ordinaryCount (Res i) (Ind i) M Y p (b-r) r (by omega)
    (factorialF Q i (b-r) M) (efStringStep Q hQ hlead hdeg i U hu he p hp)
  rw [Nat.sub_add_cancel hr, show p-(b-r) = p-b+r by omega] at h
  obtain ⟨e⟩ := h
  let X := (DF i b).obj M
  let f : G.obj ((Epow (Ind i) b).obj M) ≅
      copies (b.factorial * r.factorial) ((DE i r).obj X) :=
    G.mapIso (factorialF Q i b M) ≪≫ mapCopies G X _ ≪≫
      biproduct.mapIso (fun _ => factorialE Q i r X) ≪≫ multCopies _ _ _
  apply cancelFamily Q hlead _ _ (finiteDivided Q i U hu (b-r)) (s := 0)
    (d := b.factorial * r.factorial) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  exact (isoBiprodZero (emptyCopies Y)).symm ≪≫ f.symm ≪≫ e

section
variable {C : Type*} [Category* C] [Abelian C]

private theorem zeroOfCopies {X : C} {d : ℕ} (hd : 0 < d) (hz : IsZero (copies d X)) :
    IsZero X :=
  hz.of_mono (biproduct.ι (fun _ : Fin d => X) ⟨0, hd⟩)

private theorem zeroOfRight {F E : C ⥤ C} (adj : F ⊣ E) {X : C}
    (hz : IsZero (E.obj (F.obj X))) : IsZero (F.obj X) := by
  rw [IsZero.iff_id_eq_zero]
  exact (adj.homEquiv X _).injective (hz.eq_of_tgt _ _)

private theorem zeroHigher (F : C ⥤ C) [F.Additive] (X : C) {r m : ℕ}
    (h : r ≤ m) (hz : IsZero ((Epow F r).obj X)) : IsZero ((Epow F m).obj X) := by
  induction h with
  | refl => exact hz
  | step _ ih => exact F.map_isZero ih

end

include hQ hlead hdeg hu he in
/-- Nonnegativity in thm:crystal(1) for an E-annihilated simple, from
Kang–Kashiwara (arXiv:1102.4677v4, Thm 5.2) at its own weight. -/
theorem phi_nonneg_of_eps_zero : 0 ≤ phi RD (wt κ) i U := by
  by_contra! h
  let x := blockWeight RD (wt κ) β
  let b : WeightBlocks RD (wt κ) x := ⟨β, rfl⟩
  let M : Fam := restrictPow RD (wt κ) i U 0
  have ht : 0 < RD.pair (RD.iY i) x := by
    rw [phi, he, map_neg] at h
    dsimp [x]
    omega
  obtain ⟨e⟩ := (efLocalFamily Q hQ hlead hdeg i M x).1 ht.le
  have z := (Ind i).map_isZero (ef_isZero Q i U he)
  have z' := ((Pi.eval (fibre Q) x).map_isZero z).of_iso e.symm
  have zm : IsZero (M x) := zeroOfCopies (d := (RD.pair (RD.iY i) x).toNat) (by omega) (z'.of_mono biprod.inr)
  have zu : IsZero (M x b) := (IsZero.iff_id_eq_zero _).mpr
    (congrFun ((IsZero.iff_id_eq_zero _).mp zm) b)
  have eq : M x b = U := restrictPow_zero_self b U
  rw [eq] at zu
  have : Simple U := (simple_iff_isSimpleModule' U).mpr hu
  exact Simple.not_isZero U zu

include hQ hlead hdeg hu he in
/-- Vanishing past the end of the F-string in thm:crystal(1), for both
ordinary and divided powers. The ordinary EF coefficient vanishes at φ. -/
theorem induction_isZero_of_phi_lt (m : ℕ) (hm : phi RD (wt κ) i U < (m : ℤ)) :
    let M : Fam := restrictPow RD (wt κ) i U 0
    IsZero ((Epow (Ind i) m).obj M) ∧ IsZero ((DF i m).obj M) := by
  let M : Fam := restrictPow RD (wt κ) i U 0
  let p := (phi RD (wt κ) i U).toNat
  have hp : (p : ℤ) = phi RD (wt κ) i U := Int.toNat_of_nonneg
    (phi_nonneg_of_eps_zero Q hQ hlead hdeg i U hu he)
  obtain ⟨e⟩ := efStringStep Q hQ hlead hdeg i U hu he p hp p le_rfl
  rw [Nat.sub_self, mul_zero] at e
  have z : IsZero ((Epow (Ind i) (p+1)).obj M) :=
    zeroOfRight (indRes Q (cyc k κ) RD (wt κ) i) ((emptyCopies _).of_iso e)
  have w := zeroHigher (Ind i) M (m := m) (by omega) z
  exact ⟨w, zeroOfCopies (Nat.factorial_pos m) (w.of_iso (factorialF Q i m M).symm)⟩

section Simplicity
variable {C : Type*} [Category* C] [Abelian C]

private theorem simpleOfComp (X : C) (hx : ¬ IsZero X)
    (h : ∀ {A D : C} (f : A ⟶ X) (g : X ⟶ D), f ≠ 0 → f ≫ g = 0 → g = 0) :
    Simple X := by
  refine ⟨fun f _ => ⟨fun _ he => hx (IsZero.of_epi_eq_zero f he), fun hf => ?_⟩⟩
  have : Epi f := Preadditive.epi_of_cancel_zero f fun g => h f g hf
  exact isIso_of_mono_of_epi f

-- Naturality is essential here. An objectwise factorial decomposition alone
-- would give no information about the kernel of the functor on morphisms.
private theorem mapZeroOfSum {D G : C ⥤ C} {J : Type} [Fintype J]
    (e : (⨁ fun _ : J => D) ≅ G) {X Y : C} (f : X ⟶ Y) (hf : D.map f = 0) :
    G.map f = 0 := by
  let T := fun _ : J => D
  have h : (⨁ T).map f = 0 := by
    have total := NatTrans.congr_app (biproduct.total (f := T)) X
    rw [NatTrans.app_sum, NatTrans.id_app] at total
    rw [← Category.id_comp ((⨁ T).map f), ← total, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [NatTrans.comp_app, Category.assoc, ← (biproduct.ι T j).naturality]
    change _ ≫ D.map f ≫ _ = _
    rw [hf, zero_comp, comp_zero]
  apply (cancel_epi (e.hom.app X)).mp
  rw [← e.hom.naturality, h, zero_comp, comp_zero]

-- For maps into a summand of F^m, use the right adjunction on ordinary
-- powers. For maps out of the summand, use the divided left adjunction.
private theorem simpleSummand {D T E F : C ⥤ C} [D.PreservesZeroMorphisms]
    [E.PreservesZeroMorphisms] (l : T ⊣ D) (r : E ⊣ F) (M : C)
    (h : Simple (D.obj (T.obj M)))
    (u : T.obj M ⟶ F.obj M) (hu : Mono u)
    (detect : ∀ {A : C} (f : A ⟶ T.obj M), D.map f = 0 → E.map f = 0) :
    Simple (T.obj M) := by
  refine simpleOfComp _ (fun z => Simple.not_isZero _ (D.map_isZero z)) ?_
  intro A Z f g hf e
  have hn : D.map f ≠ 0 := by
    intro hz
    apply hf
    apply (cancel_mono u).mp
    apply (r.homEquiv A M).symm.injective
    rw [zero_comp, Adjunction.homEquiv_counit, Functor.map_comp, detect f hz, zero_comp,
      zero_comp, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  have := epi_of_nonzero_to_simple hn
  have hg : D.map g = 0 := by
    apply (cancel_epi (D.map f)).mp
    rw [← Functor.map_comp, e, Functor.map_zero, comp_zero]
  apply (l.homEquiv M Z).injective
  rw [Adjunction.homEquiv_unit, hg, comp_zero, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

end Simplicity

include hu in
private theorem simplePlaced : Simple (restrictPow RD (wt κ) i U 0) := by
  let M : Fam := restrictPow RD (wt κ) i U 0
  let x := blockWeight RD (wt κ) β
  let b := blk (κ := κ) β
  have hs : Simple (M x b) := by
    rw [show M x b = U from restrictPow_zero_self b U]
    exact (simple_iff_isSimpleModule' U).mpr hu
  refine simpleOfComp M (fun z => Simple.not_isZero (M x b) ((blockEval Q x b).map_isZero z)) ?_
  intro A Z f g hf e
  have hn : f x b ≠ 0 := by
    intro h
    apply hf
    funext y c
    by_cases hc : c.val = β
    · have hy : y = x := c.property.symm.trans (congrArg (blockWeight RD (wt κ)) hc)
      subst y
      have eq : c = b := Subtype.ext hc
      subst c
      exact h
    exact (placed_support i U y c hc).eq_of_tgt _ _
  have := epi_of_nonzero_to_simple hn
  funext y c
  by_cases hc : c.val = β
  · have hy : y = x := c.property.symm.trans (congrArg (blockWeight RD (wt κ)) hc)
    subst y
    have eq : c = b := Subtype.ext hc
    subst c
    change g x b = 0
    apply (cancel_epi (f x b)).mp
    rw [comp_zero]
    exact congrFun (congrFun e x) b
  exact (placed_support i U y c hc).eq_of_src _ _

private theorem simpleOfPlaced (h : Simple (restrictPow RD (wt κ) 0 U 0)) :
    IsSimpleModule (B β) U := by
  apply (simple_iff_isSimpleModule' U).mp
  apply simpleOfComp
  · intro z
    apply id_nonzero (restrictPow RD (wt κ) 0 U 0)
    have eq : (LinearMap.id : U →ₗ[B β] U) = 0 :=
      congrArg ModuleCat.Hom.hom ((IsZero.iff_id_eq_zero _).mp z)
    rw [← placedMap_id, eq, placedMap_zero]
  intro A Z f g hf e
  have hn : placedMap f.hom ≠ 0 := by
    intro hz
    exact hf (ModuleCat.hom_ext (placedMap_injective (hz.trans placedMap_zero.symm)))
  have := epi_of_nonzero_to_simple hn
  apply ModuleCat.hom_ext
  apply placedMap_injective
  rw [ModuleCat.hom_zero, placedMap_zero]
  apply (cancel_epi (placedMap f.hom)).mp
  rw [← placedMap_comp, ← ModuleCat.hom_comp, e, ModuleCat.hom_zero, placedMap_zero, comp_zero]

include hQ hlead hdeg hu he in
/-- The endpoint case of prop:splitting used in thm:crystal(1).
Restricting the top divided power recovers the original simple. -/
theorem efStringTop (p : ℕ) (hp : (p : ℤ) = phi RD (wt κ) i U) :
    let M : Fam := restrictPow RD (wt κ) i U 0
    Nonempty ((DE i p).obj ((DF i p).obj M) ≅ M) := by
  let M : Fam := restrictPow RD (wt κ) i U 0
  obtain ⟨e⟩ := efString Q hQ hlead hdeg i U hu he p p le_rfl hp.le
  rw [← hp, Int.toNat_natCast, Nat.sub_self, zero_add, Nat.choose_self] at e
  exact ⟨e ≪≫ (factorialF Q i 0 M).symm⟩

include hQ hlead hdeg hu he in
/-- Simplicity at the end of the string, thm:crystal(1)
(Brundan–Davidson, arXiv:1603.08938v2, Thm 4.31(3),(4), F-version).
The right adjunction is needed only for ordinary powers. -/
theorem simple_dividedF_top (p : ℕ) (hp : (p : ℤ) = phi RD (wt κ) i U) :
    Simple ((DF i p).obj (restrictPow RD (wt κ) i U 0)) := by
  let M : Fam := restrictPow RD (wt κ) i U 0
  let K := (DF i p).obj M
  have : Simple M := simplePlaced Q i U hu
  obtain ⟨e⟩ := efStringTop Q hQ hlead hdeg i U hu he p hp
  let l := dividedAdjunction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i p
  let r := powerAdjunction (resInd.{0,v,0,0} i hQ hlead (AffineA.cyc_monic k κ) (AffineA.wt_cyc k κ) hdeg) p
  have := l.isRightAdjoint
  have := powAdditive (Res i) p
  let j : Fin p.factorial := ⟨0, Nat.factorial_pos _⟩
  let u : K ⟶ (Epow (Ind i) p).obj M :=
    biproduct.ι (fun _ : Fin p.factorial => K) j ≫ (factorialF Q i p M).inv
  have hm : Mono u := by
    let v := (factorialF Q i p M).hom ≫ biproduct.π (fun _ : Fin p.factorial => K) j
    have uv : u ≫ v = 𝟙 K := by simp [u, v]
    exact mono_of_mono_fac uv
  refine simpleSummand l r M (Simple.of_iso e) u hm ?_
  intro A f hf
  obtain ⟨J, _, _, _, ⟨w⟩⟩ := exists_natIso_biproduct_dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i p
  exact mapZeroOfSum w f hf

private theorem restriction_eq (m : ℕ) :
    restrictPow RD (wt κ) i U m = (Epow (Res i) m).obj (restrictPow RD (wt κ) i U 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show restrictPow RD (wt κ) i U (m+1) = (Res i).obj (restrictPow RD (wt κ) i U m) from
      Function.iterate_succ_apply' _ _ _, ih]
    rfl

private theorem eps_of_last (p : ℕ) (hn : ¬ IsZero ((Epow (Res i) p).obj
    (restrictPow RD (wt κ) i U 0))) (hz : IsZero ((Epow (Res i) (p+1)).obj
    (restrictPow RD (wt κ) i U 0))) : eps RD (wt κ) i U = p := by
  apply le_antisymm
  · apply csSup_le'
    intro m hm
    by_contra! h
    apply hm
    rw [restriction_eq]
    exact zeroHigher (Res i) _ h hz
  · apply le_eps
    rw [restriction_eq]
    exact hn

include hu he in
private theorem epsTop {γ : Multiset I} (V : ModuleCat.{v} (B γ)) (p : ℕ)
    (e : (DE i p).obj (restrictPow RD (wt κ) i V 0) ≅ restrictPow RD (wt κ) i U 0) :
    eps RD (wt κ) i V = p := by
  let N : Fam := restrictPow RD (wt κ) i V 0
  let M : Fam := restrictPow RD (wt κ) i U 0
  let f : (Epow (Res i) p).obj N ≅ copies p.factorial M :=
    factorialE Q i p N ≪≫ biproduct.mapIso (fun _ => e)
  have : Simple M := simplePlaced Q i U hu
  apply eps_of_last Q i V p
  · exact fun z => Simple.not_isZero M (zeroOfCopies (Nat.factorial_pos p) (z.of_iso f.symm))
  · let g := (Res i).mapIso f ≪≫ mapCopies (Res i) M p.factorial
    have h : IsZero (copies p.factorial ((Res i).obj M)) := by
      rw [IsZero.iff_id_eq_zero]
      exact biproduct.hom_ext _ _ fun _ => (ef_isZero Q i U he).eq_of_tgt _ _
    exact h.of_iso g

include he in
private theorem topWeight (p : ℕ) (hp : (p : ℤ) = phi RD (wt κ) i U) :
    HasWeight i ((DF i p).obj (restrictPow RD (wt κ) i U 0)) (-(p : ℤ)) := by
  let M : Fam := restrictPow RD (wt κ) i U 0
  intro x hx
  let G := Pi.eval (fibre (κ := κ) Q) x
  let e := G.mapIso (factorialF Q i p M) ≪≫ mapCopies G ((DF i p).obj M) p.factorial
  have h := efWeight Q i U he p x (by omega)
  exact zeroOfCopies (Nat.factorial_pos p) (h.of_iso e.symm)

include hQ hlead hdeg hu he in
/-- The F-endpoint of thm:crystal(1) for ε = 0, in the blockwise form of H1
(Brundan–Davidson, arXiv:1603.08938v2, Thm 4.31(3),(4), F-version). -/
theorem represented_dividedF_top :
    represented ((DF i (phi RD (wt κ) i U).toNat).obj (restrictPow RD (wt κ) i U 0))
      (fun γ V => IsSimpleModule (B γ) V ∧ (eps RD (wt κ) i V : ℤ) = phi RD (wt κ) i U ∧
        phi RD (wt κ) i V = 0) := by
  let p := (phi RD (wt κ) i U).toNat
  have hp : (p : ℤ) = phi RD (wt κ) i U := Int.toNat_of_nonneg
    (phi_nonneg_of_eps_zero Q hQ hlead hdeg i U hu he)
  let M : Fam := restrictPow RD (wt κ) i U 0
  let K := (DF i p).obj M
  let γ := Multiset.replicate p i + β
  let x := blockWeight RD (wt κ) γ
  let b := blk (κ := κ) γ
  let V := K x b
  let e : K ≅ restrictPow RD (wt κ) 0 V 0 :=
    supportedIso b (dividedF_support i p (placed_support i U))
  have hk : Simple K := simple_dividedF_top Q hQ hlead hdeg i U hu he p hp
  have hv := simpleOfPlaced Q V (Simple.of_iso e.symm)
  obtain ⟨w⟩ := efStringTop Q hQ hlead hdeg i U hu he p hp
  have hev := epsTop Q i U hu he V p ((DE i p).mapIso e.symm ≪≫ w)
  refine ⟨γ, V, ⟨e⟩, hv, by rw [hev, hp], ?_⟩
  have hw : -RD.pair (RD.iY i) x = -(p : ℤ) := by
    by_contra h
    have z := topWeight Q i U he p hp x h
    have : Simple V := (simple_iff_isSimpleModule' V).mpr hv
    exact Simple.not_isZero V ((IsZero.iff_id_eq_zero _).mpr
      (congrFun ((IsZero.iff_id_eq_zero _).mp z) b))
  rw [phi, hev, map_neg]
  change (p : ℤ) + -RD.pair (RD.iY i) x = 0
  rw [hw, add_neg_cancel]

end
end KleshchevMartin
