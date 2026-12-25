/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.Length
import KleshchevMartin.Crystal.WeakSl2
import KleshchevMartin.AffineA
import KleshchevMartin.Crystal.Basic
import KleshchevMartin.Crystal.DividedAdjunction

/-! # Multiplicities in the EF input to prop:splitting -/

open CategoryTheory Limits Categorification KLR Sl2
open KleshchevMartin.DividedPowers KleshchevMartin.Crystal

namespace KleshchevMartin
noncomputable section

open AffineA (RD wt cyc)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite multiplicity in the EF decomposition of prop:splitting. -/
abbrev EFCounting.copies {C : Type*} [Category* C] [Abelian C] (r : ℕ) (X : C) :=
  ⨁ fun _ : Fin r => X

open EFCounting

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable (Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k)
local notation "B" => CycKLR k Q (cyc k κ)

variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
/-- Divided EF multiplicity in prop:splitting. -/
def EFSemisimple
    (_hQ : KLRSymm Q)
    (_hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (_hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (_hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
    : Prop :=
  ∀ (i : I) (β : Multiset I) (U : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)), IsSimpleModule (CycKLR k Q (cyc k κ) β) U →
    eps RD (wt κ) i U = 0 → ∀ m : ℕ, (m : ℤ) ≤ phi RD (wt κ) i U →
    let M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ) := restrictPow RD (wt κ) i U 0
    let P := (dividedF Q (cyc k κ) RD (wt κ) i m).obj M
    Nonempty ((dividedE Q (cyc k κ) RD (wt κ) i m).obj P ≅
      copies (Nat.choose (phi RD (wt κ) i U).toNat m) M)

/-- Multiplicity step for ordinary powers in prop:splitting. -/
theorem efMultiplicity_succ (p r : ℕ) :
    (r+1).factorial ^ 2 * p.choose (r+1) =
      (r+1) * (p-r) * (r.factorial ^ 2 * p.choose r) := by
  rw [Nat.factorial_succ, show ((r+1)*r.factorial)^2 * p.choose (r+1) =
    (r+1)*r.factorial^2 * (p.choose (r+1)*(r+1)) by ring, Nat.choose_succ_right_eq]
  ring

/-- Highest weight condition in prop:splitting. -/
theorem ef_isZero (i : I) {β : Multiset I} (U : ModuleCat.{v} (CycKLR k Q (cyc k κ) β))
    (he : eps RD (wt κ) i U = 0) :
    IsZero (restrictPow RD (wt κ) i U 1) := by
  by_contra h
  have := le_eps RD (wt κ) i U h
  omega

open scoped ZeroObject

/-- In prop:splitting the paper weight after r inductions is φ − 2r. -/
theorem efWeight (i : I) {β : Multiset I} (U : ModuleCat.{v} (B β))
    (he : eps RD (wt κ) i U = 0) (r : ℕ) :
    HasWeight i ((Epow (induction Q (cyc k κ) RD (wt κ) i) r).obj (restrictPow RD (wt κ) i U 0))
      (phi RD (wt κ) i U - 2 * (r : ℤ)) := by
  induction r with
  | zero =>
    intro x hx
    rw [IsZero.iff_id_eq_zero]
    funext b
    have h : β ≠ b.val := by
      intro e
      apply hx
      rw [phi, he, e, b.property, map_neg]
      simp
    change 𝟙 (if e : β = b.val then e ▸ U else (0 : ModuleCat (B b.val))) = 0
    rw [dite_eq_right h]
    exact (isZero_zero _).eq_of_src _ _
  | succ r ih =>
    rw [show phi RD (wt κ) i U - 2 * ((r+1 : ℕ) : ℤ) = phi RD (wt κ) i U - 2 * r - 2 by omega]
    exact HasWeight.induction i ih

open TwoRep KLR.CyclotomicAction

private noncomputable def sumIso {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    {f : X ⟶ Y} {g : ℕ → (X ⟶ Z)} {n : ℕ} (s : SumInvTo f g n) :
    X ≅ Y ⊞ (⨁ fun _ : Fin n => Z) where
  hom := biprod.lift f (biproduct.lift fun j => g j.val)
  inv := biprod.desc s.f' (biproduct.desc fun j => s.g' j.val)
  hom_inv_id := by
    rw [biprod.lift_desc, biproduct.lift_desc]
    simpa only [← Fin.sum_univ_eq_sum_range] using s.total
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [s.ff]
      · apply biproduct.hom_ext
        intro j
        simp [s.fg _ j.isLt]
    · apply biproduct.hom_ext'
      intro j
      apply biprod.hom_ext
      · simp [s.gf _ j.isLt]
      · apply biproduct.hom_ext
        intro l
        by_cases h : j = l
        · subst l
          simp [s.gg _ _ j.isLt j.isLt]
        · simp [s.gg _ _ j.isLt l.isLt, h, Fin.val_ne_of_ne h]

private noncomputable def sumFromIso {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    {f : Y ⟶ X} {g : ℕ → (Z ⟶ X)} {n : ℕ} (s : SumInvFrom f g n) :
    X ≅ Y ⊞ (⨁ fun _ : Fin n => Z) :=
  sumIso (f := s.f') (g := s.g') ⟨f, g, s.total, s.ff, s.fg, s.gf, s.gg⟩

include hQ hlead hdeg in
/-- The local decomposition for `prop:splitting` in both signs of the paper weight
(Kang–Kashiwara, arXiv:1102.4677v4, Thm 5.2). -/
theorem efLocal (i : I) (x : I → ℤ)
    (V : ∀ b : WeightBlocks RD (wt κ) x, ModuleCat.{v} (B b.val)) :
    let FE := (globalE.{0,v,0} Q (cyc k κ) RD (wt κ) i (sub_add_cancel x _)).obj.obj
      ((globalF.{0,v,0} Q (cyc k κ) RD (wt κ) i (sub_add_cancel x _)).obj.obj V)
    let EF := (globalF.{0,v,0} Q (cyc k κ) RD (wt κ) i (show x + RD.iX i = _ from rfl)).obj.obj
      ((globalE.{0,v,0} Q (cyc k κ) RD (wt κ) i (show x + RD.iX i = _ from rfl)).obj.obj V)
    let t := RD.pair (RD.iY i) x
    (0 ≤ t → Nonempty (FE ≅ EF ⊞ copies t.toNat V)) ∧
      (t ≤ 0 → Nonempty (EF ≅ FE ⊞ copies (-t).toNat V)) := by
  let L := globalLoc.{0,v,0} RD (wt κ) hQ hlead (AffineA.cyc_monic k κ) (AffineA.wt_cyc k κ) hdeg i
    (sub_add_cancel x _) rfl
  let W := weightSpace.{0,v,0} Q (cyc k κ) RD (wt κ) x
  let : (LinearCat.homForget W W).Additive := ⟨by intros; rfl⟩
  constructor
  · intro h
    exact ⟨sumIso (((L.invPos h).map (LinearCat.homForget _ _)).map
      ((evaluation _ _).obj V))⟩
  · intro h
    exact ⟨sumFromIso (((L.invNeg h).map (LinearCat.homForget _ _)).map
      ((evaluation _ _).obj V))⟩

private abbrev fibre (x : I → ℤ) :=
  ∀ b : WeightBlocks RD (wt κ) x, ModuleCat.{v} (B b.val)

private theorem shiftF (i : I) (x y z : I → ℤ) (h : z = x)
    (e : z + RD.iX i = y) (V : fibre Q y) :
    (Pi.eqToEquivalence (fibre Q) h).functor.obj
      ((globalF.{0,v,0} Q (cyc k κ) RD (wt κ) i e).obj.obj V) =
      (globalF.{0,v,0} Q (cyc k κ) RD (wt κ) i (h ▸ e : x + RD.iX i = y)).obj.obj V := by
  subst z
  rfl

private theorem inductionAt (i : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ))
    (x y : I → ℤ) (e : x + RD.iX i = y) :
    (induction Q (cyc k κ) RD (wt κ) i).obj M y =
      (globalE.{0,v,0} Q (cyc k κ) RD (wt κ) i e).obj.obj (M x) := by
  have h : y - RD.iX i = x := sub_eq_iff_eq_add.mpr e.symm
  subst x
  rfl

private theorem restrictionAt (i : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ))
    (x y : I → ℤ) (e : x + RD.iX i = y) :
    (restriction Q (cyc k κ) RD (wt κ) i).obj M x =
      (globalF.{0,v,0} Q (cyc k κ) RD (wt κ) i e).obj.obj (M y) := by
  subst y
  exact shiftF Q i x _ _ (add_sub_cancel_right x (RD.iX i))
    (sub_add_cancel (x + RD.iX i) _) (M _)

include hQ hlead hdeg in
/-- The decomposition for `prop:splitting` evaluated on families at `x`
(Kang–Kashiwara, arXiv:1102.4677v4, Thm 5.2). -/
theorem efLocalFamily (i : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (x : I → ℤ) :
    let FE := (induction Q (cyc k κ) RD (wt κ) i).obj ((restriction Q (cyc k κ) RD (wt κ) i).obj M) x
    let EF := (restriction Q (cyc k κ) RD (wt κ) i).obj ((induction Q (cyc k κ) RD (wt κ) i).obj M) x
    let t := RD.pair (RD.iY i) x
    (0 ≤ t → Nonempty (FE ≅ EF ⊞ copies t.toNat (M x))) ∧
      (t ≤ 0 → Nonempty (EF ≅ FE ⊞ copies (-t).toNat (M x))) := by
  dsimp only
  rw [inductionAt Q i _ _ x (sub_add_cancel x _),
    restrictionAt Q i M _ x (sub_add_cancel x _),
    restrictionAt Q i _ x _ rfl, inductionAt Q i M x _ rfl]
  exact efLocal Q hQ hlead hdeg i x (M x)

private def evalCopies {C : Type*} [Category* C] [Abelian C] (X : C)
    (F : C ⥤ C) (J : Type) [Fintype J] :
    (⨁ fun _ : J => F).obj X ≅ ⨁ fun _ : J => F.obj X :=
  ((evaluation C C).obj X).mapBiproduct (fun _ : J => F)

private theorem ordinaryCopies {C : Type*} [Category* C] [Abelian C]
    (X : C) (E F D G : C ⥤ C) (hE : E.Additive) (J K : Type) [Fintype J] [Fintype K]
    (e : (⨁ fun _ : J => D) ≅ E) (f : (⨁ fun _ : K => G) ≅ F) :
    Nonempty (E.obj (F.obj X) ≅ ⨁ fun _ : K => ⨁ fun _ : J => D.obj (G.obj X)) :=
  ⟨E.mapIso (f.symm.app X ≪≫ evalCopies X G K) ≪≫
    E.mapBiproduct (fun _ : K => G.obj X) ≪≫
    biproduct.mapIso (fun _ => e.symm.app _ ≪≫ evalCopies (G.obj X) D J)⟩

theorem EFCounting.powAdditive {C : Type*} [Category* C] [Abelian C]
    (F : C ⥤ C) [F.Additive] (m : ℕ) : (Epow F m).Additive := by
  induction m with
  | zero => exact inferInstanceAs (𝟭 C).Additive
  | succ r ih => exact inferInstanceAs (Epow F r ⋙ F).Additive

/-- Factorial squares in prop:splitting, by Chuang–Rouquier
(arXiv:math/0407205v2, Lemma 5.13) applied twice. -/
theorem efFactorial (i : I) (m : ℕ) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) :
    ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K),
      Fintype.card J = m.factorial ∧ Fintype.card K = m.factorial ∧
      Nonempty ((Epow (restriction Q (cyc k κ) RD (wt κ) i) m).obj
        ((Epow (induction Q (cyc k κ) RD (wt κ) i) m).obj M) ≅
        ⨁ fun _ : K => ⨁ fun _ : J =>
          (dividedE Q (cyc k κ) RD (wt κ) i m).obj ((dividedF Q (cyc k κ) RD (wt κ) i m).obj M)) := by
  obtain ⟨J, _, _, hj, ⟨e⟩⟩ :=
    exists_natIso_biproduct_dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m
  obtain ⟨K, _, _, hk, ⟨f⟩⟩ :=
    exists_natIso_biproduct_dividedF.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m
  exact ⟨J, K, _, _, hj, hk, ordinaryCopies M _ _ _ _ (powAdditive _ m) J K e f⟩

private def flattenCopies {C : Type*} [Category* C] [Abelian C]
    (X : C) (J K : Type) [Fintype J] [Fintype K] :
    (⨁ fun _ : K => ⨁ fun _ : J => X) ≅ ⨁ fun _ : K × J => X where
  hom := biproduct.desc fun k => biproduct.desc fun j =>
    biproduct.ι (fun _ : K × J => X) (k,j)
  inv := biproduct.desc fun p => biproduct.ι (fun _ : J => X) p.2 ≫
    biproduct.ι (fun _ : K => ⨁ fun _ : J => X) p.1
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun k => biproduct.hom_ext' _ _ fun j => ?_
    simp
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun p => ?_
    simp

private def countCopies {C : Type*} [Category* C] [Abelian C]
    (X : C) (J K : Type) [Fintype J] [Fintype K] {d : ℕ}
    (h : Fintype.card K * Fintype.card J = d) :
    (⨁ fun _ : K => ⨁ fun _ : J => X) ≅ copies d X :=
  flattenCopies X J K ≪≫ biproduct.whiskerEquiv
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, h])) (fun _ => Iso.refl X)

theorem EFCounting.powComm {C : Type*} [Category* C] (E : C ⥤ C) (X : C) (m : ℕ) :
    (Epow E (m+1)).obj X = (Epow E m).obj (E.obj X) := by
  induction m with
  | zero => rfl
  | succ r ih => exact congrArg E.obj ih

/-- The two decompositions in prop:splitting before cancelling the factorial square.
The divided-power decomposition uses Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13. -/
theorem efDividedCopies_of_ordinary (i : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (p m : ℕ)
    (ordinary : Nonempty ((Epow (restriction Q (cyc k κ) RD (wt κ) i) m).obj
      ((Epow (induction Q (cyc k κ) RD (wt κ) i) m).obj M) ≅
      copies (m.factorial ^ 2 * p.choose m) M)) :
    Nonempty (copies (m.factorial ^ 2)
      ((dividedE Q (cyc k κ) RD (wt κ) i m).obj ((dividedF Q (cyc k κ) RD (wt κ) i m).obj M)) ≅
      copies (m.factorial ^ 2) (copies (p.choose m) M)) := by
  obtain ⟨J, K, _, _, hj, hk, ⟨e⟩⟩ := efFactorial Q i m M
  obtain ⟨f⟩ := ordinary
  let N := (dividedE Q (cyc k κ) RD (wt κ) i m).obj ((dividedF Q (cyc k κ) RD (wt κ) i m).obj M)
  exact ⟨(countCopies N J K (d := m.factorial ^ 2) (by rw [hj, hk, pow_two])).symm ≪≫
    e.symm ≪≫ f ≪≫
    (countCopies M (Fin (p.choose m)) (Fin (m.factorial ^ 2))
      (d := m.factorial ^ 2 * p.choose m) (by simp)).symm⟩

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private def joinCopies (X : C) (a b : ℕ) :
    copies a X ⊞ copies b X ≅ copies (a+b) X := by
  let f := fun _ : Fin a ⊕ Fin b => X
  refine Iso.trans ?_ (biproduct.whiskerEquiv finSumFinEquiv (fun _ => Iso.refl X))
  refine ⟨biprod.desc (biproduct.desc fun i => biproduct.ι f (.inl i))
    (biproduct.desc fun i => biproduct.ι f (.inr i)),
    biproduct.desc (fun i => match i with
      | .inl j => biproduct.ι (fun _ : Fin a => X) j ≫ biprod.inl
      | .inr j => biproduct.ι (fun _ : Fin b => X) j ≫ biprod.inr), ?_, ?_⟩
  · apply biprod.hom_ext' <;> apply biproduct.hom_ext' <;> intro j <;> simp [f]
  · apply biproduct.hom_ext'
    rintro (j|j) <;> simp [f]

theorem EFCounting.emptyCopies (X : C) : IsZero (copies 0 X) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun j => Fin.elim0 j

/-- An additive functor carries a sum of `r` copies of `X` to a sum of `r` copies of its image. -/
def EFCounting.mapCopies (G : C ⥤ D) [G.Additive] (X : C) (r : ℕ) :
    G.obj (copies r X) ≅ copies r (G.obj X) :=
  G.mapBiproduct (fun _ : Fin r => X)

/-- The canonical isomorphism from a single copy of `X` to `X`. -/
def EFCounting.oneCopy (X : C) : copies 1 X ≅ X :=
  biproductUniqueIso (fun _ : Fin 1 => X)

/-- Regroup `a` sums of `b` copies of `X` as a single sum of `a * b` copies. -/
def EFCounting.multCopies (X : C) (a b : ℕ) :
    copies a (copies b X) ≅ copies (a*b) X :=
  countCopies X (Fin b) (Fin a) (by simp)

end

private theorem cancelLinear {R : Type*} [Ring R] (X U : Type*) [AddCommGroup X]
    [Module R X] [AddCommGroup U] [Module R U] {d a b : ℕ} (hd : 0 < d)
    (hu : IsSimpleModule R U ∨ Subsingleton U)
    (e : ((Fin d → X) × (Fin a → U)) ≃ₗ[R] (Fin (d*b+a) → U)) :
    Nonempty (X ≃ₗ[R] (Fin b → U)) := by
  let j : X →ₗ[R] (Fin (d*b+a) → U) :=
    e.toLinearMap.comp ((LinearMap.inl R _ _).comp (LinearMap.pi fun _ => LinearMap.id))
  let p : (Fin (d*b+a) → U) →ₗ[R] X :=
    (LinearMap.proj (⟨0, hd⟩ : Fin d)).comp ((LinearMap.fst R _ _).comp e.symm.toLinearMap)
  have h : Function.LeftInverse p j := fun x => by simp [p, j]
  rcases hu with hu | hu
  · have : IsSemisimpleModule R X := IsSemisimpleModule.of_injective j h.injective
    have : Module.Finite R X := Module.Finite.of_surjective p h.surjective
    have iso : IsIsotypicOfType R X U := by
      intro S hs
      let g := j.comp S.subtype
      have hg : Function.Injective g := h.injective.comp S.subtype_injective
      have hn : ∃ i, (LinearMap.proj i).comp g ≠ 0 := by
        by_contra! hz
        have := IsSimpleModule.nontrivial R S
        obtain ⟨x, hx⟩ := exists_ne (0 : S)
        apply hx
        apply hg
        rw [map_zero]
        exact funext fun i => DFunLike.congr_fun (hz i) x
      obtain ⟨i, hi⟩ := hn
      exact ⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hi)⟩
    obtain ⟨n, ⟨f⟩⟩ := iso.linearEquiv_fun
    have hl := e.length_eq
    rw [Module.length_prod, Module.length_pi, f.length_eq, Module.length_pi,
      Module.length_pi, Module.length_pi] at hl
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Module.length_eq_one,
      mul_one] at hl
    have he : d*n+a = d*b+a := by exact_mod_cast hl
    have := Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel he)
    subst n
    exact ⟨f⟩
  · have := h.injective.subsingleton
    exact ⟨LinearEquiv.ofBijective (0 : X →ₗ[R] Fin b → U)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

private theorem cancelBlock {R : Type*} [Ring R] (X U : ModuleCat.{v} R)
    {d a b : ℕ} (hd : 0 < d) (hu : IsSimpleModule R U ∨ Subsingleton U)
    (e : copies d X ⊞ copies a U ≅ copies (d*b+a) U) :
    Nonempty (X ≅ copies b U) := by
  let t (r : ℕ) (Y : ModuleCat.{v} R) := ModuleCat.biproductIsoPi (fun _ : Fin r => Y)
  let f := (ModuleCat.biprodIsoProd _ _).symm ≪≫
    (biprod.mapIso (t d X) (t a U)).symm ≪≫ e ≪≫ t _ U
  obtain ⟨g⟩ := cancelLinear X U hd (a := a) (b := b) hu f.toLinearEquiv
  exact ⟨g.toModuleIso ≪≫ (t b U).symm⟩

private abbrev EFModules := Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)
private abbrev atWeight (x : I → ℤ) :=
  ∀ δ : WeightBlocks RD (wt κ) x, ModuleCat.{v} (B δ.val)

private theorem cancelPlaced (i : I) {β : Multiset I} (U : ModuleCat.{v} (B β))
    (hu : IsSimpleModule (B β) U) (X : EFModules Q) {d s b : ℕ} (hd : 0 < d)
    (e : copies d X ⊞ copies s (restrictPow RD (wt κ) i U 0) ≅
      copies (d*b+s) (restrictPow RD (wt κ) i U 0)) :
    Nonempty (X ≅ copies b (restrictPow RD (wt κ) i U 0)) := by
  let M : EFModules Q := restrictPow RD (wt κ) i U 0
  refine ⟨Pi.isoMk fun x => Pi.isoMk fun δ => ?_⟩
  let G := Pi.eval (atWeight Q) x ⋙
    Pi.eval (fun c : WeightBlocks RD (wt κ) x => ModuleCat.{v} (B c.val)) δ
  have h : IsSimpleModule (B δ.val) (M x δ) ∨ Subsingleton (M x δ) := by
    have eval : M x δ = if e : β = δ.val then e ▸ U else 0 := rfl
    by_cases he : β = δ.val
    · subst β
      have eq : M x δ = U := eval.trans (dite_eq_left rfl)
      rw [eq]
      exact Or.inl hu
    · have eq : M x δ = 0 := eval.trans (dite_eq_right he)
      rw [eq]
      exact Or.inr (ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _))
  have f := cancelBlock (G.obj X) (G.obj M) (a := s) (b := b) hd h
    ((biprod.mapIso (mapCopies G X d) (mapCopies G M s)).symm ≪≫
      (mapBiprodIso G (copies d X) (copies s M)).symm ≪≫ G.mapIso e ≪≫ mapCopies G M _)
  exact f.some ≪≫ (mapCopies G M b).symm

section
variable {C : Type*} [Category* C] [Abelian C]

private theorem zeroCopies {X : C} (h : IsZero X) (n : ℕ) : IsZero (copies n X) := by
  rw [IsZero.iff_id_eq_zero]
  exact biproduct.hom_ext _ _ fun _ => h.eq_of_tgt _ _

private def extendCopies {Y X : C} {s t : ℕ} (e : Y ⊞ copies s X ≅ copies t X)
    (u : ℕ) : Y ⊞ copies (s+u) X ≅ copies (t+u) X :=
  biprod.mapIso (Iso.refl _) (joinCopies X s u).symm ≪≫
    (biprod.associator _ _ _).symm ≪≫ biprod.mapIso e (Iso.refl _) ≪≫ joinCopies X t u

private theorem advance {Y Z X : C} {s t b : ℕ} (e : Z ⊞ copies s X ≅ copies t X)
    (w : ℤ) (hw : (b : ℤ) = t - (s : ℤ) + w)
    (pos : 0 ≤ w → Nonempty (Y ≅ Z ⊞ copies w.toNat X))
    (neg : w ≤ 0 → Nonempty (Z ≅ Y ⊞ copies (-w).toNat X)) :
    ∃ u, Nonempty (Y ⊞ copies u X ≅ copies (b+u) X) := by
  rcases le_total 0 w with h|h
  · obtain ⟨f⟩ := pos h
    refine ⟨s, ⟨biprod.mapIso f (Iso.refl _) ≪≫ biprod.associator _ _ _ ≪≫
      biprod.mapIso (Iso.refl _) (joinCopies _ _ _) ≪≫ ?_⟩⟩
    rw [Nat.add_comm w.toNat, show b+s = t+w.toNat by omega]
    exact extendCopies e _
  · obtain ⟨f⟩ := neg h
    refine ⟨(-w).toNat+s, ⟨?_⟩⟩
    rw [show b+((-w).toNat+s) = t by omega]
    exact biprod.mapIso (Iso.refl _) (joinCopies _ _ _).symm ≪≫
      (biprod.associator _ _ _).symm ≪≫ biprod.mapIso f.symm (Iso.refl _) ≪≫ e

end

private theorem globalSum (X Y Z : EFModules (κ := κ) Q) (w : ℤ) (t : (I → ℤ) → ℤ)
    (hw : 0 ≤ w) (hz : ∀ x, t x ≠ w → IsZero (X x))
    (pos : ∀ x, 0 ≤ t x → Nonempty (Y x ≅ Z x ⊞ copies (t x).toNat (X x)))
    (neg : ∀ x, t x ≤ 0 → Nonempty (Z x ≅ Y x ⊞ copies (-(t x)).toNat (X x))) :
    Nonempty (Y ≅ Z ⊞ copies w.toNat X) := by
  refine ⟨Pi.isoMk fun x => ?_⟩
  let G := Pi.eval (atWeight (κ := κ) Q) x
  refine Iso.trans ?_ ((biprod.mapIso (Iso.refl (Z x)) (mapCopies G X w.toNat)).symm ≪≫
    (mapBiprodIso G Z (copies w.toNat X)).symm)
  by_cases h : t x = w
  · rw [← h]
    exact (pos x (by omega)).some
  have z := hz x h
  by_cases ht : 0 ≤ t x
  · exact (pos x ht).some ≪≫ biprod.mapIso (Iso.refl _)
      ((zeroCopies z _).iso (zeroCopies z _))
  · exact isoBiprodZero (zeroCopies z _) ≪≫ (neg x (by omega)).some.symm ≪≫
      isoBiprodZero (zeroCopies z _)

local notation "Res" => restriction Q (cyc k κ) RD (wt κ)
local notation "Ind" => induction Q (cyc k κ) RD (wt κ)

include hQ hlead hdeg in
private theorem stableStep (i : I) (X : EFModules Q) (w : ℤ) (hw : HasWeight i X w)
    {s t b : ℕ} (e : (Ind i).obj ((Res i).obj X) ⊞ copies s X ≅ copies t X)
    (hb : (b : ℤ) = t - (s : ℤ) + w) :
    ∃ u, Nonempty ((Res i).obj ((Ind i).obj X) ⊞ copies u X ≅ copies (b+u) X) := by
  have h := efLocalFamily Q hQ hlead hdeg i X
  apply advance e w hb
  · intro hp
    exact globalSum Q X _ _ w (fun x => -RD.pair (RD.iY i) x) hp hw
      (fun x hx => (h x).2 (by omega))
      (fun x hx => by
        rw [neg_neg]
        exact (h x).1 (by omega))
  · intro hn
    exact globalSum Q X _ _ (-w) (fun x => RD.pair (RD.iY i) x) (by omega)
      (fun x hx => hw x (by omega)) (fun x => (h x).1) (fun x => (h x).2)

include hQ hlead hdeg in
/-- Stable ordinary EF decomposition for thm:crystal(1) and prop:splitting, including
the vanishing coefficient at the endpoint (Kang–Kashiwara, arXiv:1102.4677v4, Thm 5.2). -/
theorem efStablePower (i : I) {β : Multiset I} (U : ModuleCat.{v} (B β))
    (he : eps RD (wt κ) i U = 0) (p : ℕ) (hp : (p : ℤ) = phi RD (wt κ) i U)
    (r : ℕ) (hr : r ≤ p) :
    let M : EFModules Q := restrictPow RD (wt κ) i U 0
    let X := (Epow (Ind i) r).obj M
    ∃ u, Nonempty ((Res i).obj ((Ind i).obj X) ⊞ copies u X ≅
      copies ((r+1)*(p-r)+u) X) := by
  let M : EFModules Q := restrictPow RD (wt κ) i U 0
  induction r with
  | zero =>
    have z : IsZero ((Ind i).obj ((Res i).obj M)) :=
      (Ind i).map_isZero (ef_isZero Q i U he)
    exact stableStep Q hQ hlead hdeg i M _ (efWeight Q i U he 0)
      (s := 0) (t := 0) (isoZeroBiprod z).symm (by simp [hp])
  | succ r ih =>
    obtain ⟨s, ⟨e⟩⟩ := ih (by omega)
    let X := (Epow (Ind i) r).obj M
    let F := Ind i
    let t := (r+1)*(p-r)+s
    have f : F.obj ((Res i).obj (F.obj X)) ⊞ copies s (F.obj X) ≅ copies t (F.obj X) :=
      biprod.mapIso (Iso.refl _) (mapCopies F X s).symm ≪≫
        (mapBiprodIso F ((Res i).obj (F.obj X)) (copies s X)).symm ≪≫ F.mapIso e ≪≫ mapCopies F X t
    refine stableStep Q hQ hlead hdeg i (F.obj X) _ (efWeight Q i U he (r+1)) f ?_
    dsimp only [t]
    rw [← hp]
    push_cast [Nat.cast_sub (show r ≤ p by omega), Nat.cast_sub (show r+1 ≤ p by omega)]
    ring

private theorem ordinaryStable {C : Type*} [Category* C] [Abelian C]
    (E F : C ⥤ C) [E.Additive] (M : C) (p m : ℕ) (hm : m ≤ p)
    (cancel : ∀ (X : C) (s b : ℕ), (X ⊞ copies s M ≅ copies (b+s) M) →
      Nonempty (X ≅ copies b M))
    (step : ∀ r < p, ∃ u, Nonempty (E.obj ((Epow F (r+1)).obj M) ⊞
      copies u ((Epow F r).obj M) ≅ copies ((r+1)*(p-r)+u) ((Epow F r).obj M))) :
    Nonempty ((Epow E m).obj ((Epow F m).obj M) ≅
      copies (m.factorial ^ 2 * p.choose m) M) := by
  induction m with
  | zero =>
    rw [Nat.factorial_zero, Nat.choose_zero_right, one_pow, one_mul]
    exact ⟨(oneCopy M).symm⟩
  | succ r ih =>
    obtain ⟨u, ⟨e⟩⟩ := step r hm
    obtain ⟨f⟩ := ih (by omega)
    let G := Epow E r
    have : G.Additive := powAdditive E r
    let X := (Epow F r).obj M
    let c := r.factorial ^ 2 * p.choose r
    let g (j : ℕ) : G.obj (copies j X) ≅ copies (j*c) M :=
      mapCopies G X j ≪≫ biproduct.mapIso (fun _ : Fin j => f) ≪≫ multCopies M j c
    rw [powComm, efMultiplicity_succ]
    apply cancel _ (u*c)
    exact biprod.mapIso (Iso.refl _) (g u).symm ≪≫ (mapBiprodIso G (E.obj (F.obj X)) (copies u X)).symm ≪≫
      G.mapIso e ≪≫ g _ ≪≫ eqToIso (congrArg (fun j => copies j M) (Nat.add_mul _ _ _))

/-- Divided EF multiplicity in prop:splitting, by Kang–Kashiwara, arXiv:1102.4677v4, Thm 5.2
and Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13. -/
theorem efSemisimple : EFSemisimple (κ := κ) Q hQ hlead hdeg hQlin := by
  intro i β U hu he m hm
  let M : EFModules Q := restrictPow RD (wt κ) i U 0
  let p := (phi RD (wt κ) i U).toNat
  have hp : (p : ℤ) = phi RD (wt κ) i U := Int.toNat_of_nonneg (by omega)
  have cancel (X : EFModules Q) (s b : ℕ) (e : X ⊞ copies s M ≅ copies (b+s) M) :
      Nonempty (X ≅ copies b M) := by
    apply cancelPlaced Q i U hu X (s := s) (d := 1) (by decide)
    rw [one_mul]
    exact biprod.mapIso (oneCopy X) (Iso.refl _) ≪≫ e
  have ordinary := ordinaryStable (Res i) (Ind i) M p m (by omega) cancel
    (fun r hr => efStablePower Q hQ hlead hdeg i U he p hp r hr.le)
  obtain ⟨e⟩ := efDividedCopies_of_ordinary Q i M p m ordinary
  apply cancelPlaced Q i U hu _ (s := 0) (d := m.factorial ^ 2)
    (pow_pos (Nat.factorial_pos _) _)
  exact (isoBiprodZero (emptyCopies M)).symm ≪≫ e ≪≫ multCopies M _ _

end
end KleshchevMartin
