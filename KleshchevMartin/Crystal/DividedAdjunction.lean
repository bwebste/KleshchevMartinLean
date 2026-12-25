/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Categorification.KLR.BarDivided
import KleshchevMartin.Crystal.DividedPowers

/-!
# Adjunction for cyclotomic divided powers

We prove the divided adjunction and factorial decompositions used in `prop:splitting`.
Taking mates reverses both the product and the strand numbering. For the longest
divided difference these reversals cancel by reduced-word independence.
The two staircase monomials can then be handled separately by the splitting
identity on each side. All products below use the multiplication in `End`.
-/

open CategoryTheory Limits Categorification Sl2 NilHecke TypeA

namespace KleshchevMartin.DividedPowers
noncomputable section

variable {C : Type*} [Category* C] {L R : C ⥤ C}

private def shiftIso (R : C ⥤ C) : (n : ℕ) → R ⋙ Epow R n ≅ Epow R (n+1)
  | 0 => Iso.refl R
  | n+1 => Functor.isoWhiskerRight (shiftIso R n) R

private def powers (a : L ⊣ R) : (n : ℕ) → Epow L n ⊣ Epow R n
  | 0 => Adjunction.id
  | n+1 => ((powers a n).comp a).ofNatIsoRight (shiftIso R n)

/-- Ordinary power adjunction in `thm:crystal` (1) and `prop:splitting`. -/
def powerAdjunction (a : L ⊣ R) (m : ℕ) : Epow L m ⊣ Epow R m := powers a m

private theorem step (a : L ⊣ R) (n : ℕ) {X Y : C} (f : L.obj ((Epow L n).obj X) ⟶ Y) :
    (powers a (n+1)).homEquiv X Y f =
      (powers a n).homEquiv X _ (a.homEquiv _ _ f) ≫ (shiftIso R n).hom.app Y := by
  erw [powers, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  rfl

private theorem transpose (a : L ⊣ R) (e : End L) {X Y : C} (f : L.obj X ⟶ Y) :
    a.homEquiv X Y (e.app X ≫ f) = a.homEquiv X Y f ≫ (mateEnd a e).app Y := by
  apply (a.homEquiv X Y).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc, mateEnd, conjugateEquiv_counit, ← Category.assoc, e.naturality,
    Category.assoc, ← Adjunction.homEquiv_counit, Equiv.symm_apply_apply]

section Crossings
variable [Preadditive C]

private theorem slide (D : NilHeckeData R) (Y : C) (n j : ℕ) (hj : j+1 < n) :
    (D.τE n j).app (R.obj Y) ≫ (shiftIso R n).hom.app Y =
      (shiftIso R n).hom.app Y ≫ (D.τE (n+1) (j+1)).app Y := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j+1 < n
    · rw [D.τE_succ_of_lt h, D.τE_succ_of_lt (show j+1+1 < n+1 by omega)]
      exact (R.map_comp _ _).symm.trans ((congrArg R.map (ih h)).trans (R.map_comp _ _))
    · obtain rfl : n = j+1 := by omega
      rw [D.τE_succ_succ_self, D.τE_succ_succ_self]
      exact (D.T.naturality ((shiftIso R j).hom.app Y)).symm

private theorem first (D : NilHeckeData R) (Y : C) (n : ℕ) :
    (Epow R n).map (D.T.app Y) ≫ (shiftIso R n).hom.app (R.obj Y) ≫
      (shiftIso R (n+1)).hom.app Y =
    (shiftIso R n).hom.app (R.obj Y) ≫ (shiftIso R (n+1)).hom.app Y ≫
      (D.τE (n+2) 0).app Y := by
  induction n with
  | zero =>
    rw [D.τE_succ_succ_self]
    change D.T.app Y ≫ 𝟙 _ ≫ R.map (𝟙 _) = 𝟙 _ ≫ R.map (𝟙 _) ≫ D.T.app Y
    simp
  | succ n ih =>
    rw [D.τE_succ_of_lt (show 0+1 < n+2 by omega)]
    have h := congrArg R.map ih
    simp only [Functor.map_comp] at h
    exact h

variable [L.Additive]

private theorem crossing (D : NilHeckeData L) (a : L ⊣ R) (n j : ℕ) (hj : j+1 < n)
    {X Y : C} (f : (Epow L n).obj X ⟶ Y) :
    (powers a n).homEquiv X Y ((D.τE n j).app X ≫ f) =
      (powers a n).homEquiv X Y f ≫ ((D.dual a).τE n (n-2-j)).app Y := by
  induction n generalizing Y with
  | zero => omega
  | succ n ih =>
    by_cases h : j+1 < n
    · erw [D.τE_succ_of_lt h, step, step]
      change (powers a n).homEquiv X _ (a.homEquiv _ _ (L.map _ ≫ f)) ≫ _ = _
      erw [Adjunction.homEquiv_naturality_left, ih h, Category.assoc,
        slide _ _ _ _ (by omega), Category.assoc, show n+1-2-j = n-2-j+1 by omega]
      simp only [Adjunction.homEquiv_unit, Category.assoc]
    · obtain rfl : n = j+1 := by omega
      erw [D.τE_succ_succ_self, step, step, step, step, show j+1+1-2-j = 0 by omega]
      have ht := transpose (a.comp a) D.T (X := (Epow L j).obj X) f
      rw [Adjunction.comp_homEquiv] at ht
      dsimp only [Equiv.trans_apply] at ht
      simp only [Category.assoc]
      change (powers a j).homEquiv X _ (a.homEquiv _ _ (a.homEquiv _ _
        (D.T.app _ ≫ f))) ≫ _ ≫ _ = _
      rw [ht, Adjunction.homEquiv_naturality_right, Category.assoc]
      exact congrArg (_ ≫ ·) (first (D.dual a) Y j)

private theorem reflectWord (m : ℕ) (w : List ℕ) (hw : ValidWord m w) (x : Fin m) :
    wordProd m (w.map (fun j => m-2-j)) x = (wordProd m w x.rev).rev := by
  induction w with
  | nil => simp [wordProd]
  | cons j w ih =>
    have h : j+1 < m := hw j (by simp)
    rw [List.map_cons, wordProd_cons, wordProd_cons, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ih (fun i hi => hw i (by simp [hi]))]
    generalize wordProd m w x.rev = y
    rw [sadj, sadj, dite_eq_left (by omega), dite_eq_left h, Equiv.swap_apply_def, Equiv.swap_apply_def]
    apply Fin.ext
    split_ifs <;> simp_all only [Fin.ext_iff, Fin.val_rev] <;> omega

private theorem reflectLongest (m : ℕ) :
    ddw (k := ℤ) (m := m) ((w0Word m).reverse.map (fun j => m-2-j)) = ddw (w0Word m) := by
  have hr := isReduced_w0Word_reverse m
  have hp : wordProd m ((w0Word m).reverse.map (fun j => m-2-j)) =
      wordProd m (w0Word m) := by
    have h : ∀ x, longest m x = x.rev :=
      eq_rev_of_strictAnti (fun _ _ => lt_of_invCount_eq_choose
        (by rw [← length_eq_invCount, length_longest]))
    ext x : 1
    rw [reflectWord _ _ hr.1, wordProd_reverse]
    change ((longest m)⁻¹ x.rev).rev = longest m x
    rw [longest_inv, h, h, Fin.rev_rev]
  refine ddw_eq_of_isReduced ⟨?_, ?_⟩ (isReduced_w0Word m) hp
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have := hr.1 j hj
    omega
  · rw [List.length_map, List.length_reverse, hp]
    exact (isReduced_w0Word m).2

private def opWord (D : NilHeckeData L) (m : ℕ) (w : List ℕ) :=
  D.γ (k := ℤ) m ⟨ddw w, ddw_mem w⟩

private theorem wordProdEnd (D : NilHeckeData L) (m : ℕ) (w : List ℕ) :
    opWord D m w = (w.map (D.τE m)).prod := by
  unfold opWord
  induction w with
  | nil =>
    have h : (⟨ddw [], ddw_mem []⟩ : nilHecke ℤ m) = 1 := rfl
    rw [h, map_one]
    rfl
  | cons j w ih =>
    have h : (⟨ddw (j :: w), ddw_mem _⟩ : nilHecke ℤ m) =
        ⟨dd ℤ m j, dd_mem j⟩ * ⟨ddw w, ddw_mem w⟩ := Subtype.ext (ddw_cons j w)
    rw [h, map_mul, ih, D.γ_dd, List.map_cons, List.prod_cons]

private theorem wordMate [R.Additive] (D : NilHeckeData L) (a : L ⊣ R) (m : ℕ)
    (w : List ℕ) (hw : ValidWord m w) {X Y : C} (f : (Epow L m).obj X ⟶ Y) :
    (powers a m).homEquiv X Y ((opWord D m w).app X ≫ f) =
      (powers a m).homEquiv X Y f ≫
        (opWord (D.dual a) m (w.reverse.map (fun j => m-2-j))).app Y := by
  rw [wordProdEnd, wordProdEnd]
  induction w generalizing f with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, End.mul_def, NatTrans.comp_app, Category.assoc,
      ih (fun i hi => hw i (by simp [hi])), crossing D a m j (hw j (by simp)),
      List.reverse_cons, List.map_append, List.map_append, List.prod_append,
      List.map_singleton, List.map_singleton, List.prod_singleton, End.mul_def,
      NatTrans.comp_app, Category.assoc]

private def delta (D : NilHeckeData L) (m : ℕ) :=
  D.γ (k := ℤ) m ⟨mulPoly ℤ m (xDelta m), mulPoly_mem _⟩

private theorem regular (D : NilHeckeData L) (m : ℕ) :
    opWord D m (w0Word m) * delta D m * opWord D m (w0Word m) = opWord D m (w0Word m) := by
  unfold opWord delta
  rw [← map_mul, ← map_mul]
  exact congrArg (D.γ (k := ℤ) m) (Subtype.ext ddw_w0Word_mul_xDelta_mul_ddw_w0Word)

end Crossings
section Images
variable [Abelian C]

private def inc (e : End L) : imageFunctor e ⟶ L where
  app X := image.ι (e.app X)
  naturality X Y f := image.map_ι (Arrow.homMk (L.map f) (L.map f)
    (e.naturality f) : Arrow.mk (e.app X) ⟶ Arrow.mk (e.app Y))

private def proj (e : End L) : L ⟶ imageFunctor e where
  app X := factorThruImage (e.app X)
  naturality X Y f := (image.factor_map (Arrow.homMk (L.map f) (L.map f)
    (e.naturality f) : Arrow.mk (e.app X) ⟶ Arrow.mk (e.app Y))).symm

private theorem fac (e : End L) (X : C) :
    (proj e).app X ≫ (inc e).app X = e.app X := image.fac _

private theorem splitId (d x : End L) (h : d*x*d=d) (X : C) :
    (inc (x*d)).app X ≫ (proj (x*d)).app X = 𝟙 _ := by
  have he : x*d*(x*d) = x*d := by rw [mul_assoc, ← mul_assoc d, h]
  change image.ι _ ≫ factorThruImage _ = 𝟙 _
  apply (cancel_epi (factorThruImage ((x*d).app X))).mp
  apply (cancel_mono (image.ι ((x*d).app X))).mp
  rw [← Category.assoc, image.fac, Category.assoc, image.fac, Category.comp_id, image.fac]
  exact congrArg (fun z : End L => z.app X) he

omit [Abelian C] in
private theorem absorb (d x : End L) (h : d*x*d=d) (X : C) :
    d.app X ≫ x.app X ≫ d.app X = d.app X := by
  exact congrArg (fun z : End L => z.app X) h

private theorem fixes (d x : End L) (h : d*x*d=d) (X : C) :
    d.app X ≫ x.app X ≫ (proj (x*d)).app X = (proj (x*d)).app X := by
  rw [← Category.assoc]
  change (x*d).app X ≫ _ = _
  rw [← fac, Category.assoc, splitId d x h, Category.comp_id]

private theorem fixedInc (d x : End L) (h : d*x*d=d) (X : C) :
    (inc (x*d)).app X ≫ d.app X ≫ x.app X = (inc (x*d)).app X := by
  change (inc (x*d)).app X ≫ (x*d).app X = _
  rw [← fac, ← Category.assoc, splitId d x h, Category.id_comp]

-- Write p, i and q, j for the projections and inclusions. Under transposition
-- the extension p ≫ f corresponds to g ≫ j ≫ b (see key). The extra b changes
-- from the chosen right projector y*b to the image of the longest operator.
private def summand (a : L ⊣ R) (d x : End L) (b y : End R)
    (h : d*x*d=d) (k : b*y*b=b)
    (mate : ∀ {X Y : C} (f : L.obj X ⟶ Y),
      a.homEquiv X Y (d.app X ≫ f) = a.homEquiv X Y f ≫ b.app Y) :
    imageFunctor (x*d) ⊣ imageFunctor (y*b) := by
  let p := proj (x*d)
  let i := inc (x*d)
  let q := proj (y*b)
  let j := inc (y*b)
  let toRight (X Y : C) (f : (imageFunctor (x*d)).obj X ⟶ Y) :=
    a.homEquiv X Y (x.app X ≫ p.app X ≫ f) ≫ q.app Y
  let toLeft (X Y : C) (g : X ⟶ (imageFunctor (y*b)).obj Y) :=
    i.app X ≫ (a.homEquiv X Y).symm (g ≫ j.app Y ≫ b.app Y)
  have key (X Y : C) (f : (imageFunctor (x*d)).obj X ⟶ Y) :
      toRight X Y f ≫ j.app Y ≫ b.app Y = a.homEquiv X Y (p.app X ≫ f) := by
    unfold toRight q j p
    rw [Category.assoc, ← Category.assoc (proj _ |>.app Y), fac]
    change _ ≫ (b.app Y ≫ y.app Y) ≫ b.app Y = _
    rw [Category.assoc (b.app Y), absorb b y k, ← mate,
      ← Category.assoc (x.app X), ← Category.assoc,
      fixes d x h]
  refine Adjunction.mkOfHomEquiv {
    homEquiv := fun X Y => {
      toFun := toRight X Y
      invFun := toLeft X Y
      left_inv := ?_
      right_inv := ?_ }
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }
  · intro f
    unfold toLeft
    rw [key, Equiv.symm_apply_apply, ← Category.assoc, splitId d x h, Category.id_comp]
  · intro g
    have inj : Function.Injective (fun z : X ⟶ (imageFunctor (y*b)).obj Y =>
        z ≫ j.app Y ≫ b.app Y) := by
      intro z w hw
      have hh := congrArg (· ≫ y.app Y) hw
      dsimp only [j] at hh
      simp only [Category.assoc, fixedInc b y k] at hh
      exact (cancel_mono (image.ι ((y*b).app Y))).mp hh
    apply inj
    dsimp only
    rw [key]
    unfold toLeft p i
    rw [← Category.assoc, fac]
    have ht := mate ((a.homEquiv X Y).symm (g ≫ j.app Y))
    rw [Equiv.apply_symm_apply, Category.assoc] at ht
    rw [← ht, Equiv.symm_apply_apply]
    change a.homEquiv X Y ((d.app X ≫ x.app X) ≫ _) = _
    rw [Category.assoc, ← Category.assoc (x.app X), ← Category.assoc,
      absorb d x h, ht]
  · intro X' X Y f g
    change toLeft X' Y (f ≫ g) = _ ≫ toLeft X Y g
    unfold toLeft
    rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
      ← i.naturality, Category.assoc]
  · intro X Y Y' f g
    change toRight X Y' (f ≫ g) = toRight X Y f ≫ _
    unfold toRight
    rw [← Category.assoc (p.app X), ← Category.assoc, Adjunction.homEquiv_naturality_right,
      Category.assoc, q.naturality, Category.assoc]
private def imageIso (e : End L) : imageFunctor e ≅ image e := by
  haveI : ∀ X, Mono ((inc e).app X) := fun X =>
    inferInstanceAs (Mono (image.ι (e.app X)))
  haveI : ∀ X, Epi ((proj e).app X) := fun X =>
    inferInstanceAs (Epi (factorThruImage (e.app X)))
  haveI := NatTrans.mono_of_mono_app (inc e)
  haveI := NatTrans.epi_of_epi_app (proj e)
  haveI := strongEpi_of_epi (proj e)
  exact image.isoStrongEpiMono (proj e) (inc e) (NatTrans.ext (funext (fac e)))
end Images

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem factorialIso [Abelian C] [L.Additive] (D : NilHeckeData L) (m : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = m.factorial ∧
      Nonempty ((⨁ fun _ : J =>
        imageFunctor (D.γ (k := ℤ) m ⟨idemNH ℤ m, idemNH_mem⟩)) ≅ Epow L m) := by
  obtain ⟨J, _, _, a, b, hc, hs⟩ := exists_isSplitting_one_idemNH ℤ m
  have h := hs.map (D.γ (k := ℤ) m)
  rw [map_one] at h
  exact ⟨J, inferInstance, inferInstance, hc,
    ⟨biproduct.mapIso (fun _ => imageIso _) ≪≫ K0Data.isoOfIsSplitting h⟩⟩

private def divided [Abelian C] [L.Additive] [R.Additive] (D : NilHeckeData L)
    (a : L ⊣ R) (m : ℕ) :
    imageFunctor (D.γ (k := ℤ) m ⟨idemNH ℤ m, idemNH_mem⟩) ⊣
    imageFunctor ((D.dual a).γ (k := ℤ) m ⟨idemNH ℤ m, idemNH_mem⟩) := by
  have e : (⟨idemNH ℤ m, idemNH_mem⟩ : nilHecke ℤ m) =
      ⟨mulPoly ℤ m (xDelta m), mulPoly_mem _⟩ * ⟨ddw (w0Word m), ddw_mem _⟩ := rfl
  rw [e, map_mul, map_mul]
  refine summand (powers a m) _ _ _ _ (regular D m) (regular (D.dual a) m) ?_
  intro X Y f
  have ht := wordMate D a m _ (isReduced_w0Word m).1 f
  have hh : opWord (D.dual a) m ((w0Word m).reverse.map (fun j => m-2-j)) =
      opWord (D.dual a) m (w0Word m) :=
    congrArg ((D.dual a).γ (k := ℤ) m) (Subtype.ext (reflectLongest m))
  rw [hh] at ht
  exact ht

universe u v w t
variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
  {A : QuantumGroup.CartanDatum I} {X Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  (RD : QuantumGroup.UDot.WeightDatum A X Y) (Λ : X) (i : I)

/-- Divided adjunction in `prop:splitting` on ungraded families, using the dual
nilHecke action of Chuang–Rouquier (arXiv:math/0407205v2, §5.2.1). -/
def dividedAdjunction (m : ℕ) :
    dividedF.{u,v,w,t} Q a RD Λ i m ⊣ dividedE.{u,v,w,t} Q a RD Λ i m :=
  divided (inductionData Q a RD Λ i) (indRes Q a RD Λ i) m

/-- Natural factorial decomposition of induction in `prop:splitting`
(Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13, nilHecke form). -/
theorem exists_natIso_biproduct_dividedF (m : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = m.factorial ∧
      Nonempty ((⨁ fun _ : J => dividedF.{u,v,w,t} Q a RD Λ i m) ≅
        Epow (induction Q a RD Λ i) m) :=
  factorialIso (inductionData Q a RD Λ i) m

/-- Natural factorial decomposition of restriction in `prop:splitting`
(Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13, nilHecke form). -/
theorem exists_natIso_biproduct_dividedE (m : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = m.factorial ∧
      Nonempty ((⨁ fun _ : J => dividedE.{u,v,w,t} Q a RD Λ i m) ≅
        Epow (restriction Q a RD Λ i) m) :=
  factorialIso (restrictionData Q a RD Λ i) m

end
end KleshchevMartin.DividedPowers
