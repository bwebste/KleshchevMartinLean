/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.Induction
import KleshchevMartin.Crystal.WeakSl2
import KleshchevMartin.Crystal.DividedAdjunction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Common block presentations for `thm:main` and `prop:neighbour`

We show that extremal divided restriction and induction carry a self-extension
of a simple module to a self-extension with simple ends in a single block. -/

open CategoryTheory Limits Categorification Sl2 KLR KLR.CyclotomicAction TwoRep
namespace KleshchevMartin
noncomputable section
open Crystal KleshchevMartin.DividedPowers
open AffineA (RD wt cyc)

section
variable {C : Type*} [Category C] [Abelian C]

omit [Abelian C] in
private lemma conjSquare {A B D E : C} (d : A ≅ B) (e : D ≅ E) (f : B ⟶ E) :
    d.hom ≫ f = (d.hom ≫ f ≫ e.inv) ≫ e.hom := by simp

private lemma piExact {J : Type*} {A : J → Type*} [∀ j, Category (A j)] [∀ j, Abelian (A j)]
    (S : ShortComplex (∀ j, A j))
    (h : ∀ j, (S.map (Pi.eval A j)).ShortExact) : S.ShortExact := by
  have hm : Mono S.f := by
    constructor
    intro Z u v e
    funext j
    have : Mono (S.f j) := (h j).mono_f
    exact (cancel_mono (S.f j)).mp (congrFun e j)
  have he : Epi S.g := by
    constructor
    intro Z u v e
    funext j
    have : Epi (S.g j) := (h j).epi_g
    exact (cancel_epi (S.g j)).mp (congrFun e j)
  refine ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel ?_) hm he
  haveI : ∀ j, Mono (S.map (Pi.eval A j)).f := fun j => (h j).mono_f
  refine KernelFork.IsLimit.ofι S.f S.zero
    (fun u e j => (h j).exact.lift (u j) (congrFun e j)) ?_ ?_
  · intro Z u e
    exact funext fun j => (h j).exact.lift_f (u j) (congrFun e j)
  · intro Z u e m em
    apply (cancel_mono S.f).mp
    rw [em]
    exact funext fun j => ((h j).exact.lift_f (u j) (congrFun e j)).symm

local instance powerZero (F : C ⥤ C) [F.Additive] :
    ∀ m, (Epow F m).PreservesZeroMorphisms
  | 0 => inferInstanceAs (𝟭 C).PreservesZeroMorphisms
  | m+1 => by
    have := powerZero F m
    exact inferInstanceAs (Epow F m ⋙ F).PreservesZeroMorphisms

private lemma powerExact (S : ShortComplex C) (h : S.ShortExact)
    (F G : C ⥤ C) [F.Additive] (l : F ⊣ G) (r : G ⊣ F) (m : ℕ) :
    (S.map (Epow F m)).ShortExact := by
  have := l.isLeftAdjoint
  have := r.isRightAdjoint
  induction m with
  | zero => exact h
  | succ m ih => exact ih.map_of_exact F

private lemma summandExact (S : ShortComplex C) (F G : C ⥤ C)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (h : (S.map G).ShortExact) (i : F ⟶ G) (p : G ⟶ F) (e : i ≫ p = 𝟙 F) :
    (S.map F).ShortExact := by
  have ep (X : C) : i.app X ≫ p.app X = 𝟙 _ := NatTrans.congr_app e X
  have : Mono (G.map S.f) := h.mono_f
  have : Epi (G.map S.g) := h.epi_g
  have hm : Mono (F.map S.f) := by
    constructor
    intro Z u v eq
    have a : u ≫ i.app S.X₁ = v ≫ i.app S.X₁ := by
      apply (cancel_mono (G.map S.f)).mp
      rw [Category.assoc, Category.assoc, ← i.naturality, ← Category.assoc, eq, Category.assoc]
    simpa only [Category.assoc, ep, Category.comp_id] using congrArg (· ≫ p.app S.X₁) a
  have he : Epi (F.map S.g) := by
    constructor
    intro Z u v eq
    have a : p.app S.X₃ ≫ u = p.app S.X₃ ≫ v := by
      apply (cancel_epi (G.map S.g)).mp
      rw [← Category.assoc, ← Category.assoc, p.naturality, Category.assoc, eq, Category.assoc]
    simpa only [← Category.assoc, ep, Category.id_comp] using congrArg (i.app S.X₃ ≫ ·) a
  refine ShortComplex.ShortExact.mk' ((S.map F).exact_iff_isZero_homology.mpr ?_) hm he
  have z : IsZero ((ShortComplex.homologyFunctor C).obj (S.map G)) :=
    (S.map G).exact_iff_isZero_homology.mp h.exact
  have t : S.mapNatTrans i ≫ S.mapNatTrans p = 𝟙 _ :=
    ShortComplex.Hom.ext (ep _) (ep _) (ep _)
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 ((ShortComplex.homologyFunctor C).obj (S.map F)) = _
  rw [← (ShortComplex.homologyFunctor C).map_id, ← t, CategoryTheory.Functor.map_comp,
    z.eq_of_tgt ((ShortComplex.homologyFunctor C).map (S.mapNatTrans i)) 0, zero_comp]
  rfl

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma factorialExact (S : ShortComplex C) (F G : C ⥤ C)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (h : (S.map G).ShortExact) (m : ℕ)
    (d : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J), Fintype.card J = m.factorial ∧
      Nonempty ((⨁ fun _ : J => F) ≅ G)) : (S.map F).ShortExact := by
  obtain ⟨J, _, _, hc, ⟨e⟩⟩ := d
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ Nat.factorial_pos m : 0 < Fintype.card J)
  exact summandExact S F G h (biproduct.ι (fun _ : J => F) j ≫ e.hom)
    (e.inv ≫ biproduct.π (fun _ : J => F) j) (by simp)
end

universe v
attribute [local instance] powerZero Abelian.hasFiniteBiproducts
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}

variable {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
variable {hQ : KLRSymm Q}
    {hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c}
    {hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j)}
    {hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat}

private lemma placedExact (E : SelfExtension f g) :
    ∃ z : placedMap f ≫ placedMap g = 0,
      (ShortComplex.mk (placedMap f) (placedMap g) z).ShortExact := by
  have fg : g.comp f = 0 := by
    ext u
    exact (show f u ∈ LinearMap.ker g by rw [← E.exact]; exact ⟨u, rfl⟩)
  have z : placedMap f ≫ placedMap g = 0 := by
    rw [← placedMap_comp, fg]
    funext x b
    by_cases h : β = b.val
    · subst β
      rw [placedMap_self]
      simp
    · exact placedMap_of_ne b _ h
  refine ⟨z, piExact _ fun x => piExact _ fun b => ?_⟩
  by_cases h : β = b.val
  · subst β
    let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      apply ModuleCat.hom_ext
      exact fg)
    have hs : S.ShortExact := ShortComplex.ShortExact.mk'
      (S.moduleCat_exact_iff_range_eq_ker.mpr E.exact)
      ((ModuleCat.mono_iff_injective _).mpr E.inj) ((ModuleCat.epi_iff_surjective _).mpr E.surj)
    refine (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
      (eqToIso (restrictPow_zero_self b D)) (eqToIso (restrictPow_zero_self b X))
      (eqToIso (restrictPow_zero_self b D)) ?_ ?_)).mpr hs
    · change _ ≫ ModuleCat.ofHom f = placedMap f x b ≫ _
      rw [placedMap_self]
      exact conjSquare (eqToIso (restrictPow_zero_self b D))
        (eqToIso (restrictPow_zero_self b X)) (ModuleCat.ofHom f)
    · change _ ≫ ModuleCat.ofHom g = placedMap g x b ≫ _
      rw [placedMap_self]
      exact conjSquare (eqToIso (restrictPow_zero_self b X))
        (eqToIso (restrictPow_zero_self b D)) (ModuleCat.ofHom g)
  · exact ShortComplex.Splitting.shortExact ⟨0, 0,
      (placed_support 0 D x b (Ne.symm h)).eq_of_src _ _,
      (placed_support 0 D x b (Ne.symm h)).eq_of_src _ _,
      (placed_support 0 X x b (Ne.symm h)).eq_of_src _ _⟩


local notation "P" => restrictPow RD (wt κ) 0

private lemma present (E : SelfExtension f g) (T : (Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) ⥤ (Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ))) [T.PreservesZeroMorphisms]
    (ht : ∀ S : ShortComplex (Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)), S.ShortExact → (S.map T).ShortExact)
    (R : Multiset I → Prop) (uniq : ∀ {c d}, R c → R d → c = d)
    (supp : ∀ (V : ModuleCat.{v} (B β)) y (c : WeightBlocks RD (wt κ) y),
      ¬ R c.val → IsZero (T.obj (P V 0) y c))
    {γ : Multiset I} (U : ModuleCat.{v} (B γ)) (hu : IsSimpleModule (B γ) U)
    (e : T.obj (P D 0) ≅ P U 0) :
    representedExtension T f g (fun _ _ _ _ _ _ _ => True) := by
  let x := blockWeight RD (wt κ) γ
  let b : WeightBlocks RD (wt κ) x := ⟨γ, rfl⟩
  let d : T.obj (P D 0) x b ≅ U :=
    Pi.isoApp (Pi.isoApp e x) b ≪≫ eqToIso (restrictPow_zero_self b U)
  have hr : R γ := by
    by_contra h
    have := IsSimpleModule.nontrivial (B γ) U
    exact not_subsingleton U (ModuleCat.isZero_iff_subsingleton.mp
      ((supp D x b h).of_iso d.symm))
  obtain ⟨z, hs⟩ := placedExact E
  have a₁ := Pi.shortExact_eval (Pi.shortExact_eval (ht _ hs) x) b
  have he : SelfExtension (T.map (placedMap f) x b).hom (T.map (placedMap g) x b).hom :=
    ⟨(ModuleCat.mono_iff_injective _).mp a₁.mono_f,
      (ModuleCat.epi_iff_surjective _).mp a₁.epi_g,
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp a₁.exact⟩
  obtain ⟨δ, V, W, hv, u, w, l, r, s, h, t, _⟩ :=
    representedExtension_of_support b T f g
      (fun y c ne => supp D y c fun hc => ne (uniq hc hr))
      (fun y c ne => supp X y c fun hc => ne (uniq hc hr))
      (IsSimpleModule.congr d.toLinearEquiv) he
  exact ⟨δ, V, W, hv, u, w, l, r, s, h, t, trivial⟩

/-- The common presentation of extremal restriction for `thm:main`,
using H1 (Brundan–Davidson, arXiv:1603.08938v2, Thm 4.31(3),(4)). -/
theorem restrictionPresentation_of (H : CrystalProperties κ Q hQ hlead hdeg hQlin) :
    RestrictionPresentation (κ := κ) Q := by
  intro γ U V hU u w E i _
  let m := eps RD (wt κ) i U
  obtain ⟨δ, W, ⟨e⟩, hw, _⟩ := (H.h1 i γ U hU).2.1
  have := (dividedAdjunction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m).isRightAdjoint
  refine present E (dividedE Q (cyc k κ) RD (wt κ) i m) ?_
    (fun c => Multiset.replicate m i + c = γ)
    (fun hc hd => add_left_cancel (hc.trans hd.symm))
    (fun Y => dividedE_support i m (placed_support 0 Y)) W hw e
  intro S hs
  exact factorialExact S _ _ (powerExact S hs _ _
    (resInd i hQ hlead (AffineA.cyc_monic k κ) (AffineA.wt_cyc k κ) hdeg)
    (indRes Q (cyc k κ) RD (wt κ) i) m) m (exists_natIso_biproduct_dividedE Q (cyc k κ) RD (wt κ) i m)

/-- The common presentation of extremal induction for prop:neighbour,
using H1 (Brundan–Davidson, arXiv:1603.08938v2, Thm 4.31(3),(4)). -/
theorem inductionPresentation_of (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    [IsSimpleModule (B β) D] (E : SelfExtension f g) (i : I) :
    representedExtension (dividedF Q (cyc k κ) RD (wt κ) i (phi RD (wt κ) i D).toNat) f g
      (fun _ _ _ _ _ _ _ => True) := by
  let m := (phi RD (wt κ) i D).toNat
  obtain ⟨δ, W, ⟨e⟩, hw, _⟩ := (H.h1 i β D inferInstance).2.2
  have := (dividedAdjunction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m).isLeftAdjoint
  refine present E (dividedF Q (cyc k κ) RD (wt κ) i m) ?_
    (fun c => c = Multiset.replicate m i + β)
    (fun hc hd => hc.trans hd.symm)
    (fun Y => dividedF_support i m (placed_support 0 Y)) W hw e
  intro S hs
  exact factorialExact S _ _ (powerExact S hs _ _
    (indRes Q (cyc k κ) RD (wt κ) i)
    (resInd i hQ hlead (AffineA.cyc_monic k κ) (AffineA.wt_cyc k κ) hdeg) m) m
    (exists_natIso_biproduct_dividedF Q (cyc k κ) RD (wt κ) i m)

end
end KleshchevMartin
