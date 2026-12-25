/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.Splitting
import KleshchevMartin.Crystal.DividedSeries
import KleshchevMartin.Theorem.Presentation

/-! # Divided restriction in `prop:splitting`

Divided restriction preserves epimorphisms and the coefficients of the
self-extension series at every other colour. -/

open CategoryTheory Limits Categorification Sl2 KLR KLR.CyclotomicAction TwoRep
namespace KleshchevMartin
noncomputable section
open Crystal KleshchevMartin.DividedPowers
open AffineA (RD wt cyc)

section Pi
variable {J : Type*} {A : J → Type*} [∀ j, Category (A j)]

/-- A morphism of a product of abelian categories is epi when each component is. -/
theorem epi_pi_of_components {M N : ∀ j, A j} (g : M ⟶ N) (h : ∀ j, Epi (g j)) : Epi g := by
  constructor
  intro Z u v e
  funext j
  exact (cancel_epi (g j)).mp (congrFun e j)

end Pi

theorem epi_comp_map {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) (hF : ∀ {X Y : C} (f : X ⟶ Y), Epi f → Epi (F.map f))
    (hG : ∀ {X Y : D} (f : X ⟶ Y), Epi f → Epi (G.map f)) {X Y : C} (f : X ⟶ Y) (hf : Epi f) :
    Epi ((F ⋙ G).map f) :=
  hG _ (hF f hf)

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}

/-- Blockwise cyclotomic restriction (truncation by `φ 1`) preserves epimorphisms. -/
theorem res_map_epi (i : I) {β δ : Multiset I} (h : {i} + β = δ)
    {M N : ModuleCat.{v} (CycKLR k Q (cyc k κ) δ)} (g : M ⟶ N) [Epi g] :
    Epi ((res.{0,v,0} Q (cyc k κ) i h).map g) := by
  rw [ModuleCat.epi_iff_surjective] at *
  intro y
  obtain ⟨x, hx⟩ := ‹Function.Surjective g.hom› y.val
  have hid : lastEmb Q (cyc k κ) i h 1 • lastEmb Q (cyc k κ) i h 1 • x =
      lastEmb Q (cyc k κ) i h 1 • x := by
    rw [smul_smul, ← map_mul, one_mul]
  refine ⟨InductionAlong.Res.mk (lastEmb Q (cyc k κ) i h 1 • x) hid, InductionAlong.Res.ext ?_⟩
  change g.hom (lastEmb Q (cyc k κ) i h 1 • x) = y.val
  rw [map_smul, hx]
  exact y.prop

/-- Restriction `E_i` preserves epimorphisms: it is blockwise the restriction of scalars along
the last-strand inclusion, which preserves finite colimits. -/
instance restriction_preservesEpimorphisms (i : I) :
    (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i).PreservesEpimorphisms := by
  refine ⟨fun {M N} g hg => ?_⟩
  unfold restriction
  refine epi_comp_map _ _ ?_ ?_ g hg
  · intro M N g hg
    refine epi_pi_of_components _ fun y => ?_
    refine epi_pi_of_components _ fun β => ?_
    have h : Epi (g y) := (Pi.eval _ y).map_epi g
    have h2 : Epi (g y (blockSucc RD (wt κ) i (sub_add_cancel y _) β)) :=
      (Pi.eval _ (blockSucc RD (wt κ) i (sub_add_cancel y _) β)).map_epi (g y)
    change Epi ((res Q (cyc k κ) i (blockSucc_eq RD (wt κ) i (h := sub_add_cancel y _) rfl)).map
      (g y (blockSucc RD (wt κ) i (sub_add_cancel y _) β)))
    exact res_map_epi i _ _
  · intro M N g hg
    refine @Functor.map_epi _ _ _ _ _ ?_ _ _ g hg
    exact Functor.preservesEpimorphisms_of_adjunction (Equivalence.toAdjunction _)

theorem epow_restriction_preservesEpimorphisms (i : I) :
    ∀ m : ℕ, (Epow (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i) m).PreservesEpimorphisms
  | 0 => inferInstanceAs (𝟭 _).PreservesEpimorphisms
  | m+1 => by
    have := epow_restriction_preservesEpimorphisms i m
    exact inferInstanceAs (Epow (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i) m ⋙
      restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i).PreservesEpimorphisms

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Paper, prop:splitting step (3): the divided restriction functors preserve
epimorphisms, being summands (Chuang–Rouquier, arXiv:math/0407205v2, Lemma 5.13) of the
ordinary powers of the exact functor restriction. -/
theorem dividedEExact : DividedEExact.{v} (κ := κ) Q := by
  intro i m
  obtain ⟨J, _, _, hc, ⟨e⟩⟩ := exists_natIso_biproduct_dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hc.symm ▸ Nat.factorial_pos m : 0 < Fintype.card J)
  let p := e.inv ≫ biproduct.π (fun _ : J => dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m) j
  have := epow_restriction_preservesEpimorphisms (κ := κ) (Q := Q) i m
  refine ⟨fun {X Y} g hg => ?_⟩
  have h1 : Epi ((Epow (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i) m).map g) := Functor.map_epi _ g
  have h2 : Epi (p.app X ≫ (dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i m).map g) := by
    rw [← p.naturality]
    exact epi_comp' h1 inferInstance
  exact epi_of_epi (p.app X) _

theorem eqToEquivalence_map_smul {S : Type*} [Semiring S] {J : Type*} {C : J → Type*} [∀ j, Category (C j)]
    [∀ j, Preadditive (C j)] [∀ j, Linear S (C j)] {i j : J} (h : i = j) {X Y : C i}
    (f : X ⟶ Y) (c : S) :
    (Pi.eqToEquivalence C h).functor.map (c • f) = c • (Pi.eqToEquivalence C h).functor.map f := by
  subst h
  rfl

theorem equivalenceOfEquiv_map_smul {S : Type*} [Semiring S] {J K : Type*} (C : K → Type*)
    [∀ j, Category (C j)] [∀ j, Preadditive (C j)] [∀ j, Linear S (C j)] (e : J ≃ K)
    {X Y : ∀ j, C (e j)} (f : X ⟶ Y) (c : S) :
    (Pi.equivalenceOfEquiv C e).functor.map (c • f) =
      c • (Pi.equivalenceOfEquiv C e).functor.map f := by
  funext y
  exact eqToEquivalence_map_smul (by simp) (f (e.symm y)) c

theorem comp_map_smul {S : Type*} [Semiring S] {C D E : Type*} [Category C] [Category D]
    [Category E] [Preadditive C] [Preadditive D] [Preadditive E] [Linear S C] [Linear S D]
    [Linear S E] (F : C ⥤ D) (G : D ⥤ E)
    (hF : ∀ {X Y : C} (u : X ⟶ Y) (c : S), F.map (c • u) = c • F.map u)
    (hG : ∀ {X Y : D} (u : X ⟶ Y) (c : S), G.map (c • u) = c • G.map u) {X Y : C}
    (u : X ⟶ Y) (c : S) : (F ⋙ G).map (c • u) = c • (F ⋙ G).map u :=
  (congrArg G.map (hF u c)).trans (hG _ c)

theorem restriction_map_smul (i : I) {M N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (u : M ⟶ N)
    (c : k) : (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i).map (c • u) =
      c • (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i).map u := by
  unfold restriction
  refine comp_map_smul _ _ ?_ ?_ u c
  · intro M N u c
    funext x
    exact (globalF.{0,v,0} Q (cyc k κ) RD (wt κ) i (sub_add_cancel x _)).obj.map_smul c (u x)
  · intro M N u c
    exact equivalenceOfEquiv_map_smul (S := k) _ _ _ _

theorem epow_restriction_map_smul (i : I) (q : ℕ) {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (u : End M) (c : k) :
    (Epow (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i) q).map (c • u) =
      c • (Epow (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i) q).map u := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i).map
      ((Epow (restriction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i) q).map (c • u)) = _
    rw [ih]
    exact restriction_map_smul i _ c

/-- The divided restriction functors are `k`-linear on morphisms. -/
theorem dividedE_map_smul (i : I) (q : ℕ) {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (u : End M) (c : k) :
    (dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i q).map (c • u) =
      c • (dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i q).map u := by
  let e := (restrictionData Q (cyc k κ) RD (wt κ) i).γ (k := ℤ) q
    ⟨NilHecke.idemNH ℤ q, NilHecke.idemNH_mem⟩
  apply (cancel_mono (image.ι (e.app M))).mp
  erw [Linear.smul_comp, ← newDots_image e u _ rfl, ← newDots_image e (c • u) _ rfl,
    epow_restriction_map_smul, Linear.comp_smul]
  rfl

section SeriesRestrictionProof

theorem transport_nu {C : Type*} [Category C] (T : C ⥤ C) {pX pD pU pV : C}
    {pf : pD ⟶ pX} {pg : pX ⟶ pD} {pu : pU ⟶ pV} {pw : pV ⟶ pU} (d : T.obj pD ≅ pU)
    (x : T.obj pX ≅ pV) (sq1 : T.map pf ≫ x.hom = d.hom ≫ pu)
    (sq2 : T.map pg ≫ d.hom = x.hom ≫ pw) :
    T.map (pg ≫ pf) ≫ x.hom = x.hom ≫ pw ≫ pu := by
  rw [T.map_comp, Category.assoc, sq1, ← Category.assoc, sq2, Category.assoc]

/-- Generic algebra: transporting `aX + s • νX` along `T` and an iso `x : T pX ≅ pV` to
`aV + s' • νV` forces `s' • νV = s • νV`. -/
theorem series_cancel {C : Type*} [Category C] [Preadditive C] [Linear k C] (T : C ⥤ C)
    [T.Additive] {pX pV : C} (hl : ∀ (u : pX ⟶ pX) (c : k), T.map (c • u) = c • T.map u)
    (x : T.obj pX ≅ pV) {aX νX : pX ⟶ pX} {aV νV : pV ⟶ pV} {s s' : k}
    (key : x.hom ≫ (aV + s' • νV) = T.map (aX + s • νX) ≫ x.hom)
    (ha : x.hom ≫ aV = T.map aX ≫ x.hom) (hν : T.map νX ≫ x.hom = x.hom ≫ νV) :
    s' • νV = s • νV := by
  rw [T.map_add, hl, Preadditive.comp_add, Preadditive.add_comp, ha, Linear.comp_smul,
    Linear.smul_comp, hν, add_right_inj] at key
  rw [← Linear.comp_smul, ← Linear.comp_smul] at key
  exact (cancel_epi x.hom).mp key

variable (hQ : KLRSymm Q)
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

/-- Paper, prop:splitting step (1): the series away from `i` is unchanged by the divided
restriction `E_i^{(m)}`.  Proof: the colour-`l` coefficients commute with `E_i^{(m)}`
(`colour_dividedE_of_ne`), and `E_i^{(m)}` is `k`-linear on morphisms. -/
theorem seriesRestriction : SeriesRestriction (κ := κ) hQ hQlin := by
  intro β D X f g _ E i γ U V _ u w E' d x sq1 sq2 l hl
  funext n
  let T := dividedE.{0,v,0,0} Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)
  have hadd : T.Additive := by
    have := (dividedAdjunction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i D)).isRightAdjoint
    exact Functor.additive_of_preserves_binary_products T
  have e1 := colourPlaced hQ hQlin E l n
  have e2 := colourPlaced hQ hQlin E' l n
  have key : x.hom ≫ colour hQ hQlin l n (restrictPow RD (wt κ) 0 V 0) =
      T.map (colour hQ hQlin l n (restrictPow RD (wt κ) 0 X 0)) ≫ x.hom := by
    have dv := colour_dividedE_of_ne hQ hQlin i l hl (eps RD (wt κ) i D) n (restrictPow RD (wt κ) 0 X 0)
    exact (colourNat hQ hQlin l n x.hom).trans (congrArg (· ≫ x.hom) dv)
  have hT1 : T.map (placedMap g ≫ placedMap f) ≫ x.hom = x.hom ≫ placedMap w ≫ placedMap u := by
    exact transport_nu T d x sq1 sq2
  have r1 : T.map (blockSeries hQ hQlin E l n • (placedMap g ≫ placedMap f)) =
      blockSeries hQ hQlin E l n • T.map (placedMap g ≫ placedMap f) :=
    dividedE_map_smul i _ _ _
  have ha : x.hom ≫ (if n = 0 then 𝟙 (restrictPow RD (wt κ) 0 V 0) else 0) =
      T.map (if n = 0 then 𝟙 (restrictPow RD (wt κ) 0 X 0) else 0) ≫ x.hom := by
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte, T.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · simp only [h0, ↓reduceIte, T.map_zero]
      exact Limits.comp_zero.trans Limits.zero_comp.symm
  rw [e1, e2] at key
  exact smul_left_injective k (placedNu_ne_zero E')
    (series_cancel T (fun u c => dividedE_map_smul i _ u c) x key ha hT1)

end SeriesRestrictionProof

end
end KleshchevMartin
