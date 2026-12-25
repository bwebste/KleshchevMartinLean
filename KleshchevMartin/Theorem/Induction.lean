/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.SplittingSupport
import KleshchevMartin.Theorem.SplittingAPI
import KleshchevMartin.Theorem.Choice
import KleshchevMartin.Crystal.DefectBound
import Mathlib.RingTheory.Jacobson.Semiprimary

/-! # Induction on defect and height for `thm:main`

We derive `cor:unique-splitting` from `prop:splitting` and use `prop:neighbour`
to rule out a nonsplit self-extension. -/

open Categorification Categorification.KLR Polynomial KLR.CyclotomicAction
namespace KleshchevMartin
noncomputable section

open CategoryTheory Crystal KleshchevMartin.DividedPowers
open AffineA (RD wt cyc cyc_eq)
open CategoryTheory.Limits
open scoped ZeroObject

universe v

/-- Paper prop:splitting, universally quantified. -/
def SplittingStmt : Prop :=
  ∀ {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
    {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
    {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
    {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
    (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
    [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]
    (_H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (_ns : ¬ ∃ s : D →ₗ[CycKLR k Q (cyc k κ) β] X, g.comp s = LinearMap.id)
    (i : Fin (n + 3)) (_hi : splittingIndex f g i),
    (∀ l, l ≠ i → blockSeries hQ hQlin E l = 0) ∧
    blockSeries hQ hQlin E i ≠ 0 ∧ 0 < phi RD (wt κ) i D

/-- Paper prop:neighbour, universally quantified. -/
def NeighbourStmt : Prop :=
  ∀ {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
    {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
    {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}
    {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
    (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
    [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]
    (_H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (i j : Fin (n + 3)) (_hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (_hi : blockSeries hQ hQlin E i ≠ 0)
    (_hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (_hj : eps RD (wt κ) j D = 0),
    let q := phi RD (wt κ) j D
    (∀ r : ℕ, q < r → blockSeries hQ hQlin E i r = 0) ∧
    representedExtension (dividedF Q (cyc k κ) RD (wt κ) j q.toNat) f g
      (fun _ _ _ h _ _ E' => by
        letI := h
        exact blockSeries hQ hQlin E' j = blockSeries hQ hQlin E i)

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}

variable  {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
variable {hQ : KLRSymm Q}
    {hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c}
    {hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j)}
    {hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat}
variable [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]

/-- Paper cor:unique-splitting, conditional on prop:splitting. -/
theorem unique_splitting_of (hs : SplittingStmt.{v}) (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (ns : ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id)
    (i j : I) (hi : splittingIndex f g i) (hj : splittingIndex f g j) : i = j := by
  by_contra h
  exact (hs hQ hlead hdeg hQlin H E ns i hi).2.1
    ((hs hQ hlead hdeg hQlin H E ns j hj).1 i h)

open TwoRep Serre HBridge

local notation "P" => restrictPow RD (wt κ) 0
local notation "δ" => twiceDefect RD (wt κ)

private lemma live : ¬ IsZero D := by
  let := IsSimpleModule.nontrivial (B β) D
  exact fun h => not_subsingleton D (ModuleCat.isZero_iff_subsingleton.mp h)

private lemma component_live {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (e : M ≅ P D 0) :
    ¬ IsZero (M (blockWeight RD (wt κ) β) ⟨β, rfl⟩) := by
  let b : WeightBlocks RD (wt κ) (blockWeight RD (wt κ) β) := ⟨β, rfl⟩
  exact fun h => live (D := D) (h.of_iso
    (Pi.isoApp (Pi.isoApp e _) b ≪≫ eqToIso (restrictPow_zero_self b D)).symm)

private lemma comparePlaced {γ : Multiset I} {U : ModuleCat.{v} (B γ)}
    (e : P U 0 ≅ P D 0) (i : I) :
    eps RD (wt κ) i D = eps RD (wt κ) i U ∧ phi RD (wt κ) i D = phi RD (wt κ) i U ∧
    ∀ l, wordDim Q β (Inflated D) l = wordDim Q γ (Inflated U) l := by
  have h : β = γ := by
    by_contra ne
    exact component_live e (placed_support 0 U _ _ ne)
  subst γ
  let b : WeightBlocks RD (wt κ) (blockWeight RD (wt κ) β) := ⟨β, rfl⟩
  let u : U ≅ D := eqToIso (restrictPow_zero_self b U).symm ≪≫
    Pi.isoApp (Pi.isoApp e _) b ≪≫ eqToIso (restrictPow_zero_self b D)
  exact ⟨eps_iso i u.symm, phi_iso i u.symm, wordDim_iso u.symm⟩

private lemma headPlaced : Nonempty (familyHead (P D 0) ≅ P D 0) := by
  refine ⟨Pi.isoMk fun x => Pi.isoMk fun b => ?_⟩
  change head (P D 0 x b) ≅ P D 0 x b
  by_cases h : β = b.val
  · subst β
    let e := eqToIso (restrictPow_zero_self b D)
    exact headIso e ≪≫ (Submodule.quotEquivOfEqBot _
      (IsSimpleModule.jacobson_eq_bot (B b.val) D)).toModuleIso ≪≫ e.symm
  · have z := placed_support 0 D x b (Ne.symm h)
    have hz := ModuleCat.isZero_iff_subsingleton.mp z
    refine IsZero.iso (ModuleCat.isZero_iff_subsingleton.mpr ?_) z
    let J := Module.jacobson (B b.val) (P D 0 x b)
    change Subsingleton ((P D 0 x b) ⧸ J)
    constructor
    intro u v
    obtain ⟨u, rfl⟩ := J.mkQ_surjective u
    obtain ⟨v, rfl⟩ := J.mkQ_surjective v
    exact congrArg J.mkQ (hz.elim u v)

private lemma stringStep (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (i j : I) (adj : RD.pair (RD.iY i) (RD.iX j) = -1)
    (hj : eps RD (wt κ) j D = 0) (r : ℕ) (hr : (r : ℤ) ≤ phi RD (wt κ) j D) :
    represented ((fTilde j)^[r] (P D 0)) (fun γ U =>
      IsSimpleModule (B γ) U ∧ phi RD (wt κ) i D ≤ phi RD (wt κ) i U ∧
      ∀ l, wordDim Q β (Inflated D) l ≠ 0 →
        wordDim Q γ (Inflated U) (l ++ List.replicate r j) ≠ 0) := by
  induction r with
  | zero => exact ⟨β, D, ⟨Iso.refl _⟩, inferInstance, le_rfl, fun l h => by simpa using h⟩
  | succ r ih =>
    obtain ⟨γ, U, ⟨e⟩, hu, hp, hl⟩ := ih (by omega)
    obtain ⟨τ, V, ⟨a₁⟩, hv⟩ := (H.h2 j β D inferInstance hj (r+1) hr).1
    obtain ⟨a₂⟩ := H.h3 j β D inferInstance (r+1)
    have ed : (fTilde j)^[r+1] (P D 0) ≅ P V 0 := a₂.symm ≪≫ a₁
    refine ⟨τ, V, ⟨ed⟩, hv, ?_⟩
    rw [Function.iterate_succ_apply'] at ed
    let ev := (fTildeIso j e).symm ≪≫ ed
    have nz : ¬ IsZero (fTilde j (P U 0)) := by
      intro z
      exact component_live ev ((IsZero.iff_id_eq_zero _).2
        (congrFun (congrFun ((IsZero.iff_id_eq_zero _).1 z) _) _))
    obtain ⟨σ, W, ⟨ew⟩, hw⟩ := H.h4 i j γ U hu adj nz
    obtain ⟨_, e₂, _⟩ := comparePlaced (ew.symm ≪≫ ev) i
    obtain ⟨ρ, Y, ⟨ey⟩, hy⟩ := word_fTilde hQ hlead hQlin j U nz
    obtain ⟨_, _, e₃⟩ := comparePlaced (ey.symm ≪≫ ev) i
    refine ⟨by rcases hw with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> omega, fun l h => ?_⟩
    rw [e₃, List.replicate_succ', ← List.append_assoc]
    exact hy _ (hl l h)

private lemma stringEnd (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (i j : I) (adj : RD.pair (RD.iY i) (RD.iX j) = -1)
    (hj : eps RD (wt κ) j D = 0) {γ : Multiset I} {U : ModuleCat.{v} (B γ)}
    [IsSimpleModule (B γ) U]
    (d : (dividedF Q (cyc k κ) RD (wt κ) j (phi RD (wt κ) j D).toNat).obj (P D 0) ≅ P U 0) :
    phi RD (wt κ) i D ≤ phi RD (wt κ) i U ∧ ∀ l, wordDim Q β (Inflated D) l ≠ 0 →
      wordDim Q γ (Inflated U) (l ++ List.replicate (phi RD (wt κ) j D).toNat j) ≠ 0 := by
  have h := (H.h1 j β D inferInstance).1
  obtain ⟨τ, W, ⟨ew⟩, _, hp, hl⟩ :=
    stringStep H i j adj hj (phi RD (wt κ) j D).toNat (by omega)
  obtain ⟨e⟩ := H.h3 j β D inferInstance (phi RD (wt κ) j D).toNat
  obtain ⟨u⟩ := headPlaced (D := U)
  obtain ⟨_, e₂, e₃⟩ := comparePlaced
    (ew.symm ≪≫ e.symm ≪≫ familyHeadIso d ≪≫ u) i
  rw [e₂]
  exact ⟨hp, fun l h => by rw [e₃]; exact hl l h⟩

private lemma nonnegative (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (U : ModuleCat.{v} (B β)) [IsSimpleModule (B β) U] : 0 ≤ δ β :=
  twiceDefect_nonneg RD (wt κ) U (fun γ V h j =>
    (H.h1 j γ V ((simple_iff_isSimpleModule' V).mp h)).1) live

omit [IsSimpleModule (B β) D] in
private lemma restrictionDefect (i : I) {γ : Multiset I}
    (h : Multiset.replicate (eps RD (wt κ) i D) i + γ = β) :
    δ γ = δ β - 2 * (eps RD (wt κ) i D : ℤ) * phi RD (wt κ) i D := by
  have le : eps RD (wt κ) i D ≤ β.count i :=
    Multiset.le_count_iff_replicate_le.mpr ((Multiset.le_add_right _ γ).trans h.le)
  have eq := twiceDefect_sub_replicate RD (wt κ) β i _ le
  have sub : β - Multiset.replicate (eps RD (wt κ) i D) i = γ := by
    conv => lhs; lhs; rw [← h]
    simp
  rw [sub] at eq
  rw [eq, phi, blockWeight, neg_sub]
  simp only [QuantumGroup.CartanDatum.ofGraph, ↓reduceIte]
  ring

private lemma seriesObstruction (E : SelfExtension f g) (j : I)
    (h : blockSeries hQ hQlin E j ≠ 0) :
    ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id := by
  let := Module.restrictScalars k (B β) D
  let := Module.restrictScalars k (B β) X
  let := IsScalarTower.restrictScalars k (B β) D
  let := IsScalarTower.restrictScalars k (B β) X
  intro sec
  apply h
  funext r
  by_contra ne
  exact SelfExtension.nonsplit κ (cyc_eq k κ) (fun j l h => by
    obtain ⟨c, hc, eq⟩ := hQlin j l h
    exact ⟨c, _, hc, eq⟩) hQ E j r ne sec

/-- The remaining exactness and presentation step for `thm:main`. -/
def RestrictionPresentation (Q : I → I → MvPolynomial (Fin 2) k) : Prop :=
  ∀ {γ : Multiset I} {U V : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)}
    [IsSimpleModule (CycKLR k Q (cyc k κ) γ) U]
    {u : U →ₗ[CycKLR k Q (cyc k κ) γ] V} {w : V →ₗ[CycKLR k Q (cyc k κ) γ] U},
    SelfExtension u w → ∀ i, 0 < eps RD (wt κ) i U →
    representedExtension (dividedE Q (cyc k κ) RD (wt κ) i (eps RD (wt κ) i U)) u w
      (fun _ _ _ _ _ _ _ => True)

private def Sections (Q : I → I → MvPolynomial (Fin 2) k) (γ : Multiset I) : Prop :=
  ∀ {U V : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)}
    [IsSimpleModule (CycKLR k Q (cyc k κ) γ) U]
    {u : U →ₗ[CycKLR k Q (cyc k κ) γ] V} {w : V →ₗ[CycKLR k Q (cyc k κ) γ] U},
    SelfExtension u w → ∃ s : U →ₗ[CycKLR k Q (cyc k κ) γ] V, w.comp s = LinearMap.id

private lemma restrictSplit (hr : RestrictionPresentation (κ := κ) Q)
    (E : SelfExtension f g) (i : I) (hi : 0 < eps RD (wt κ) i D)
    (ih : ∀ γ, δ γ = δ β - 2 * (eps RD (wt κ) i D : ℤ) * phi RD (wt κ) i D →
      γ.card < β.card → Sections (κ := κ) Q γ) : splittingIndex f g i := by
  obtain ⟨γ, U, V, hu, u, w, e, d, x, l, r, _⟩ := hr E i hi
  refine ⟨hi, γ, U, V, hu, u, w, e, d, x, l, r, ?_⟩
  have h : Multiset.replicate (eps RD (wt κ) i D) i + γ = β := by
    by_contra ne
    exact component_live d (dividedE_support i _ (placed_support 0 D) _ _ ne)
  have hc := congrArg Multiset.card h
  rw [Multiset.card_add, Multiset.card_replicate] at hc
  exact ih γ (restrictionDefect i h) (by omega) e

omit [IsSimpleModule (B β) D] in
private lemma neighbourDefect (j : I) (hj : eps RD (wt κ) j D = 0)
    (hq : 0 ≤ phi RD (wt κ) j D) :
    δ (Multiset.replicate (phi RD (wt κ) j D).toNat j + β) = δ β := by
  rw [add_comm _ β, twiceDefect_add_replicate, Int.toNat_of_nonneg hq]
  simp [phi, blockWeight, neg_sub, hj]

private lemma excludeNeighbour (hs : SplittingStmt.{v}) (hnbr : NeighbourStmt.{v})
    (hr : RestrictionPresentation (κ := κ) Q) (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (E : SelfExtension f g) (ns : ¬ ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id)
    (i : I) (hκ : κ i ≤ 1) (hi : splittingIndex f g i)
    (only : ∀ j, j ≠ i → eps RD (wt κ) j D = 0)
    (ih : ∀ γ, δ γ < δ β → Sections (κ := κ) Q γ) : False := by
  obtain ⟨hz, hnz, hp⟩ := hs hQ hlead hdeg hQlin H E ns i hi
  obtain ⟨j, q, ne, adj, word⟩ := exists_neighbour hlead hQlin hκ hi.1 hp only
  have hj := only j ne
  obtain ⟨γ, U, V, hu, u, w, e, d, _, _, _, eq⟩ :=
    (hnbr hQ hlead hdeg hQlin H E i j hz hnz adj hj).2
  have hq := (H.h1 j β D inferInstance).1
  have hγ : γ = Multiset.replicate (phi RD (wt κ) j D).toNat j + β := by
    by_contra bad
    exact component_live d (dividedF_support j _ (placed_support 0 D) _ _ bad)
  have same : δ γ = δ β := by rw [hγ, neighbourDefect j hj hq]
  obtain ⟨hphi, words⟩ := stringEnd H i j adj hj d
  have ht : eps RD (wt κ) j U ≤ (phi RD (wt κ) j D).toNat := by
    obtain ⟨τ, W, ⟨ew⟩, _, he, _⟩ := (H.h1 j β D inferInstance).2.2
    have := (comparePlaced (ew.symm ≪≫ d) j).1
    omega
  have pos : 0 < eps RD (wt κ) i U := eps_pos_of_word hQ hlead hQlin ne adj ht (words _ word)
  have nz : blockSeries hQ hQlin e j ≠ 0 := eq.trans_ne hnz
  apply nz
  apply (hs hQ hlead hdeg hQlin H e (seriesObstruction e j nz) i
    (restrictSplit hr e i pos ?_)).1 j ne
  intro τ ht _
  apply ih
  have lt : 0 < 2 * (eps RD (wt κ) i U : ℤ) * phi RD (wt κ) i U :=
    mul_pos (mul_pos (by decide) (by omega)) (by omega)
  omega

private lemma sectionStep (hκ : ∀ i, κ i ≤ 1) (hs : SplittingStmt.{v}) (hnbr : NeighbourStmt.{v})
    (hr : RestrictionPresentation (κ := κ) Q) (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (ih : ∀ γ, δ γ < δ β → Sections (κ := κ) Q γ)
    (short : ∀ γ, δ γ = δ β → γ.card < β.card → Sections (κ := κ) Q γ)
    {U V : ModuleCat.{v} (B β)} [hu : IsSimpleModule (B β) U]
    {u : U →ₗ[B β] V} {w : V →ₗ[B β] U} (e : SelfExtension u w) :
    ∃ s : U →ₗ[B β] V, w.comp s = LinearMap.id := by
  by_cases hb : β = 0
  · subst β
    exact zeroBlock_section w e.surj
  by_contra ns
  have allSplit (i : I) (hi : 0 < eps RD (wt κ) i U) : splittingIndex u w i := by
    apply restrictSplit hr e i hi
    intro γ eq hc
    have hp := (H.h1 i β U hu).1
    have h : 0 ≤ 2 * (eps RD (wt κ) i U : ℤ) * phi RD (wt κ) i U :=
      mul_nonneg (by omega) hp
    rcases lt_or_eq_of_le (show δ γ ≤ δ β by omega) with lt | same
    · exact fun {_ _} [_] {_ _} ext => ih γ lt ext
    exact fun {_ _} [_] {_ _} ext => short γ same hc ext
  obtain ⟨i, hi⟩ := exists_pos_eps RD (wt κ) U hb live
  apply excludeNeighbour hs hnbr hr H e ns i (hκ i) (allSplit i hi) _ ih
  intro j ne
  by_contra hj
  exact ne (unique_splitting_of hs H e ns j i (allSplit j (Nat.pos_of_ne_zero hj))
    (allSplit i hi))

private lemma allSections (hκ : ∀ i, κ i ≤ 1) (hs : SplittingStmt.{v}) (hnbr : NeighbourStmt.{v})
    (hr : RestrictionPresentation (κ := κ) Q) (H : CrystalProperties κ Q hQ hlead hdeg hQlin)
    (β : Multiset I) : Sections (κ := κ) Q β := by
  induction hd : (δ β).toNat using Nat.strong_induction_on generalizing β with
  | h d lower =>
    induction hc : β.card using Nat.strong_induction_on generalizing β with
    | h c shorter =>
      refine fun e => sectionStep hκ hs hnbr hr H ?_ ?_ e
      · intro γ lt U V hu u w e
        have hg := nonnegative H U
        exact lower (δ γ).toNat (by omega) γ rfl e
      · intro γ same small
        exact shorter γ.card (by omega) γ (by rw [same, hd]) rfl

/-- Paper thm:main (Theorem A), from prop:splitting, prop:neighbour
and the block presentation of the divided restriction sequence. -/
theorem theoremA_of (hκ : ∀ i, κ i ≤ 1) (hs : SplittingStmt.{v}) (hn : NeighbourStmt.{v})
    (hr : RestrictionPresentation (κ := κ) Q)
    (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g) :
    letI := Module.restrictScalars k (B β) D
    letI := Module.restrictScalars k (B β) X
    FiniteDimensional k D → FiniteDimensional k X →
    ∃ s : D →ₗ[B β] X, g.comp s = LinearMap.id := by
  intro _ _
  exact allSections hκ hs hn hr H β E

end
end KleshchevMartin
