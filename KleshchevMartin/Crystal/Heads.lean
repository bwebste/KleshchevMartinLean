/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.HeadSupport
import KleshchevMartin.Theorem.SplittingSupport
import Categorification.KLR.ReindexConcat
import Categorification.KLR.Crystal.Lemma314
import KleshchevMartin.Crystal.KLBridge
import Categorification.KLR.Crystal.CrystalOps

/-! # Simple quotients in the paper's thm:crystal -/

open CategoryTheory Limits Categorification KLR KLRAlgebra
open KleshchevMartin.HBridge

namespace KleshchevMartin.HHeads
noncomputable section
open AffineA (RD cyc)
universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}

variable {β ν : Multiset (Fin (n + 3))}
variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

include hQ hQlin in
private theorem factors :
    ∃ P : I → I → MvPolynomial (Fin 2) k,
      (∀ i j, i ≠ j → Q i j = P j i * MvPolynomial.rename ![1, 0] (P i j)) ∧
      ∀ i j, i ≠ j → P i j ≠ 0 := by
  apply exists_factor_of_klrSymm hQ
  intro i j h
  obtain ⟨c, hc, he⟩ := hQlin i j h
  rw [he]
  exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc.ne_zero)
    (pow_ne_zero _ (sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by decide : (0 : Fin 2) ≠ 1))))

section Lift
variable {γ : Multiset (ULift.{v} (Fin (n + 3)))}
  (h : β.map ULift.up = γ)

/-- The KLR parameters `Q` reindexed by colours lifted to the universe of `k`. -/
abbrev liftQ (Q : I → I → MvPolynomial (Fin 2) k) (p q : ULift.{v} (Fin (n + 3))) :=
  Q p.down q.down

private abbrev labels (Q : I → I → MvPolynomial (Fin 2) k)
    (h : β.map ULift.up = γ) :=
  (SeqRelabel.ofInjective ULift.up_injective (liftQ Q) β).castRight h

/-- Inflation in the common universe used by KL I (arXiv:0803.4121v2), Lemma 3.14. -/
def Lifted (_h : β.map ULift.up = γ) (D : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)) :
    Type v := Inflated D

variable (D₀ : ModuleCat.{v} (CycKLR k Q (cyc k κ) β))
instance : AddCommGroup (Lifted h D₀) := inferInstanceAs (AddCommGroup (Inflated D₀))
instance : Module k (Lifted h D₀) := inferInstanceAs (Module k (Inflated D₀))
instance : Module (KLRAlgebra k (liftQ Q) γ) (Lifted h D₀) :=
  Module.compHom (Inflated D₀) (relabelEquiv (labels Q h)).symm.toRingHom

instance : IsScalarTower k (KLRAlgebra k (liftQ Q) γ) (Lifted h D₀) where
  smul_assoc c r d := by
    let e := (relabelEquiv (labels Q h)).symm
    change e (c • r) • (show Inflated D₀ from d) = c • (e r • (show Inflated D₀ from d))
    rw [map_smul, smul_assoc]

instance [IsSimpleModule (CycKLR k Q (cyc k κ) β) D₀] :
    IsSimpleModule (KLRAlgebra k (liftQ Q) γ) (Lifted h D₀) := by
  have := IsSimpleModule.nontrivial (KLRAlgebra k Q β) (Inflated D₀)
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨this, ?_⟩
  intro m hm y
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective (KLRAlgebra k Q β)
    (show (show Inflated D₀ from m) ≠ 0 from hm) (show Inflated D₀ from y)
  obtain ⟨s, rfl⟩ := (relabelEquiv (labels Q h)).symm.surjective r
  exact ⟨s, hr⟩

instance [Module.Finite k (Inflated D₀)] : Module.Finite k (Lifted h D₀) :=
  inferInstanceAs (Module.Finite k (Inflated D₀))

include hQlin in
theorem lifted_nil (b : Fin γ.card) :
    SmulNilpotent (x b : KLRAlgebra k (liftQ Q) γ) (Lifted h D₀) := by
  subst γ
  obtain ⟨N, hN⟩ := pull_nil hQlin D₀ (Fin.cast (Multiset.card_map ULift.up β) b)
  refine ⟨N, fun d => ?_⟩
  change (reindexEquiv ULift.up_injective (liftQ Q) β).symm (x b ^ N) •
    (show Inflated D₀ from d) = 0
  rw [map_pow, reindexEquiv_symm_x]
  exact hN d

open scoped TensorProduct
variable {δ : Multiset (ULift.{v} (Fin (n + 3)))}
  (g : ν.map ULift.up = δ) (t : (β + ν).map ULift.up = γ + δ)

private theorem append_labels (Q : I → I → MvPolynomial (Fin 2) k)
    (s : KLR.Seq β) (u : KLR.Seq ν) :
    (labels Q t).equiv (s.append u) =
      ((labels Q h).equiv s).append ((labels Q g).equiv u) := by
  simp only [labels, SeqRelabel.castRight_equiv, SeqRelabel.ofInjective, Seq.mapEquiv_apply]
  exact KLR.Seq.seqCast_map_append h g t s u

include g in
theorem lifted_corner (S₀ : ModuleCat.{v} (CycKLR k Q (cyc k κ) (β + ν)))
    (r : KLRAlgebra k Q β) (d : Lifted t S₀) :
    concat (liftQ Q) γ δ (relabelHom (labels Q h) r ⊗ₜ[k] 1) • d =
      (show Inflated S₀ from concat Q β ν (r ⊗ₜ[k] 1) • (show Inflated S₀ from d)) := by
  rw [← relabelHom_concat_tmul_one (labels Q h) (labels Q g) (labels Q t)
    (append_labels h g t Q)]
  let e := relabelEquiv (labels Q t)
  change e.symm (e _) • (show Inflated S₀ from d) = _
  rw [AlgEquiv.symm_apply_apply]


include hQ hlead hQlin in
/-- Factorial socle in thm:crystal over lifted labels, KL I
(arXiv:0803.4121v2), Lemma 3.14. -/
theorem lifted_socle (S₀ : ModuleCat.{v} (CycKLR k Q (cyc k κ) (β + ν)))
    [IsSimpleModule (CycKLR k Q (cyc k κ) (β + ν)) S₀]
    {j : ULift.{v} (Fin (n + 3))} (hj : ∀ b ∈ δ, b = j)
    (hle : δ.card ≤ epsI (liftQ Q) (γ + δ) j (Lifted t S₀)) :
    Nonempty (resLeftSocle (liftQ Q) γ δ (Lifted t S₀) ≃ₗ[KLRAlgebra k (liftQ Q) γ]
      (Fin δ.card.factorial → (KLRMod.eIter j γ δ.card
        ((KLRMod.of (Q := liftQ Q) (ν := γ + δ) (Lifted t S₀)).cast
          (add_replicate_eq hj))).carrier)) := by
  have := pull_finite hlead S₀
  have := IsSimpleModule.nontrivial (KLRAlgebra k (liftQ Q) (γ + δ)) (Lifted t S₀)
  have := (nontrivial_resSub_iff hj).2 hle
  have : IsArtinian (TensorKLR (liftQ Q) γ δ) (ResSub (liftQ Q) γ δ (Lifted t S₀)) :=
    isArtinian_of_tower k inferInstance
  obtain ⟨T, hT, -⟩ := (eq_bot_or_exists_atom_le
    (⊤ : Submodule (TensorKLR (liftQ Q) γ δ) (ResSub (liftQ Q) γ δ (Lifted t S₀)))).resolve_left
      top_ne_bot
  have := isSimpleModule_iff_isAtom.mpr hT
  obtain ⟨P, hp, hn⟩ := factors hQ hQlin
  obtain ⟨he, e⟩ := lemma_3_14 (P := liftQ P) hj
    (fun b c hbc => hp b.down c.down (fun h => hbc (ULift.ext _ _ h)))
    (fun b c hbc => hn b.down c.down (fun h => hbc (ULift.ext _ _ h)))
    (lifted_nil hQlin t S₀) hle T
  rw [he]
  exact e

/-- Relabelling preserves the right-tail statistic in thm:crystal
(KL I, arXiv:0803.4121v2, §3.2). -/
theorem lifted_eps (i : I) :
    epsI (liftQ Q) γ (ULift.up i) (Lifted h D₀) = epsI Q β i (Inflated D₀) := by
  subst γ
  let E := KLR.Seq.mapEquiv (ULift.up_injective : Function.Injective
    (ULift.up : I → ULift.{v} I)) β
  have supp (s : KLR.Seq β) :
      fixSub k (Lifted (γ := β.map ULift.up) rfl D₀)
        (e (E s) : KLRAlgebra k (liftQ Q) _) =
      fixSub k (Inflated D₀) (e s : KLRAlgebra k Q β) := by
    apply Submodule.ext
    intro d
    change (reindexEquiv ULift.up_injective (liftQ Q) β).symm (e (E s)) •
      (show Inflated D₀ from d) = d ↔ (e s : KLRAlgebra k Q β) • (show Inflated D₀ from d) = d
    rw [reindexEquiv_symm_e, show (KLR.Seq.mapEquiv ULift.up_injective β).symm (E s) = s
      from E.symm_apply_apply s]
  have len (s : KLR.Seq β) : KLR.Seq.tailLen (ULift.up i) (E s) = KLR.Seq.tailLen i s := by
    have hc := Multiset.card_map (ULift.up : I → ULift.{v} I) β
    apply le_antisymm <;> apply KLR.Seq.le_tailLen
    · refine ⟨(KLR.Seq.tailLen_le_card _).trans hc.le, fun b hb => ?_⟩
      exact ULift.up_injective (KLR.Seq.apply_eq_of_le_tailLen
        (s := E s) (i := ULift.up i) (a := Fin.cast hc.symm b) (by simp only [Fin.val_cast]; omega))
    · refine ⟨(KLR.Seq.tailLen_le_card _).trans hc.ge, fun b hb => ?_⟩
      exact congrArg ULift.up (KLR.Seq.apply_eq_of_le_tailLen
        (s := s) (i := i) (a := Fin.cast hc b) (by simpa only [Fin.val_cast, hc] using hb))
  apply le_antisymm <;> apply epsI_le_iff.mpr <;> intro s hs
  · obtain ⟨s, rfl⟩ := E.surjective s
    rw [supp] at hs
    rw [len]
    exact tailLen_le_epsI hs
  · rw [← len]
    apply tailLen_le_epsI
    rwa [supp]

variable (S₀ : ModuleCat.{v} (CycKLR k Q (cyc k κ) (β + ν)))

include h g in
private theorem lifted_one (d : Lifted t S₀) :
    oneConcat (liftQ Q) γ δ • d =
      (show Inflated S₀ from oneConcat Q β ν • (show Inflated S₀ from d)) := by
  simpa only [map_one, concat_one_tmul_one] using lifted_corner h g t S₀ 1 d

/-- The right-tail restriction space in thm:crystal, KL I
(arXiv:0803.4121v2), §3.2, is unchanged by lifting labels. -/
def liftedResLeft (h : β.map ULift.up = γ) (g : ν.map ULift.up = δ)
    (t : (β + ν).map ULift.up = γ + δ) :
    ResLeft Q β ν (Inflated S₀) ≃ₗ[k] ResLeft (liftQ Q) γ δ (Lifted t S₀) where
  toFun z := ResLeft.ofRes ⟨(ResLeft.toRes z).val,
    (lifted_one h g t S₀ _).trans (ResLeft.toRes z).property⟩
  invFun z := ResLeft.ofRes ⟨(ResLeft.toRes z).val,
    (lifted_one h g t S₀ _).symm.trans (ResLeft.toRes z).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem liftedResLeft_smul (r : KLRAlgebra k Q β) (z : ResLeft Q β ν (Inflated S₀)) :
    liftedResLeft S₀ h g t (r • z) =
      relabelHom (labels Q h) r • liftedResLeft S₀ h g t z :=
  Subtype.ext (lifted_corner h g t S₀ r (ResLeft.toRes z).val).symm

end Lift

variable {i : Fin (n + 3)} (hi : ∀ j ∈ ν, j = i)
  (S : ModuleCat.{v} (CycKLR k Q (cyc k κ) (β + ν))) [IsSimpleModule (CycKLR k Q (cyc k κ) (β + ν)) S]

variable (D : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)) [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]

/-- Maps to the ordinary restriction in KL I (arXiv:0803.4121v2), §3.2. -/
abbrev TailHom (D : ModuleCat.{v} (CycKLR k Q (cyc k κ) β))
    (S : ModuleCat.{v} (CycKLR k Q (cyc k κ) (β + ν))) :=
  Inflated D →ₗ[KLRAlgebra k Q β] ResLeft Q β ν (Inflated S)

include hi hlead in
/-- Vanishing above ε in thm:crystal, by KL I (arXiv:0803.4121v2), §3.2. -/
theorem hom_zero (h : epsI Q (β + ν) i (Inflated S) < ν.card) (f : TailHom D S) : f = 0 := by
  have := pull_finite hlead S
  have := IsSimpleModule.nontrivial (CycKLR k Q (cyc k κ) (β + ν)) S
  by_contra hf
  apply h.not_ge
  exact (exists_isAtom_resLeft_iff hi).1 ⟨LinearMap.range f,
    isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr
      (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm)⟩

variable (hone : ν.card = 1)
include hi hone hQ hlead hQlin in
/-- One-step branching in thm:crystal, KL I (arXiv:0803.4121v2), Corollary 3.12
and Lemma 3.15. The nonzero Hom is generated by any nonzero map. -/
theorem branching :
    ((∃ f : TailHom D S, f ≠ 0) ↔ Nonempty (CrystalE Q β ν (Inflated S) ≃ₗ[KLRAlgebra k Q β] Inflated D)) ∧
    ((∃ f : TailHom D S, f ≠ 0) ↔ Nonempty (CrystalF Q β hi (Inflated D) ≃ₗ[KLRAlgebra k Q (β + ν)]
      Inflated S)) ∧
    ∀ f : TailHom D S, f ≠ 0 → ∀ g : TailHom D S, ∃ c : k, g = c • f := by
  obtain ⟨P, hp, hp'⟩ := factors hQ hQlin
  have := pull_finite hlead D
  have := pull_finite hlead S
  have := IsSimpleModule.nontrivial (CycKLR k Q (cyc k κ) β) D
  have range_eq (f : TailHom D S) (hf : f ≠ 0) : crystalESub Q β ν (Inflated S) = LinearMap.range f :=
    crystalESub_eq_of_isAtom hi hone hp hp' (pull_nil hQlin S)
      (isSimpleModule_iff_isAtom.mp (IsSimpleModule.congr
        (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm))
  have h : (∃ f : TailHom D S, f ≠ 0) ↔ Nonempty (CrystalE Q β ν (Inflated S) ≃ₗ[KLRAlgebra k Q β] Inflated D) := by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨(LinearEquiv.ofEq _ _ (range_eq f hf)).trans
        (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)).symm⟩
    · rintro ⟨e⟩
      refine ⟨(crystalESub Q β ν (Inflated S)).subtype.comp e.symm.toLinearMap, ?_⟩
      intro he
      obtain ⟨d, hd⟩ := exists_ne (0 : Inflated D)
      exact hd (e.symm.map_eq_zero_iff.mp (Subtype.ext (LinearMap.congr_fun he d)))
  refine ⟨h, h.trans (lemma_3_15 hi hone hp hp' (pull_nil hQlin D) (pull_nil hQlin S)).symm, ?_⟩
  intro f hf g
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, zero_smul]⟩
  let e := LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)
  let t := g.codRestrict (LinearMap.range f) fun d => by
    rw [← range_eq f hf, range_eq g hg]
    exact ⟨d, rfl⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isSimpleModule hp hp' (pull_nil hQlin D)
    (e.symm.toLinearMap.comp t)
  refine ⟨c, LinearMap.ext fun d => ?_⟩
  have he := congrArg f (hc d)
  change f (e.symm (t d)) = f (c • d) at he
  rw [show f (e.symm (t d)) = g d from congrArg Subtype.val (e.apply_symm_apply (t d)),
    ← LinearMap.coe_restrictScalars k f, map_smul] at he
  exact he

open KleshchevMartin.DividedPowers KleshchevMartin.Crystal
open AffineA (wt)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- H3 for one step in thm:crystal, by Chuang–Rouquier
(arXiv:math/0407205v2), Lemma 5.13. -/
theorem h3_one (j : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) :
    Nonempty (familyHead ((dividedF Q (cyc k κ) RD (wt κ) j 1).obj M) ≅ (fTilde j)^[1] M) := by
  obtain ⟨J, fj, dj, hc, ⟨e⟩⟩ := exists_iso_biproduct_dividedF Q (cyc k κ) RD (wt κ) j 1 M
  obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hc
  let F := fun _ : J => (dividedF Q (cyc k κ) RD (wt κ) j 1).obj M
  let iso : F u ≅ ⨁ F :=
    { hom := biproduct.ι F u
      inv := biproduct.π F u
      hom_inv_id := by simp
      inv_hom_id := by
        apply biproduct.hom_ext
        intro b
        rw [hu b]
        simp }
  exact ⟨familyHeadIso (iso ≪≫ e)⟩

open CyclotomicAction Sl2
local notation "B" => CycKLR k Q (cyc k κ)
local notation "P₀" => restrictPow RD (wt κ) 0

private def inflateHom (M N : ModuleCat.{v} (B β)) :
    (M ⟶ N) ≃ₗ[k] (Inflated M →ₗ[KLRAlgebra k Q β] Inflated N) where
  toFun f := { toFun := f.hom
               map_add' := map_add f.hom
               map_smul' := fun r => map_smul f.hom (CycKLR.mk k Q (cyc k κ) β r) }
  invFun f := ModuleCat.ofHom {
    toFun := f
    map_add' := map_add f
    map_smul' := fun b m => by
      obtain ⟨r, rfl⟩ := CycKLR.mk_surjective b
      exact map_smul f r (show Inflated M from m) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def post {R X Y Z : Type v} [Ring R] [Algebra k R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [Module k Y]
    [IsScalarTower k R Y] [AddCommGroup Z] [Module R Z] [Module k Z] [IsScalarTower k R Z]
    (e : Y ≃ₗ[R] Z) : (X →ₗ[R] Y) ≃ₗ[k] (X →ₗ[R] Z) where
  toFun f := e.toLinearMap.comp f
  invFun f := e.symm.toLinearMap.comp f
  left_inv f := LinearMap.ext fun x => e.symm_apply_apply (f x)
  right_inv f := LinearMap.ext fun x => e.apply_symm_apply (f x)
  map_add' f g := LinearMap.ext fun x => map_add e (f x) (g x)
  map_smul' c f := LinearMap.ext fun x => map_smul (e.restrictScalars k) c (f x)

private abbrev up (β : Multiset I) := β.map (ULift.up : I → ULift.{v} I)
private abbrev lifted (D : ModuleCat.{v} (B β)) := Lifted (γ := up.{v} β) rfl D
private abbrev addUp (β ν : Multiset I) : up.{v} (β + ν) = up.{v} β + up.{v} ν :=
  Multiset.map_add ULift.up β ν

private def liftHom :
    TailHom D S ≃ₗ[k] (lifted D →ₗ[KLRAlgebra k (liftQ Q) (up β)]
      ResLeft (liftQ Q) (up β) (up ν) (Lifted (addUp β ν) S)) := by
  let e := liftedResLeft S rfl rfl (addUp β ν)
  let u := relabelEquiv (labels Q (γ := up.{v} β) rfl)
  have act (r : KLRAlgebra k Q β) (d : lifted D) :
      u r • d = (show Inflated D from r • (show Inflated D from d)) := by
    change u.symm (u r) • (show Inflated D from d) = _
    rw [u.symm_apply_apply]
  refine
    { toFun := fun f => { toFun := fun d => e (f d)
                          map_add' := fun x y => (congrArg e (map_add f
                            (show Inflated D from x) (show Inflated D from y))).trans (map_add e _ _)
                          map_smul' := ?_ }
      invFun := fun g => { toFun := fun d => e.symm (g d)
                           map_add' := fun x y => (congrArg e.symm (map_add g
                             (show lifted D from x) (show lifted D from y))).trans (map_add e.symm _ _)
                           map_smul' := ?_ }
      left_inv := fun f => LinearMap.ext fun d => e.symm_apply_apply (f d)
      right_inv := fun g => LinearMap.ext fun d => e.apply_symm_apply (g d)
      map_add' := fun f g => LinearMap.ext fun d => map_add e (f d) (g d)
      map_smul' := fun c f => LinearMap.ext fun d => map_smul e c (f d) }
  · intro b d
    obtain ⟨r, rfl⟩ := u.surjective b
    rw [act, map_smul]
    exact liftedResLeft_smul _ _ _ _ _ _
  · intro r d
    apply e.injective
    rw [e.apply_symm_apply]
    refine (congrArg g (act r d).symm).trans ((map_smul g (u r) (show lifted D from d)).trans ?_)
    exact (congrArg (fun z => u r • z) (e.apply_symm_apply (g d)).symm).trans
      (liftedResLeft_smul rfl rfl (addUp β ν) S r (e.symm (g d))).symm

include hi in
private theorem sameLabel : ∀ b ∈ up.{v} ν, b = (ULift.up i : ULift.{v} I) := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hb
  exact congrArg ULift.up (hi c hc)

/-- KL I (arXiv:0803.4121v2), Lemma 3.13, iterated crystal restriction
with the right tail specified as a multiset. -/
abbrev crystalIter (hi : ∀ j ∈ ν, j = i) (S : ModuleCat.{v} (B (β + ν))) :=
  KLRMod.eIter (ULift.up i) (up β) (up.{v} ν).card
    ((KLRMod.of (Q := liftQ Q) (ν := up β + up ν) (Lifted (addUp β ν) S)).cast
      (add_replicate_eq (sameLabel hi)))

private def toSocle :
    TailHom D S ≃ₗ[k] (lifted D →ₗ[KLRAlgebra k (liftQ Q) (up β)]
      resLeftSocle (liftQ Q) (up β) (up ν) (Lifted (addUp β ν) S)) := by
  let U := resLeftSocle (liftQ Q) (up β) (up ν) (Lifted (addUp β ν) S)
  refine (liftHom S D).trans (LinearEquiv.symm (LinearEquiv.ofBijective
    (show (lifted D →ₗ[KLRAlgebra k (liftQ Q) (up β)] U) →ₗ[k] _ from
      { toFun := fun f => U.subtype.comp f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) ⟨?_, ?_⟩))
  · intro f g h
    exact LinearMap.ext fun d => Subtype.ext (LinearMap.congr_fun h d)
  · intro f
    by_cases hf : f = 0
    · exact ⟨0, hf.symm⟩
    have he := LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf)
    have le : LinearMap.range f ≤ U := le_resLeftSocle _ (IsSimpleModule.congr he.symm)
    exact ⟨f.codRestrict U fun d => le ⟨d, rfl⟩, rfl⟩

include hQ hlead hQlin in
private theorem iterSpec (hle : ν.card ≤ epsI Q (β + ν) i (Inflated S)) :
    (crystalIter hi S).Good ∧
    Nonempty (TailHom D S ≃ₗ[k] (Fin (up.{v} ν).card.factorial →
      (lifted D →ₗ[KLRAlgebra k (liftQ Q) (up β)] (crystalIter hi S).carrier))) := by
  have hl : (up.{v} ν).card ≤ epsI (liftQ Q) (up β + up ν) (ULift.up i)
      (Lifted (addUp β ν) S) := by
    rw [lifted_eps, Multiset.card_map]
    exact hle
  obtain ⟨e⟩ := lifted_socle hQ hlead hQlin (addUp β ν) S (sameLabel hi) hl
  refine ⟨?_, ⟨((toSocle S D).trans (post e)).trans (LinearEquiv.linearMapPi k).symm⟩⟩
  have := pull_finite hlead S
  have hg : (KLRMod.of (Q := liftQ Q) (ν := up β + up ν) (Lifted (addUp β ν) S)).Good :=
    ⟨inferInstance, inferInstance, lifted_nil hQlin _ S⟩
  obtain ⟨P, hp, hn⟩ := factors hQ hQlin
  exact (KLRMod.eIter_spec (P := liftQ P) (i := ULift.up i)
    (fun b c hbc => hp b.down c.down (fun h => hbc (ULift.ext _ _ h)))
    (fun b c hbc => hn b.down c.down (fun h => hbc (ULift.ext _ _ h)))
    _ _ _ (hg.cast (add_replicate_eq (sameLabel hi))) (by rw [KLRMod.epsI_cast]; exact hl)).1

private theorem copies_nontrivial {J V : Type*} [Nonempty J] :
    Nontrivial (J → V) ↔ Nontrivial V := by
  constructor
  · intro h
    by_contra! hs
    exact not_subsingleton (J → V) inferInstance
  · intro h
    infer_instance

private theorem cancelCopies {J L X Y : Type*} [Fintype J] [Fintype L]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : (J → X) ≃ₗ[k] (L → Y)) (h : Fintype.card J = Fintype.card L)
    (hp : 0 < Fintype.card J) (u : Y ≃ₗ[k] k) : Module.finrank k X = 1 := by
  have := Fintype.card_pos_iff.mp hp
  have := LinearEquiv.finiteDimensional u.symm
  have := LinearEquiv.finiteDimensional e.symm
  have : Module.Finite k X := Module.Finite.of_surjective
    (LinearMap.proj (R := k) (φ := fun _ : J => X) (Classical.arbitrary J)) fun x => ⟨fun _ => x, rfl⟩
  have he := e.finrank_eq
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, smul_eq_mul, smul_eq_mul, ← h, u.finrank_eq,
    Module.finrank_self] at he
  exact Nat.eq_of_mul_eq_mul_left hp he

include hQ hlead hQlin in
private theorem schur :
    Nonempty ((lifted D →ₗ[KLRAlgebra k (liftQ Q) (up β)] lifted D) ≃ₗ[k] k) := by
  have := pull_finite hlead D
  have := IsSimpleModule.nontrivial (KLRAlgebra k (liftQ Q) (up β)) (lifted D)
  obtain ⟨P, hp, hn⟩ := factors hQ hQlin
  let f : k →ₗ[k] (lifted D →ₗ[KLRAlgebra k (liftQ Q) (up β)] lifted D) :=
    LinearMap.toSpanSingleton k _ LinearMap.id
  refine ⟨(LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
  · intro c d h
    obtain ⟨x, hx⟩ := exists_ne (0 : lifted D)
    exact (smul_left_injective k hx) (LinearMap.congr_fun h x)
  · intro g
    obtain ⟨c, hc⟩ := exists_eq_smul_of_isSimpleModule (P := liftQ P)
      (fun b c hbc => hp b.down c.down (fun h => hbc (ULift.ext _ _ h)))
      (fun b c hbc => hn b.down c.down (fun h => hbc (ULift.ext _ _ h)))
      (lifted_nil hQlin _ D) g
    exact ⟨c, LinearMap.ext fun d => (hc d).symm⟩

/-- Divided induction of a single block, extended by zero, in thm:crystal. -/
abbrev power (i : I) (r : ℕ) (D : ModuleCat.{v} (B β)) : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ) :=
  (dividedF.{0,v,0,0} Q (cyc k κ) RD (wt κ) i r).obj (P₀ D 0)

omit [IsSimpleModule (B β) D] [IsSimpleModule (B (β + ν)) S] in
private theorem tailEquiv (r : ℕ) (hr : ν = Multiset.replicate r i) :
    Nonempty ((P₀ D 0 ⟶ restrictPow RD (wt κ) i S r) ≃ₗ[k] TailHom D S) := by
  subst ν
  obtain ⟨e⟩ := restrictPow_equiv S i r (block β) (add_comm _ _)
  exact ⟨(evalHom (.inl (placed_support 0 D))).trans
    ((Linear.homCongr k (eqToIso (restrictPow_zero_self (block β) D)) (Iso.refl _)).trans
      ((inflateHom D _).trans (post e)))⟩

omit [IsSimpleModule (B β) D] in
private theorem adjNonzero {γ : Multiset I} (T : ModuleCat.{v} (B γ)) (i : I) (r : ℕ) :
    Nontrivial (power i r D ⟶ P₀ T 0) ↔ Nontrivial (P₀ D 0 ⟶ restrictPow RD (wt κ) i T r) := by
  obtain ⟨J, fj, hc, ⟨e⟩⟩ := factorialHom i r (P₀ D 0) (P₀ T 0)
  have : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ r.factorial_pos)
  exact copies_nontrivial.symm.trans e.toEquiv.nontrivial_congr

include hQ hlead hQlin in
/-- Divided branching for thm:crystal(3), by KL I (arXiv:0803.4121v2),
Lemmas 3.13–3.14 and Corollary 3.19. The two factorials are cancelled in ℕ. -/
theorem dividedHom (r : ℕ) (hr : ν = Multiset.replicate r i) :
    (Nontrivial (power i r D ⟶ P₀ S 0) ↔
      Nonempty ((crystalIter hi S).carrier ≃ₗ[KLRAlgebra k (liftQ Q) (up β)] lifted D)) ∧
    (Nontrivial (power i r D ⟶ P₀ S 0) → Module.finrank k (power i r D ⟶ P₀ S 0) = 1) := by
  obtain ⟨t⟩ := tailEquiv S D r hr
  have nz := (adjNonzero D S i r).trans t.toEquiv.nontrivial_congr
  have le (h : Nontrivial (TailHom D S)) : ν.card ≤ epsI Q (β + ν) i (Inflated S) := by
    obtain ⟨f, hf⟩ := exists_ne (0 : TailHom D S)
    exact le_of_not_gt fun lt => hf (hom_zero hlead hi S D lt f)
  have good := pull_finite hlead S
  have g : (KLRMod.of (Q := liftQ Q) (ν := up β + up ν) (Lifted (addUp β ν) S)).Good :=
    ⟨inferInstance, inferInstance, lifted_nil hQlin _ S⟩
  have pos : Nonempty (Fin (up.{v} ν).card.factorial) := ⟨⟨0, Nat.factorial_pos _⟩⟩
  have iff : Nontrivial (TailHom D S) ↔
      Nonempty ((crystalIter hi S).carrier ≃ₗ[KLRAlgebra k (liftQ Q) (up β)] lifted D) := by
    constructor
    · intro h
      obtain ⟨hg, ⟨u⟩⟩ := iterSpec hQ hlead hQlin hi S D (le h)
      have := hg.simple
      have := copies_nontrivial.mp (u.toEquiv.nontrivial_congr.mp h)
      obtain ⟨f, hf⟩ := exists_ne
        (0 : lifted D →ₗ[KLRAlgebra k (liftQ Q) (up β)] (crystalIter hi S).carrier)
      exact ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).symm⟩
    · rintro ⟨e⟩
      have hn := IsSimpleModule.nontrivial (KLRAlgebra k (liftQ Q) (up β)) (lifted D)
      obtain ⟨P, hp, hne⟩ := factors hQ hQlin
      have hle := (KLRMod.nontrivial_eIter_iff (P := liftQ P) (i := ULift.up i)
        (fun b c hbc => hp b.down c.down (fun h => hbc (ULift.ext _ _ h)))
        (fun b c hbc => hne b.down c.down (fun h => hbc (ULift.ext _ _ h)))
        (g.cast (add_replicate_eq (sameLabel hi)))).mp (e.toEquiv.nontrivial_congr.mpr hn)
      rw [KLRMod.epsI_cast, lifted_eps, Multiset.card_map] at hle
      obtain ⟨-, ⟨u⟩⟩ := iterSpec hQ hlead hQlin hi S D hle
      obtain ⟨d, hd⟩ := exists_ne (0 : lifted D)
      exact u.toEquiv.nontrivial_congr.mpr (copies_nontrivial.mpr
        ⟨e.symm.toLinearMap, 0, fun he => hd (e.symm.map_eq_zero_iff.mp (LinearMap.congr_fun he d))⟩)
  refine ⟨nz.trans iff, fun h => ?_⟩
  obtain ⟨e⟩ := iff.mp (nz.mp h)
  obtain ⟨-, ⟨u⟩⟩ := iterSpec hQ hlead hQlin hi S D (le (nz.mp h))
  obtain ⟨J, fj, hc, ⟨w⟩⟩ := factorialHom i r (P₀ D 0) (P₀ S 0)
  obtain ⟨s⟩ := schur hQ hlead hQlin D
  exact cancelCopies ((w.trans t).trans u) (by simp [hc, up, hr])
    (by rw [hc]; exact Nat.factorial_pos _) ((post e).trans s)

section Chains
variable {γ : Multiset (Fin (n + 3))}

private def fromPlaced (N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) :
    (P₀ D 0 ⟶ N) ≃ₗ[k] (D ⟶ atBlock N β) :=
  (evalHom (.inl (placed_support 0 D))).trans
    (Linear.homCongr k (eqToIso (restrictPow_zero_self (block β) D)) (Iso.refl _))

private def toPlaced (N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) :
    (N ⟶ P₀ D 0) ≃ₗ[k] (atBlock N β ⟶ D) :=
  (evalHom (.inr (placed_support 0 D))).trans
    (Linear.homCongr k (Iso.refl _) (eqToIso (restrictPow_zero_self (block β) D)))

include hlead in
private theorem artinian (β : Multiset I) : IsArtinianRing (B β) := by
  have : Module.Finite k (B β) := CycKLR.module_finite (by
    intro j l hj
    obtain ⟨c, hc, he⟩ := hlead j l hj
    rw [he]
    exact hc.map Polynomial.C) (fun _ => Polynomial.monic_X_pow _)
  exact IsArtinianRing.of_finite k _

include hlead in
private theorem simpleSub (M : ModuleCat.{v} (B β)) [Nontrivial M] :
    ∃ U : ModuleCat.{v} (B β), IsSimpleModule (B β) U ∧ Nontrivial (U ⟶ M) := by
  have := artinian (κ := κ) hlead β
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let N := Submodule.span (B β) {m}
  have := isArtinian_span_of_finite (B β) (M := M) (Set.finite_singleton m)
  have : Nontrivial N := ⟨⟨⟨m, Submodule.subset_span (Set.mem_singleton m)⟩, 0,
    fun e => hm (congrArg Subtype.val e)⟩⟩
  obtain ⟨U, hu, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule (B β) N)).resolve_left top_ne_bot
  have hs := isSimpleModule_iff_isAtom.mpr hu
  have := IsSimpleModule.nontrivial (B β) U
  obtain ⟨u, h⟩ := exists_ne (0 : U)
  exact ⟨ModuleCat.of _ U, hs, ⟨ModuleCat.ofHom (N.subtype.comp U.subtype), 0,
    fun e => h (Subtype.ext (Subtype.ext (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) u)))⟩⟩

include hlead in
private theorem predecessor (T : ModuleCat.{v} (B γ)) [IsSimpleModule (B γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i) (hle : r ≤ epsI Q γ i (Inflated T)) :
    ∃ U : ModuleCat.{v} (B β), IsSimpleModule (B β) U ∧ Nontrivial (power i r U ⟶ P₀ T 0) := by
  subst γ
  have := IsSimpleModule.nontrivial (B (β + Multiset.replicate r i)) T
  obtain ⟨e⟩ := restrictPow_equiv T i r (block β) (add_comm _ _)
  have ht : ∀ j ∈ Multiset.replicate r i, j = i := fun _ h => Multiset.eq_of_mem_replicate h
  have hn : Nontrivial (atBlock (restrictPow RD (wt κ) i T r) β) :=
    e.toEquiv.nontrivial_congr.mpr ((nontrivial_resSub_iff ht).mpr (by
      rw [Multiset.card_replicate]; exact hle))
  obtain ⟨U, hu, hf⟩ := simpleSub hlead (atBlock (restrictPow RD (wt κ) i T r) β)
  exact ⟨U, hu, (adjNonzero U T i r).mpr ((fromPlaced U _).toEquiv.nontrivial_congr.mpr hf)⟩

private theorem monoPlaced {N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)}
    (f : P₀ D 0 ⟶ N) (hf : f ≠ 0) : Mono f := by
  constructor
  intro Z u w e
  funext x b
  by_cases h : β = b.val
  · subst β
    obtain ⟨b, rfl⟩ := b
    have hs := IsSimpleModule.congr (eqToIso (restrictPow_zero_self (block b) D)).toLinearEquiv
    have ne : (f _ (block b)).hom ≠ 0 := by
      intro hz
      exact hf ((evalHom (N := N) (.inl (placed_support 0 D))).injective (ModuleCat.hom_ext hz))
    have : Mono (f _ (block b)) := (ModuleCat.mono_iff_injective _).mpr (LinearMap.injective_of_ne_zero ne)
    exact (cancel_mono (f _ (block b))).mp (congrFun (congrFun e _) (block b))
  · exact (placed_support 0 D x b (Ne.symm h)).eq_of_tgt _ _

omit [IsSimpleModule (B β) D] in
private theorem joinSteps (T : ModuleCat.{v} (B γ)) {r : ℕ} [IsSimpleModule (B γ) T]
    {δ : Multiset I} (V : ModuleCat.{v} (B δ))
    (h : Nontrivial (power i r D ⟶ P₀ T 0))
    (ht : Nontrivial (power i 1 T ⟶ P₀ V 0)) :
    Nontrivial (power i (r+1) D ⟶ P₀ V 0) := by
  have := (adjNonzero T V i 1).mp ht
  obtain ⟨g, hg⟩ := exists_ne (0 : P₀ T 0 ⟶ restrictPow RD (wt κ) i V 1)
  have := monoPlaced T g hg
  obtain ⟨f, hf⟩ := exists_ne (0 : power i r D ⟶ P₀ T 0)
  have hn : Nontrivial (power i r D ⟶ restrictPow RD (wt κ) i V 1) :=
    ⟨f ≫ g, 0, fun e => hf ((cancel_mono g).mp (e.trans zero_comp.symm))⟩
  obtain ⟨J, fj, hc, ⟨u⟩⟩ := factorialHom i r (P₀ D 0) (restrictPow RD (wt κ) i V 1)
  have : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ r.factorial_pos)
  exact (adjNonzero D V i (r+1)).mpr (u.toEquiv.nontrivial_congr.mp (copies_nontrivial.mpr hn))

omit [IsSimpleModule (B β) D] in
private theorem descend {U : ModuleCat.{v} (B β)}
    (e : lifted D ≃ₗ[KLRAlgebra k (liftQ Q) (up β)] lifted U) : Nonempty (D ≅ U) := by
  let f : D →ₗ[B β] U :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun b d => by
        obtain ⟨r, rfl⟩ := CycKLR.mk_surjective b
        let u := relabelEquiv (labels Q (γ := up.{v} β) rfl)
        have h := map_smul e (u r) (show lifted D from d)
        change e (u.symm (u r) • (show Inflated D from d)) =
          u.symm (u r) • (show Inflated U from e d) at h
        rw [u.symm_apply_apply] at h
        exact h }
  exact ⟨(LinearEquiv.ofBijective f e.bijective).toModuleIso⟩

include hQ hlead hQlin in
private theorem sameSource (T : ModuleCat.{v} (B γ)) [IsSimpleModule (B γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i)
    {U : ModuleCat.{v} (B β)} [IsSimpleModule (B β) U]
    (h : Nontrivial (power i r D ⟶ P₀ T 0))
    (hu : Nontrivial (power i r U ⟶ P₀ T 0)) : Nonempty (D ≅ U) := by
  subst γ
  have ht : ∀ j ∈ Multiset.replicate r i, j = i := fun _ h => Multiset.eq_of_mem_replicate h
  obtain ⟨e⟩ := (dividedHom hQ hlead hQlin ht T D r rfl).1.mp h
  obtain ⟨f⟩ := (dividedHom hQ hlead hQlin ht T U r rfl).1.mp hu
  exact descend D (e.symm.trans f)

include hQ hlead hQlin in
private theorem oneStep (V : ModuleCat.{v} (B (β + {i}))) [IsSimpleModule (B (β + {i})) V]
    (h : Nontrivial (power i 1 D ⟶ P₀ V 0)) :
    Nonempty (CrystalF Q β (KLRMod.mem_singleton_eq i) (Inflated D) ≃ₗ[KLRAlgebra k Q (β + {i})]
      Inflated V) ∧ epsI Q β i (Inflated D) + 1 = epsI Q (β + {i}) i (Inflated V) := by
  obtain ⟨e⟩ := tailEquiv (i := i) V D 1 (by simp)
  have hn := (nontrivial_iff_exists_ne (0 : TailHom D V)).mp
    (e.toEquiv.nontrivial_congr.mp ((adjNonzero D V i 1).mp h))
  have b := branching hQ hlead hQlin (KLRMod.mem_singleton_eq i) V D (Multiset.card_singleton i)
  obtain ⟨u⟩ := b.2.1.mp hn
  have := pull_finite hlead D
  obtain ⟨P, hp, hn⟩ := factors hQ hQlin
  refine ⟨⟨u⟩, ?_⟩
  rw [← epsI_congr u, epsI_crystalF (KLRMod.mem_singleton_eq i) hp hn (pull_nil hQlin D),
    Multiset.card_singleton]

include hlead in
private theorem epsBound (T : ModuleCat.{v} (B γ)) [IsSimpleModule (B γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i) (h : Nontrivial (power i r D ⟶ P₀ T 0)) :
    r ≤ epsI Q γ i (Inflated T) := by
  subst γ
  obtain ⟨e⟩ := tailEquiv (i := i) T D r rfl
  have := e.toEquiv.nontrivial_congr.mp ((adjNonzero D T i r).mp h)
  obtain ⟨f, hf⟩ := exists_ne (0 : TailHom D T)
  exact le_of_not_gt fun lt => hf (hom_zero hlead (fun _ h => Multiset.eq_of_mem_replicate h)
    T D (by rw [Multiset.card_replicate]; exact lt) f)

-- Choose both predecessors as submodules of cyclotomic restrictions.
-- Uniqueness of the source at r+1 identifies the second predecessor with D.
include hQ hlead hQlin in
private theorem splitStep (T : ModuleCat.{v} (B γ)) [IsSimpleModule (B γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate (r+1) i) (h : Nontrivial (power i (r+1) D ⟶ P₀ T 0)) :
    ∃ U : ModuleCat.{v} (B (β + Multiset.replicate r i)),
      IsSimpleModule (B (β + Multiset.replicate r i)) U ∧
      Nontrivial (power i r D ⟶ P₀ U 0) ∧ Nontrivial (power i 1 U ⟶ P₀ T 0) := by
  have hl := epsBound hlead D T (r+1) eq h
  have hs := eq.trans (KLRMod.succ_eq i β r).symm
  clear eq
  subst γ
  obtain ⟨U, hu, hn⟩ := predecessor hlead T 1
    (β := β + Multiset.replicate r i) (i := i) (by simp) (by omega)
  have hε := (oneStep hQ hlead hQlin U T hn).2
  obtain ⟨W, hw, hw'⟩ := predecessor hlead U r (i := i) rfl (by omega)
  obtain ⟨e⟩ := sameSource hQ hlead hQlin D T (r+1) (KLRMod.succ_eq i β r) h
    (joinSteps W U T hw' hn)
  exact ⟨U, hu, (Linear.homCongr k ((dividedF Q (cyc k κ) RD (wt κ) i r).mapIso
    (restrictPowIso 0 e 0)) (Iso.refl (P₀ U 0))).toEquiv.nontrivial_congr.mpr hw', hn⟩

omit [IsSimpleModule (B β) D] in
private theorem descendInflated {U : ModuleCat.{v} (B β)}
    (e : Inflated D ≃ₗ[KLRAlgebra k Q β] Inflated U) : Nonempty (D ≅ U) := by
  let f := (inflateHom D U).symm e.toLinearMap
  exact ⟨(LinearEquiv.ofBijective f.hom e.bijective).toModuleIso⟩

private theorem zeroStep (U : ModuleCat.{v} (B β)) [IsSimpleModule (B β) U]
    (h : Nontrivial (power i 0 D ⟶ P₀ U 0)) : Nonempty (D ≅ U) := by
  have := ((fromPlaced D (P₀ U 0)).trans (Linear.homCongr k (Iso.refl D)
    (eqToIso (restrictPow_zero_self (block β) U)))).toEquiv.nontrivial_congr.mp
      ((adjNonzero D U i 0).mp h)
  obtain ⟨f, hf⟩ := exists_ne (0 : D ⟶ U)
  exact ⟨(LinearEquiv.ofBijective f.hom
    (LinearMap.bijective_of_ne_zero (fun e => hf (ModuleCat.hom_ext e)))).toModuleIso⟩

include hQ hlead hQlin in
private theorem uniqueTarget (T : ModuleCat.{v} (B γ)) (r : ℕ) (eq : γ = β + Multiset.replicate r i)
    [IsSimpleModule (B γ) T] (V : ModuleCat.{v} (B γ)) [IsSimpleModule (B γ) V]
    (ht : Nontrivial (power i r D ⟶ P₀ T 0)) (hv : Nontrivial (power i r D ⟶ P₀ V 0)) :
    Nonempty (T ≅ V) := by
  induction r generalizing γ with
  | zero =>
    simp at eq
    subst γ
    exact ⟨(zeroStep D T ht).some.symm ≪≫ (zeroStep D V hv).some⟩
  | succ r ih =>
    have hs := eq.trans (KLRMod.succ_eq i β r).symm
    clear eq
    subst γ
    obtain ⟨U, hu, h₁, h₂⟩ := splitStep hQ hlead hQlin D T r (KLRMod.succ_eq i β r) ht
    obtain ⟨W, hw, h₃, h₄⟩ := splitStep hQ hlead hQlin D V r (KLRMod.succ_eq i β r) hv
    obtain ⟨e⟩ := ih U rfl W h₁ h₃
    have h₅ : Nontrivial (power i 1 U ⟶ P₀ V 0) :=
      (Linear.homCongr k ((dividedF Q (cyc k κ) RD (wt κ) i 1).mapIso
        (restrictPowIso 0 e 0)) (Iso.refl (P₀ V 0))).toEquiv.nontrivial_congr.mpr h₄
    obtain ⟨a₁⟩ := (oneStep hQ hlead hQlin U T h₂).1
    obtain ⟨a₂⟩ := (oneStep hQ hlead hQlin U V h₅).1
    exact descendInflated T (a₁.symm.trans a₂)

end Chains

private theorem headZero {R : Type v} [Ring R] {M : ModuleCat.{v} R} (h : IsZero M) :
    IsZero (head M) := by
  have := ModuleCat.isZero_iff_subsingleton.mp h
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (M ⧸ Module.jacobson R M)
  infer_instance

private theorem familyZero {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (h : IsZero M) :
    IsZero (familyHead M) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  funext x b
  exact (IsZero.iff_id_eq_zero _).mp (headZero (M := M x b) ((IsZero.iff_id_eq_zero _).mpr
    (congrFun (congrFun ((IsZero.iff_id_eq_zero _).mp h) x) b)))

omit [IsSimpleModule (B β) D] in
private theorem powerSupport (i : I) (r : ℕ) :
    Supported (Q := Q) (power i r D) (β + Multiset.replicate r i) := by
  rw [add_comm]
  exact dividedF_support i r (placed_support 0 D)

omit [IsSimpleModule (B β) D] in
include hlead in
private theorem quotientOfPower (i : I) (r : ℕ) (h : ¬ IsZero (power i r D)) :
    ∃ T : ModuleCat.{v} (B (β + Multiset.replicate r i)),
      IsSimpleModule (B (β + Multiset.replicate r i)) T ∧ Nontrivial (power i r D ⟶ P₀ T 0) := by
  let γ := β + Multiset.replicate r i
  have := artinian (κ := κ) hlead γ
  have hn : ¬ IsZero (atBlock (Q := Q) (power i r D) γ) := by
    intro hz
    apply h
    apply (IsZero.iff_id_eq_zero _).mpr
    exact (evalHom (N := power i r D) (.inl (powerSupport D i r))).injective (hz.eq_of_src _ _)
  obtain ⟨T, ht, hf⟩ := simpleQuotient _ hn
  exact ⟨T, ht, (toPlaced T _).toEquiv.nontrivial_congr.mpr hf⟩

variable {γ : Multiset (Fin (n + 3))}
include hQ hlead hQlin in
/-- A simple quotient of divided induction identifies the whole head in
thm:crystal(3), by KL I (arXiv:0803.4121v2), Lemmas 3.14–3.15. -/
theorem headAt (T : ModuleCat.{v} (B γ)) [IsSimpleModule (B γ) T] (r : ℕ)
    (eq : γ = β + Multiset.replicate r i) (h : Nontrivial (power i r D ⟶ P₀ T 0)) :
    Nonempty (familyHead (Q := Q) (power i r D) ≅ P₀ T 0) := by
  have dim : Module.finrank k (power i r D ⟶ P₀ T 0) = 1 := by
    subst γ
    exact (dividedHom hQ hlead hQlin (fun _ h => Multiset.eq_of_mem_replicate h) T D r rfl).2 h
  let e := toPlaced T (power i r D)
  have := e.toEquiv.nontrivial_congr.mp h
  obtain ⟨f, hf⟩ := exists_ne (0 : atBlock (power i r D) γ ⟶ T)
  have ht : Nonempty (head (atBlock (power i r D) γ) ≅ T) := by
    refine headOfUnique f hf (fun U hu hn => uniqueTarget hQ hlead hQlin D U r eq T
      ((toPlaced U _).toEquiv.nontrivial_congr.mpr hn) h) ?_
    intro g
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (e.finrank_eq.symm.trans dim) hf g
    intro m hm
    change f.hom m = 0 at hm
    change (algebraMap k (B γ) c) • f.hom m = 0
    rw [hm, smul_zero]
  refine ⟨Pi.isoMk fun x => Pi.isoMk fun b => ?_⟩
  by_cases hb : b.val = γ
  · subst hb
    obtain ⟨b, rfl⟩ := b
    exact ht.some ≪≫ eqToIso (restrictPow_zero_self (block b) T).symm
  · exact (headZero (powerSupport D i r x b (by rwa [← eq]))).iso (placed_support 0 T x b hb)

include hQ hlead hQlin in
/-- The nonzero case of the simple-head assertion in thm:crystal(3)
(Brundan–Davidson, arXiv:1603.08938v2, Theorem 4.31). -/
theorem simpleHead (i : I) (r : ℕ) (h : ¬ IsZero (power i r D)) :
    represented (Q := Q) (familyHead (power i r D)) (fun γ V => IsSimpleModule (B γ) V) := by
  obtain ⟨T, ht, hn⟩ := quotientOfPower hlead D i r h
  exact ⟨_, T, headAt hQ hlead hQlin D T r rfl hn, ht⟩

include hQ hlead hQlin in
private theorem nextHead (i : I) (r : ℕ) :
    Nonempty (familyHead (power i (r+1) D) ≅ fTilde i (familyHead (power i r D))) := by
  by_cases h : IsZero (power i (r+1) D)
  · refine ⟨(familyZero h).iso ?_⟩
    by_cases hz : IsZero (power i r D)
    · exact familyZero ((induction Q (cyc k κ) RD (wt κ) i).map_isZero (familyZero hz))
    obtain ⟨T, ht, hn⟩ := quotientOfPower hlead D i r hz
    obtain ⟨e⟩ := headAt hQ hlead hQlin D T r rfl hn
    obtain ⟨u⟩ := h3_one i (P₀ T 0)
    have h₁ : IsZero (power i 1 T) := by
      by_contra he
      obtain ⟨V, hv, hm⟩ := quotientOfPower hlead T i 1 he
      have := joinSteps D T V hn hm
      obtain ⟨f, hf⟩ := exists_ne (0 : power i (r+1) D ⟶ P₀ V 0)
      exact hf (h.eq_of_src _ _)
    exact (familyZero h₁).of_iso (fTildeIso i e ≪≫ u.symm)
  · obtain ⟨V, hv, hm⟩ := quotientOfPower hlead D i (r+1) h
    obtain ⟨T, ht, hn, hk⟩ := splitStep hQ hlead hQlin D V r rfl hm
    obtain ⟨e⟩ := headAt hQ hlead hQlin D T r rfl hn
    obtain ⟨w⟩ := headAt hQ hlead hQlin D V (r+1) rfl hm
    obtain ⟨v⟩ := headAt hQ hlead hQlin T V 1 (by
      rw [Multiset.replicate_one]; exact (KLRMod.succ_eq i β r).symm) hk
    obtain ⟨u⟩ := h3_one i (P₀ T 0)
    exact ⟨w ≪≫ v.symm ≪≫ u ≪≫ (fTildeIso i e).symm⟩

include hQ hlead hQlin in
/-- H3, paper thm:crystal(3), including powers beyond the string
(Brundan–Davidson, arXiv:1603.08938v2, Theorem 4.31). -/
theorem _root_.KleshchevMartin.h3_of :
    ∀ (j : I) (β : Multiset I) (D : ModuleCat.{v} (B β)), IsSimpleModule (B β) D →
    ∀ r : ℕ, let M := restrictPow RD (wt κ) j D 0
    Nonempty (familyHead ((dividedF Q (cyc k κ) RD (wt κ) j r).obj M) ≅ (fTilde j)^[r] M) := by
  intro j β D hs r
  change Nonempty (familyHead (power j r D) ≅ (fTilde j)^[r] (P₀ D 0))
  induction r with
  | zero =>
    apply headAt hQ hlead hQlin D D 0 (i := j) (by simp)
    apply (adjNonzero D D j 0).mpr
    have := IsSimpleModule.nontrivial (B β) D
    obtain ⟨d, hd⟩ := exists_ne (0 : D)
    apply ((fromPlaced D (P₀ D 0)).trans (Linear.homCongr k (Iso.refl D)
      (eqToIso (restrictPow_zero_self (block β) D)))).toEquiv.nontrivial_congr.mpr
    exact ⟨𝟙 D, 0, fun e => hd (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) d)⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(nextHead hQ hlead hQlin D j r).some ≪≫ fTildeIso j ih.some⟩

omit [IsSimpleModule (B β) D] in
include hlead in
private theorem quotientAt (i : I) (r : ℕ) (eq : γ = β + Multiset.replicate r i)
    (h : ¬ IsZero (power i r D)) :
    ∃ V : ModuleCat.{v} (B γ), IsSimpleModule (B γ) V ∧ Nontrivial (power i r D ⟶ P₀ V 0) := by
  subst γ
  exact quotientOfPower hlead D i r h

include hQ hlead hQlin in
/-- Comparison for eq:stembridge. When nonzero, cyclotomic lowering is
KL I (arXiv:0803.4121v2), Lemma 3.15, on the inflated module. -/
theorem fTilde_crystalF (j : I) (h : ¬ IsZero (fTilde j (P₀ D 0))) :
    ∃ V : ModuleCat.{v} (B (β + {j})), IsSimpleModule (B (β + {j})) V ∧
      Nonempty (fTilde j (P₀ D 0) ≅ P₀ V 0) ∧
      Nonempty (CrystalF Q β (KLRMod.mem_singleton_eq j) (Inflated D) ≃ₗ[KLRAlgebra k Q (β + {j})]
        Inflated V) := by
  obtain ⟨e⟩ := h3_one j (P₀ D 0)
  have hn : ¬ IsZero (power j 1 D) := fun z => h ((familyZero z).of_iso e.symm)
  obtain ⟨V, hv, hm⟩ := quotientAt hlead D j 1 (γ := β + {j})
    (by rw [Multiset.replicate_one]) hn
  obtain ⟨u⟩ := headAt hQ hlead hQlin D V 1 rfl hm
  exact ⟨V, hv, ⟨e.symm ≪≫ u⟩, (oneStep hQ hlead hQlin D V hm).1⟩

include hQ hlead hQlin in
/-- First conjunct of H2, paper prop:splitting (Brundan–Davidson,
arXiv:1603.08938v2, Theorem 4.31), given the nonvanishing of the divided powers up to φ. -/
theorem h2_head_of (nonvanishing : ∀ (i : I) (β : Multiset I) (U : ModuleCat.{v} (B β)),
    IsSimpleModule (B β) U → eps RD (wt κ) i U = 0 → ∀ m : ℕ, (m : ℤ) ≤ phi RD (wt κ) i U →
      ¬ IsZero ((dividedF Q (cyc k κ) RD (wt κ) i m).obj (restrictPow RD (wt κ) i U 0))) :
    ∀ (i : I) (β : Multiset I) (U : ModuleCat.{v} (B β)), IsSimpleModule (B β) U →
    eps RD (wt κ) i U = 0 → ∀ m : ℕ, (m : ℤ) ≤ phi RD (wt κ) i U →
    let P := (dividedF Q (cyc k κ) RD (wt κ) i m).obj (restrictPow RD (wt κ) i U 0)
    represented (familyHead P) (fun γ V => IsSimpleModule (B γ) V) := by
  intro i β U hs he m hm
  exact simpleHead hQ hlead hQlin U i m (nonvanishing i β U hs he m hm)

end
end KleshchevMartin.HHeads
