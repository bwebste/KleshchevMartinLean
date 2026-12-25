/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.SplittingSupport
import Categorification.Sl2Categorification.TopDividedPowerSimple
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Block Hom spaces and simple quotients for thm:crystal -/

open CategoryTheory Limits Categorification KLR CyclotomicAction Sl2
open KleshchevMartin.DividedPowers KleshchevMartin.Crystal

namespace KleshchevMartin.HHeads
noncomputable section
open AffineA (RD wt cyc)
universe v

section Algebra
variable {R : Type v} [Ring R]

/-- A nonzero module over an Artinian block has a simple quotient, even
before imposing finite generation in thm:crystal. -/
theorem simpleQuotient [IsArtinianRing R] (M : ModuleCat.{v} R) (h : ¬ IsZero M) :
    ∃ S : ModuleCat.{v} R, IsSimpleModule R S ∧ Nontrivial (M ⟶ S) := by
  have aux (X : Type v) [AddCommGroup X] [Module R X] :
      Nontrivial X → ∃ S : ModuleCat.{v} R, IsSimpleModule R S ∧
        ∃ f : X →ₗ[R] S, Function.Surjective f := by
    refine IsSemiprimaryRing.induction R R X (P := fun Y => Nontrivial Y →
      ∃ S : ModuleCat.{v} R, IsSimpleModule R S ∧ ∃ f : Y →ₗ[R] S, Function.Surjective f)
      (fun Y _ _ _ _ _ _ hy => ?_) (fun Y _ _ _ _ hs hq hy => ?_)
    · obtain ⟨U, hu⟩ := IsCoatomic.exists_coatom (α := Submodule R Y)
      exact ⟨ModuleCat.of R (Y ⧸ U), isSimpleModule_iff_isCoatom.mpr hu, U.mkQ, U.mkQ_surjective⟩
    · let N : Submodule R Y := Ring.jacobson R • ⊤
      by_cases e : N = ⊤
      · let u := (LinearEquiv.ofEq N ⊤ e).trans Submodule.topEquiv
        obtain ⟨S, hS, f, hf⟩ := hs (u.toEquiv.nontrivial_congr.mpr hy)
        exact ⟨S, hS, f.comp u.symm.toLinearMap, hf.comp u.symm.surjective⟩
      · obtain ⟨S, hS, f, hf⟩ := hq (Submodule.Quotient.nontrivial_iff.mpr e)
        exact ⟨S, hS, f.comp N.mkQ, hf.comp N.mkQ_surjective⟩
  obtain ⟨S, hS, f, hf⟩ := aux M (not_subsingleton_iff_nontrivial.mp
    (fun e => h (ModuleCat.isZero_iff_subsingleton.mpr e)))
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨m, rfl⟩ := hf s
  exact ⟨S, hS, ⟨ModuleCat.ofHom f, 0, fun e => hs (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom e) m)⟩⟩

/-- The simple quotient is the head when all simple quotients agree and
the maps to it are proportional (thm:crystal). -/
theorem headOfUnique {M S : ModuleCat.{v} R} [IsSimpleModule R S]
    (f : M ⟶ S) (hf : f ≠ 0)
    (unique : ∀ T : ModuleCat.{v} R, IsSimpleModule R T → Nontrivial (M ⟶ T) → Nonempty (T ≅ S))
    (ker : ∀ g : M ⟶ S, LinearMap.ker f.hom ≤ LinearMap.ker g.hom) :
    Nonempty (head M ≅ S) := by
  have he : Module.jacobson R M = LinearMap.ker f.hom := by
    refine le_antisymm (IsSemisimpleModule.jacobson_le_ker R R M S f.hom) (le_sInf ?_)
    intro U hu
    let T := ModuleCat.of R (M ⧸ U)
    have ht : IsSimpleModule R T := isSimpleModule_iff_isCoatom.mpr hu
    have := IsSimpleModule.nontrivial R T
    have hn : ModuleCat.ofHom U.mkQ ≠ 0 := by
      intro h
      obtain ⟨t, hne⟩ := exists_ne (0 : T)
      obtain ⟨m, rfl⟩ := U.mkQ_surjective t
      exact hne (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) m)
    obtain ⟨e⟩ := unique T ht ⟨_, _, hn⟩
    intro m hm
    have hz := ker (ModuleCat.ofHom U.mkQ ≫ e.hom) hm
    exact (Submodule.Quotient.mk_eq_zero U).mp (e.toLinearEquiv.map_eq_zero_iff.mp hz)
  have hn : f.hom ≠ 0 := fun e => hf (ModuleCat.hom_ext e)
  exact ⟨(Submodule.quotEquivOfEq _ _ he).toModuleIso ≪≫
    (f.hom.quotKerEquivOfSurjective (LinearMap.surjective_of_ne_zero hn)).toModuleIso⟩

end Algebra

variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))}

/-- The block indexed by `β` in the weight space of `blockWeight RD Λ β`. -/
abbrev block (β : Multiset I) : WeightBlocks RD (wt κ) (blockWeight RD (wt κ) β) := ⟨β, rfl⟩

/-- The component of the module family `M` at the block indexed by `β`. -/
abbrev atBlock (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (β : Multiset I) : ModuleCat.{v} (B β) :=
  M (blockWeight RD (wt κ) β) (block β)

/-- `M` vanishes on every block other than `β`. -/
def Supported (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (β : Multiset I) : Prop :=
  ∀ x (b : WeightBlocks RD (wt κ) x), b.val ≠ β → IsZero (M x b)

/-- Evaluation on a single block computes Hom if either side is supported
there (thm:crystal). -/
def evalHom {M N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (h : Supported M β ∨ Supported N β) :
    (M ⟶ N) ≃ₗ[k] (atBlock M β ⟶ atBlock N β) := by
  classical
  let L : (M ⟶ N) →ₗ[k] (atBlock M β ⟶ atBlock N β) :=
    { toFun := fun f => f _ (block β)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro f g e
    funext x b
    by_cases t : b.val = β
    · subst β
      obtain ⟨b, rfl⟩ := b
      exact e
    · cases h with
      | inl h => exact (h x b t).eq_of_src _ _
      | inr h => exact (h x b t).eq_of_tgt _ _
  · intro f
    let g : M ⟶ N := fun x b => if e : b.val = β then
        (by subst β; obtain ⟨b, rfl⟩ := b; exact f)
      else 0
    refine ⟨g, ?_⟩
    change g _ (block β) = f
    simp [g, block]

theorem indLinear (i : I) : (induction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i).Linear k where
  map_smul f c := funext fun x =>
    (globalE.{0,v,0} Q (cyc k κ) RD (wt κ) i (sub_add_cancel x _)).obj.map_smul c (f _)

private def adj {A : Type*} [Category* A] [Preadditive A] [Linear k A]
    {F E : A ⥤ A} [F.Additive] [F.Linear k] (a₀ : F ⊣ E) (X Y : A) :
    (F.obj X ⟶ Y) ≃ₗ[k] (X ⟶ E.obj Y) :=
  LinearEquiv.symm { (a₀.homEquiv X Y).symm with
    map_add' := fun _ _ => by simp [Adjunction.homEquiv_counit]
    map_smul' := fun _ _ => by simp [Adjunction.homEquiv_counit] }

private def ordinary (i : I) (M N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (r : ℕ) :
    ((Epow (induction Q (cyc k κ) RD (wt κ) i) r).obj M ⟶ N) ≃ₗ[k]
      (M ⟶ (restriction Q (cyc k κ) RD (wt κ) i).obj^[r] N) := by
  have := indLinear (κ := κ) (Q := Q) i
  induction r generalizing N with
  | zero => exact LinearEquiv.refl k _
  | succ r ih =>
    exact (adj (k := k) (indRes Q (cyc k κ) RD (wt κ) i) _ N).trans (ih _)

attribute [local instance] Abelian.hasFiniteBiproducts
/-- Ordinary adjunction and the factorial decomposition of induction in
thm:crystal, Chuang–Rouquier (arXiv:math/0407205v2), Lemma 5.13. -/
theorem factorialHom (i : I) (r : ℕ) (M N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J = r.factorial ∧
      Nonempty ((J → ((dividedF Q (cyc k κ) RD (wt κ) i r).obj M ⟶ N)) ≃ₗ[k]
        (M ⟶ (restriction Q (cyc k κ) RD (wt κ) i).obj^[r] N)) := by
  obtain ⟨J, fj, dj, hc, ⟨e⟩⟩ := exists_iso_biproduct_dividedF Q (cyc k κ) RD (wt κ) i r M
  exact ⟨J, fj, hc, ⟨(biproductHomLinearEquiv (J := J) k _ N).symm.trans
    ((Linear.homCongr k e (Iso.refl N)).trans (ordinary i M N r))⟩⟩

end
end KleshchevMartin.HHeads
