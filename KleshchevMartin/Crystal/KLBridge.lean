/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.SelfExtension
import Categorification.KLR.Crystal.Cor312
import Categorification.KLR.ConcatLastStrand

/-! # Right-tail restriction in “Induction, restriction and crystals” (KL I (arXiv:0803.4121v2) §3.2) -/

open CategoryTheory Limits Categorification KLR KLRAlgebra CyclotomicAction InductionAlong
open scoped TensorProduct ZeroObject
open AbsentColour.MixedCrossing (castKLR_castKLR)

namespace KleshchevMartin.HBridge
noncomputable section
open Crystal
open AffineA (RD wt cyc)
universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))}
variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

variable (D : ModuleCat.{v} (CycKLR k Q (cyc k κ) β))

/-- Inflation along the quotient for KL I (arXiv:0803.4121v2) §3.2. -/
def Inflated (M : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)) : Type v := M

instance : AddCommGroup (Inflated D) := inferInstanceAs (AddCommGroup D)
instance : Module k (Inflated D) := Module.restrictScalars k (B β) D
instance : Module (KLRAlgebra k Q β) (Inflated D) :=
  Module.compHom D (CycKLR.mk k Q (cyc k κ) β).toRingHom

theorem pull_smul (r : KLRAlgebra k Q β) (d : Inflated D) :
    r • d = (show D from CycKLR.mk k Q (cyc k κ) β r • (show D from d)) := rfl

instance : IsScalarTower k (KLRAlgebra k Q β) (Inflated D) where
  smul_assoc c r d := by
    let := Module.restrictScalars k (B β) D
    let := IsScalarTower.restrictScalars k (B β) D
    change CycKLR.mk k Q (cyc k κ) β (c • r) • (show D from d) =
      c • (CycKLR.mk k Q (cyc k κ) β r • (show D from d))
    rw [map_smul, smul_assoc]

instance [Nontrivial D] : Nontrivial (Inflated D) := inferInstanceAs (Nontrivial D)

instance [IsSimpleModule (B β) D] : IsSimpleModule (KLRAlgebra k Q β) (Inflated D) := by
  have := IsSimpleModule.nontrivial (B β) D
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
  intro m hm y
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective (B β)
    (show (show D from m) ≠ 0 from hm) (show D from y)
  obtain ⟨r, rfl⟩ := CycKLR.mk_surjective b
  exact ⟨r, hb⟩

include hlead in
/-- Finiteness for simple modules in “Induction, restriction and crystals”. -/
theorem pull_finite [IsSimpleModule (B β) D] : Module.Finite k (Inflated D) := by
  have := IsSimpleModule.nontrivial (B β) D
  let := Module.restrictScalars k (B β) D
  let := IsScalarTower.restrictScalars k (B β) D
  have : Module.Finite k (B β) := CycKLR.module_finite (by
    intro i j hij
    obtain ⟨c, hc, he⟩ := hlead i j hij
    rw [he]
    exact hc.map Polynomial.C) (fun i => Polynomial.monic_X_pow _)
  obtain ⟨v, hv⟩ := exists_ne (0 : D)
  change Module.Finite k D
  exact Module.Finite.of_surjective ((LinearMap.toSpanSingleton (B β) D v).restrictScalars k)
    (IsSimpleModule.toSpanSingleton_surjective (B β) hv)

include hQlin in
/-- Nilpotent dots for KL I (arXiv:0803.4121v2) §3.2 in “Induction, restriction and crystals”. -/
theorem pull_nil (b : Fin β.card) :
    ∃ N : ℕ, ∀ d : Inflated D, (x b : KLRAlgebra k Q β) ^ N • d = 0 := by
  have nil : ∃ N : ℕ, ∀ b, CycKLR.mk k Q (cyc k κ) β (x b) ^ N = 0 := by
    unfold AffineA.cyc
    apply CycKLR.exists_pow_x_eq_zero
    intro i j hij
    obtain ⟨c, hc, he⟩ := hQlin i j hij
    refine ⟨c * (-1) ^ (-RD.pair (RD.iY i) (RD.iX j)).toNat, (-RD.pair (RD.iY i) (RD.iX j)).toNat,
      hc.mul (isUnit_one.neg.pow _), ?_⟩
    simp [he, mul_assoc, hc.ne_zero]
    rw [neg_pow]
  obtain ⟨N, hN⟩ := nil
  exact ⟨N, fun d => by rw [pull_smul, map_pow, hN, zero_smul]; rfl⟩

variable (i : Fin (n + 3)) {μ : Multiset (Fin (n + 3))}

private def incl {ν : Multiset I} (h : μ + ν = β) (r : KLRAlgebra k Q μ) : KLRAlgebra k Q β :=
  castKLR Q h (concat Q μ ν (r ⊗ₜ 1))

private lemma incl_step {m : ℕ} (h : μ + Multiset.replicate (m+1) i = β)
    (g : ({i} + μ) + Multiset.replicate m i = β) (r : KLRAlgebra k Q μ) :
    incl g (lastIncl Q i rfl r) = incl h r := by
  have hs : ∀ j ∈ ({i} : Multiset I), j = i := fun _ hj => Multiset.mem_singleton.mp hj
  have ht : ∀ j ∈ Multiset.replicate m i, j = i := fun _ hj => Multiset.eq_of_mem_replicate hj
  unfold incl
  rw [lastIncl_apply, castKLR_rfl, cL, concat_castKLR_tmul,
    ← castKLR_concat_tmul_one hs ht, castKLR_castKLR, castKLR_castKLR]
  rfl

private def Realizes {ν : Multiset I} (h : μ + ν = β) (N : ModuleCat.{v} (B μ)) : Prop :=
  ∃ f : N →+ D, Function.Injective f ∧
    (∀ r : KLRAlgebra k Q μ, ∀ z : N, f (CycKLR.mk k Q (cyc k κ) μ r • z) =
      CycKLR.mk k Q (cyc k κ) β (incl h r) • f z) ∧
    ∀ d : D, ∃ z, f z = CycKLR.mk k Q (cyc k κ) β (incl (Q := Q) h 1) • d

private lemma realizes_step {m : ℕ} (h : μ + Multiset.replicate (m+1) i = β)
    (g : ({i} + μ) + Multiset.replicate m i = β)
    (N : ModuleCat.{v} (B ({i} + μ))) (H : Realizes D g N) :
    Realizes D h ((res Q (cyc k κ) i rfl).obj N) := by
  obtain ⟨f, hf, ha, hs⟩ := H
  let φ := lastEmb Q (cyc k κ) i (β := μ) rfl
  let p : Res φ N →+ N := ⟨⟨Res.val, rfl⟩, fun _ _ => rfl⟩
  have act (r : KLRAlgebra k Q μ) (z : N) :
      f (φ (CycKLR.mk k Q (cyc k κ) μ r) • z) =
        CycKLR.mk k Q (cyc k κ) β (incl h r) • f z := by
    unfold φ
    rw [lastEmb_mk, ha, incl_step i h]
  refine ⟨f.comp p, hf.comp (fun _ _ he => Res.ext he), fun r z => act r (p z), ?_⟩
  intro d
  obtain ⟨z, hz⟩ := hs d
  refine ⟨Res.mk (φ 1 • z) (by rw [← mul_smul, unit_mul_unit]), ?_⟩
  change f (φ 1 • z) = _
  rw [← map_one (CycKLR.mk k Q (cyc k κ) μ), act, hz, ← mul_smul, ← map_mul]
  congr 2
  rw [← incl_step i h g, incl, incl, ← map_mul, ← concat_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]

private abbrev Fiber (Q : I → I → MvPolynomial (Fin 2) k) (x : I → ℤ) :=
  ∀ b : WeightBlocks RD (wt κ) x, ModuleCat.{v} (CycKLR k Q (cyc k κ) b.val)

private def Good (m : ℕ) (μ : Multiset I) (N : ModuleCat.{v} (B μ)) : Prop :=
  (∀ h : μ + Multiset.replicate m i = β, Realizes D h N) ∧
  (μ + Multiset.replicate m i ≠ β → IsZero N)

private lemma transport {x y : I → ℤ} (e : x = y) (N : Fiber Q x) (m : ℕ)
    (H : ∀ b : WeightBlocks RD (wt κ) x, Good D i m b.val (N b)) :
    ∀ b : WeightBlocks RD (wt κ) y, Good D i m b.val
      (((Pi.eqToEquivalence (Fiber Q) e).functor.obj N) b) := by
  subst y
  exact H

open KleshchevMartin.DividedPowers

private lemma good (m : ℕ) (x : I → ℤ) (b : WeightBlocks RD (wt κ) x) :
    Good D i m b.val (restrictPow RD (wt κ) i D m x b) := by
  induction m generalizing x with
  | zero =>
    change Good D i 0 b.val (if e : β = b.val then e ▸ D else 0)
    by_cases e : β = b.val
    · subst β
      rw [dite_eq_left rfl]
      refine ⟨fun h => ?_, fun hn => (hn (add_zero _)).elim⟩
      refine ⟨AddMonoidHom.id D, Function.injective_id, ?_, ?_⟩
      · intro r z
        exact congrArg (fun t => CycKLR.mk k Q (cyc k κ) b.val t • (show D from z))
          (concat_one_right r).symm
      · intro d
        exact ⟨_, rfl⟩
    · rw [dite_eq_right e]
      exact ⟨fun h => (e (by simpa using h.symm)).elim, fun _ => isZero_zero _⟩
  | succ m ih =>
    rw [show restrictPow RD (wt κ) i D (m+1) =
      (restriction Q (cyc k κ) RD (wt κ) i).obj (restrictPow RD (wt κ) i D m) from
        Function.iterate_succ_apply' _ _ _]
    let e := sub_add_cancel (x + RD.iX i) (RD.iX i)
    apply transport D i (add_sub_cancel_right x (RD.iX i))
      ((globalF Q (cyc k κ) RD (wt κ) i e).obj.obj (restrictPow RD (wt κ) i D m (x + RD.iX i))) (m+1) _ b
    intro c
    have H := ih _ (blockSucc RD (wt κ) i e c)
    have eq : ({i} + c.val) + Multiset.replicate m i =
        c.val + Multiset.replicate (m+1) i := by
      rw [add_comm ({i} : Multiset I), add_assoc, Multiset.singleton_add, Multiset.replicate_succ]
    exact ⟨fun h => realizes_step D i h (eq.trans h) _ (H.1 _),
      fun hn => (resBlock Q (cyc k κ) RD (wt κ) i e c _ rfl).map_isZero
        (H.2 fun h => hn (eq.symm.trans h))⟩

private lemma equiv_of_realizes {ν : Multiset I}
    (M : ModuleCat.{v} (B (μ + ν))) (N : ModuleCat.{v} (B μ))
    (H : Realizes M (ν := ν) rfl N) :
    Nonempty (Inflated N ≃ₗ[KLRAlgebra k Q μ] ResLeft Q μ ν (Inflated M)) := by
  obtain ⟨f, hf, ha, hs⟩ := H
  have e : incl (Q := Q) (μ := μ) (ν := ν) rfl 1 = oneConcat Q μ ν := by
    rw [incl, castKLR_rfl, concat_one_tmul_one]
  have fixed (z : N) : CycKLR.mk k Q (cyc k κ) _ (oneConcat Q μ ν) • f z = f z := by
    rw [← e, ← ha, map_one, one_smul]
  let F : Inflated N →ₗ[KLRAlgebra k Q μ] ResLeft Q μ ν (Inflated M) :=
    { toFun := fun z => ResLeft.ofRes ⟨f z, fixed z⟩
      map_add' := fun z w => Subtype.ext (map_add f z w)
      map_smul' := fun r z => Subtype.ext (ha r z) }
  refine ⟨LinearEquiv.ofBijective F ⟨fun _ _ h => hf (congrArg
    (fun z => (ResLeft.toRes z).val) h), ?_⟩⟩
  intro z
  obtain ⟨w, hw⟩ := hs (ResLeft.toRes z).val
  rw [e] at hw
  exact ⟨w, Subtype.ext (hw.trans (ResLeft.toRes z).property)⟩

/-- In “Induction, restriction and crystals”, ordinary restriction at the remaining
block agrees with KL I (arXiv:0803.4121v2) §3.2 restriction to the left factor after fixing the right tail. -/
theorem restrictPow_equiv (m : ℕ) {x : I → ℤ} (b : WeightBlocks RD (wt κ) x)
    (h : Multiset.replicate m i + b.val = β) :
    Nonempty (Inflated (restrictPow RD (wt κ) i D m x b) ≃ₗ[KLRAlgebra k Q b.val]
      ResLeft Q b.val (Multiset.replicate m i)
        (Inflated (show ModuleCat.{v} (B (b.val + Multiset.replicate m i)) from
          (h.symm.trans (add_comm _ _)) ▸ D))) := by
  have he := (add_comm b.val (Multiset.replicate m i)).trans h
  subst he
  exact equiv_of_realizes D _ ((good D i m x b).1 rfl)

private lemma block_iff [Nontrivial D] (m : ℕ) {x : I → ℤ} (b : WeightBlocks RD (wt κ) x)
    (h : b.val + Multiset.replicate m i = β) :
    Nontrivial (restrictPow RD (wt κ) i D m x b) ↔ m ≤ epsI Q β i (Inflated D) := by
  subst β
  obtain ⟨e⟩ := equiv_of_realizes D _ ((good D i m x b).1 rfl)
  have ht : ∀ j ∈ Multiset.replicate m i, j = i := fun _ hj => Multiset.eq_of_mem_replicate hj
  refine e.toEquiv.nontrivial_congr.trans ?_
  change Nontrivial (ResSub Q b.val (Multiset.replicate m i) (Inflated D)) ↔ _
  simpa only [Multiset.card_replicate] using
    (nontrivial_resSub_iff (Q := Q) (μ := b.val) (M := Inflated D) ht)

/-- The ε of “Induction, restriction and crystals” is the right-tail length of KL I (arXiv:0803.4121v2) §3.2. -/
theorem eps_eq_epsI [Nontrivial D] : eps RD (wt κ) i D = epsI Q β i (Inflated D) := by
  apply le_antisymm
  · by_contra! h
    apply not_isZero_restrictPow_eps RD (wt κ) i D
      (fun hz => (not_subsingleton D) (ModuleCat.isZero_iff_subsingleton.mp hz))
    apply (IsZero.iff_id_eq_zero _).2
    refine funext fun x => funext fun b => (IsZero.iff_id_eq_zero
      (restrictPow RD (wt κ) i D (eps RD (wt κ) i D) x b)).1 ?_
    by_cases he : b.val + Multiset.replicate (eps RD (wt κ) i D) i = β
    · apply ModuleCat.isZero_iff_subsingleton.mpr
      by_contra! hn
      exact h.not_ge ((block_iff D i _ b he).mp hn)
    exact (good D i _ x b).2 he
  · obtain ⟨s, _, hs⟩ := exists_tailLen_eq_epsI (Q := Q) (ν := β) (i := i) (M := Inflated D)
    have ht := replicate_le_of_hasTail (Seq.hasTail_tailLen (i := i) s)
    rw [hs] at ht
    let μ := β - Multiset.replicate (epsI Q β i (Inflated D)) i
    let b : WeightBlocks RD (wt κ) (blockWeight RD (wt κ) μ) := ⟨μ, rfl⟩
    have hn := (block_iff D i _ b (tsub_add_cancel_of_le ht)).mpr le_rfl
    apply le_eps
    intro hz
    exact (not_subsingleton _) (ModuleCat.isZero_iff_subsingleton.mp
      ((IsZero.iff_id_eq_zero _).2 (congrFun (congrFun
        ((IsZero.iff_id_eq_zero _).1 hz) _) b)))

end
end KleshchevMartin.HBridge
