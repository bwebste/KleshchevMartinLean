/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.Heads
import KleshchevMartin.Crystal.Strings
import Mathlib.RingTheory.Jacobson.Semiprimary

/-! # The two endpoints of a simple string (thm:crystal(1))

On the restriction side we count composition factors before cancelling the
factorial. On the induction side both adjunctions enter, one to obtain a
quotient and the other to show that the quotient survives further induction.
-/

open CategoryTheory Limits Categorification KLR KLRAlgebra Sl2
open KleshchevMartin.DividedPowers KleshchevMartin.Crystal

namespace KleshchevMartin
noncomputable section
open AffineA (RD wt cyc)
open EFCounting HBridge HHeads CyclotomicAction
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts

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

private abbrev Families := Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)
local notation "Fam" => Families (κ := κ) Q
local notation "Res" => restriction Q (cyc k κ) RD (wt κ)
local notation "Ind" => induction Q (cyc k κ) RD (wt κ)
local notation "DE" => dividedE Q (cyc k κ) RD (wt κ)
local notation "DF" => dividedF Q (cyc k κ) RD (wt κ)
local notation "pl" => restrictPow RD (wt κ) 0

private abbrev evaluate (x : I → ℤ) (b : WeightBlocks RD (wt κ) x) :
    Fam ⥤ ModuleCat.{v} (B b.val) :=
  Pi.eval (fun y => ∀ c : WeightBlocks RD (wt κ) y, ModuleCat.{v} (B c.val)) x ⋙
    Pi.eval (fun c : WeightBlocks RD (wt κ) x => ModuleCat.{v} (B c.val)) b

variable (i : Fin (n + 3)) {β μ ν : Multiset (Fin (n + 3))}

-- Lemma314.extTensorPi_smul uses labels in the field universe. Here the
-- labels are small, so check linearity directly on pure tensors.
private theorem leftLinear {V L : Type v} [AddCommGroup V] [Module k V]
    [Module (KLRAlgebra k Q μ) V] [IsScalarTower k (KLRAlgebra k Q μ) V]
    [AddCommGroup L] [Module k L] [Module (KLRAlgebra k Q ν) L]
    [IsScalarTower k (KLRAlgebra k Q ν) L] {d : ℕ} (b : Module.Basis (Fin d) k L)
    (r : KLRAlgebra k Q μ) (y : ExtTensor k V L) :
    extTensorPi b ((r ⊗ₜ[k] (1 : KLRAlgebra k Q ν) : TensorKLR Q μ ν) • y) =
      r • extTensorPi b y := by
  induction y using ExtTensor.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul v l =>
    funext j
    rw [ExtTensor.smul_tmul, one_smul, Pi.smul_apply, extTensorPi_tmul, extTensorPi_tmul,
      smul_algebra_smul_comm]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

include hQ hlead hQlin in
-- KL I, arXiv:0803.4121v2, Lemma 3.8, forgetting the right action.
private theorem tailLength (D : ModuleCat.{v} (B (μ + ν))) [IsSimpleModule (B (μ + ν)) D]
    (hi : ∀ j ∈ ν, j = i) (he : epsI Q (μ + ν) i (Inflated D) = ν.card) :
    Module.length (KLRAlgebra k Q μ) (ResLeft Q μ ν (Inflated D)) = ν.card.factorial := by
  have := pull_finite hlead D
  obtain ⟨P, hp, hn⟩ := exists_factor_of_klrSymm hQ (by
    intro j l hjl
    obtain ⟨c, hc, h⟩ := hQlin j l hjl
    rw [h]
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc.ne_zero)
      (pow_ne_zero _ (sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by decide : (0 : Fin 2) ≠ 1)))))
  obtain ⟨hs, hu, -⟩ := lemma_3_8 hi hp hn (pull_nil hQlin D) he
  let S := ResSub Q μ ν (Inflated D)
  let U := HWSpace Q μ ν S
  have nil : ∀ b, SmulNilpotent ((1 : KLRAlgebra k Q μ) ⊗ₜ[k] x b : TensorKLR Q μ ν) S :=
    fun b => smulNilpotent_resSub b (pull_nil hQlin D _)
  let e := (hwEquiv hi hp hn nil).symm
  have hd : Module.finrank k (KLRRep hi Q) = ν.card.factorial := finrank_klrRep hi
  have : Module.Finite k (KLRRep hi Q) :=
    Module.finite_of_finrank_pos (hd.symm ▸ Nat.factorial_pos _)
  let b := Module.finBasisOfFinrankEq k (KLRRep hi Q) hd
  let f : ResLeft Q μ ν (Inflated D) ≃ₗ[KLRAlgebra k Q μ] (Fin ν.card.factorial → U) :=
    { toFun := fun z => extTensorPi b (e (ResLeft.toRes z))
      invFun := fun w => ResLeft.ofRes (e.symm ((extTensorPi b).symm w))
      left_inv := fun z => by
        dsimp only
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        rfl
      right_inv := fun w => by
        change extTensorPi b (e (e.symm _)) = _
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      map_add' := by intros; rw [resLeft_toRes_add, map_add, map_add]
      map_smul' := by
        intros
        rw [RingHom.id_apply, resLeft_toRes_smul, map_smul, leftLinear Q] }
  rw [f.length_eq, Module.length_pi, Module.length_eq_one, mul_one,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

private theorem simpleOfLength (U W : ModuleCat.{v} (B μ)) {d : ℕ} (hd : 0 < d)
    (e : W ≅ copies d U) (h : Module.length (KLRAlgebra k Q μ) (Inflated W) = d) :
    IsSimpleModule (B μ) U := by
  let f := (e ≪≫ ModuleCat.biproductIsoPi (fun _ : Fin d => U)).toLinearEquiv
  let g : Inflated W ≃ₗ[KLRAlgebra k Q μ] (Fin d → Inflated U) :=
    { toFun := f
      invFun := f.symm
      left_inv := f.left_inv
      right_inv := f.right_inv
      map_add' := f.map_add
      map_smul' := fun r w => f.map_smul (CycKLR.mk k Q (cyc k κ) μ r) w }
  rw [g.length_eq, Module.length_pi, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  have hs : IsSimpleModule (KLRAlgebra k Q μ) (Inflated U) := by
    apply Module.length_eq_one_iff.mp
    have h' := congrArg ENat.toNat h
    rw [ENat.toNat_mul, ENat.toNat_natCast] at h'
    have ht := Nat.eq_of_mul_eq_mul_left hd (h'.trans (Nat.mul_one d).symm)
    simpa using (ENat.toNat_eq_iff one_ne_zero).mp ht
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨IsSimpleModule.nontrivial (KLRAlgebra k Q μ) (Inflated U), ?_⟩
  intro u hu y
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective (KLRAlgebra k Q μ)
    (show (show Inflated U from u) ≠ 0 from hu) (show Inflated U from y)
  exact ⟨CycKLR.mk k Q (cyc k κ) μ r, hr⟩

private theorem resPow (D : ModuleCat.{v} (B β)) (e : ℕ) :
    restrictPow RD (wt κ) i D e = (Epow (Res i) e).obj (pl D 0) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [show restrictPow RD (wt κ) i D (e+1) = (Res i).obj (restrictPow RD (wt κ) i D e)
      from Function.iterate_succ_apply' _ _ _, ih]
    rfl

private theorem resCopies (D : ModuleCat.{v} (B β)) (e : ℕ) :
    Nonempty (restrictPow RD (wt κ) i D e ≅ copies e.factorial ((DE i e).obj (pl D 0))) := by
  have eq := resPow Q i D e
  obtain ⟨J, _, _, hj, ⟨w⟩⟩ := exists_iso_biproduct_dividedE Q (cyc k κ) RD (wt κ) i e (pl D 0)
  exact ⟨eqToIso eq ≪≫ w.symm ≪≫
    biproduct.whiskerEquiv (Fintype.equivFinOfCardEq hj) (fun _ => Iso.refl ((DE i e).obj (pl D 0)))⟩

include hQ hlead hQlin in
private theorem simpleRestriction (e : ℕ) (D : ModuleCat.{v} (B (μ + Multiset.replicate e i)))
    [IsSimpleModule (B (μ + Multiset.replicate e i)) D] (he : eps RD (wt κ) i D = e) :
    IsSimpleModule (B μ) (atBlock ((DE i e).obj (pl D 0)) μ) := by
  have := IsSimpleModule.nontrivial (B (μ + Multiset.replicate e i)) D
  obtain ⟨w⟩ := resCopies Q i D e
  let G := evaluate (κ := κ) Q _ (block μ)
  apply simpleOfLength Q _ (atBlock (restrictPow RD (wt κ) i D e) μ) (Nat.factorial_pos e)
    (G.mapIso w ≪≫ mapCopies G _ _)
  obtain ⟨f⟩ := restrictPow_equiv D i e (block μ) (add_comm _ _)
  refine f.length_eq.trans ?_
  have h := tailLength Q hQ hlead hQlin i D (fun _ h => Multiset.eq_of_mem_replicate h)
    (by rw [← eps_eq_epsI, he, Multiset.card_replicate])
  simpa only [Multiset.card_replicate] using h

include hQ hlead hQlin in
private theorem restrictionEndpoint (D : ModuleCat.{v} (B β)) [IsSimpleModule (B β) D]
    (e : ℕ) (he : eps RD (wt κ) i D = e) :
    represented ((DE i e).obj (pl D 0))
      (fun γ U => IsSimpleModule (B γ) U ∧ eps RD (wt κ) i U = 0 ∧ phi RD (wt κ) i U = e + phi RD (wt κ) i D) := by
  have := IsSimpleModule.nontrivial (B β) D
  obtain ⟨s, _, hs⟩ := exists_tailLen_eq_epsI (Q := Q) (ν := β) (i := i) (M := Inflated D)
  have ht := replicate_le_of_hasTail (Seq.hasTail_tailLen (i := i) s)
  rw [hs, ← eps_eq_epsI, he] at ht
  obtain ⟨μ, eq⟩ : ∃ μ, β = μ + Multiset.replicate e i := ⟨_, (tsub_add_cancel_of_le ht).symm⟩
  subst β
  let X := (DE i e).obj (pl D 0)
  let U := atBlock X μ
  let w : X ≅ pl U 0 := supportedIso (block μ) (fun y c hc =>
    dividedE_support i e (placed_support 0 D) y c
      (fun h => hc (add_left_cancel (h.trans (add_comm _ _)))))
  have hu := simpleRestriction Q hQ hlead hQlin i e D he
  have hz : eps RD (wt κ) i U = 0 := by
    obtain ⟨f⟩ := resCopies Q i D e
    have z : IsZero (restrictPow RD (wt κ) i D (e+1)) := by
      by_contra hn
      have := le_eps RD (wt κ) i D hn
      omega
    rw [show restrictPow RD (wt κ) i D (e+1) = (Res i).obj (restrictPow RD (wt κ) i D e)
      from Function.iterate_succ_apply' _ _ _] at z
    let j : Fin e.factorial := ⟨0, Nat.factorial_pos _⟩
    apply (eps_eq_zero_iff RD (wt κ) i U).mpr
    have zc := z.of_iso ((Res i).mapIso f ≪≫ mapCopies (Res i) X _).symm
    have zx := zc.of_mono (biproduct.ι (fun _ : Fin e.factorial => (Res i).obj X) j)
    exact zx.of_iso ((Res i).mapIso w.symm)
  refine ⟨μ, U, ⟨w⟩, hu, hz, ?_⟩
  rw [phi, phi, hz, he]
  simp only [blockWeight, neg_sub, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, map_sub, map_add, map_nsmul, RD.pair_iY_iX_self]
  rw [nsmul_eq_mul]
  omega

private theorem indCopies (m : ℕ) (M : Fam) :
    Nonempty ((Epow (Ind i) m).obj M ≅ copies m.factorial ((DF i m).obj M)) := by
  obtain ⟨J, _, _, hj, ⟨w⟩⟩ := exists_iso_biproduct_dividedF Q (cyc k κ) RD (wt κ) i m M
  exact ⟨w.symm ≪≫ biproduct.whiskerEquiv (Fintype.equivFinOfCardEq hj)
    (fun _ => Iso.refl ((DF i m).obj M))⟩

private theorem quotientMap (D : ModuleCat.{v} (B β)) [IsSimpleModule (B β) D]
    (U : ModuleCat.{v} (B μ)) [IsSimpleModule (B μ) U] (e : ℕ)
    (u : (DE i e).obj (pl D 0) ≅ pl U 0) :
    ∃ f : power i e U ⟶ pl D 0, Epi f ∧ f ≠ 0 := by
  let l := dividedAdjunction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i e
  have hn : Nontrivial (pl U 0 ⟶ (DE i e).obj (pl D 0)) :=
    (Iso.homCongr (Iso.refl (pl U 0)) u).nontrivial_congr.mpr
      ⟨𝟙 _, 0, placed_id_ne_zero (U := U)⟩
  have := (l.homEquiv (pl U 0) (pl D 0)).nontrivial_congr.mpr hn
  obtain ⟨f, hf⟩ := exists_ne (0 : power i e U ⟶ pl D 0)
  refine ⟨f, epi_of_surjective_component (blk β) f ?_, hf⟩
  apply LinearMap.surjective_of_ne_zero
  exact fun h => hf (eq_zero_of_component f (eq_zero_of_lin_eq_zero (blk β) f h))

include hQ hlead hdeg in
private theorem socleMap (D : ModuleCat.{v} (B β)) (U : ModuleCat.{v} (B μ))
    [IsSimpleModule (B μ) U] (e : ℕ) (u : (DE i e).obj (pl D 0) ≅ pl U 0) :
    Nontrivial (pl D 0 ⟶ power i e U) := by
  obtain ⟨w⟩ := resCopies Q i D e
  rw [resPow] at w
  let j : Fin e.factorial := ⟨0, Nat.factorial_pos _⟩
  let p := biproduct.π (fun _ : Fin e.factorial => (DE i e).obj (pl D 0)) j
  have hn : Nontrivial ((Epow (Res i) e).obj (pl D 0) ⟶ pl U 0) := by
    refine ⟨w.hom ≫ p ≫ u.hom, 0, fun h => placed_id_ne_zero (U := U) ?_⟩
    exact (IsZero.iff_id_eq_zero _).mp (IsZero.of_epi_eq_zero _ h)
  let r := powerAdjunction (resInd.{0,v,0,0} i hQ hlead (AffineA.cyc_monic k κ) (AffineA.wt_cyc k κ) hdeg) e
  obtain ⟨v⟩ := indCopies Q i e (pl U 0)
  have ht := (Iso.homCongr (Iso.refl (pl D 0)) v).nontrivial_congr.mp
    ((r.homEquiv (pl D 0) (pl U 0)).nontrivial_congr.mp hn)
  by_contra! hs
  obtain ⟨f, g, h⟩ := ht
  exact h (biproduct.hom_ext _ _ fun _ => hs.elim _ _)

private theorem addPower {C : Type*} [Category* C] (F : C ⥤ C) (X : C) (e p : ℕ) :
    (Epow F (e+p)).obj X = (Epow F p).obj ((Epow F e).obj X) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change F.obj ((Epow F (e+p)).obj X) = F.obj ((Epow F p).obj ((Epow F e).obj X))
    rw [ih]

-- Project onto a divided summand both before and after applying F^p.
private theorem quotientCopies (M N : Fam) (e p : ℕ) (f : (DF i e).obj M ⟶ N) (hf : Epi f) :
    ∃ q : copies (e+p).factorial ((DF i (e+p)).obj M) ⟶ (DF i p).obj N, Epi q := by
  obtain ⟨u⟩ := indCopies Q i e M
  obtain ⟨v⟩ := indCopies Q i p N
  obtain ⟨w⟩ := indCopies Q i (e+p) M
  rw [addPower] at w
  let G := Epow (Ind i) p
  have := (powerAdjunction (indRes.{0,v,0,0} Q (cyc k κ) RD (wt κ) i) p).isLeftAdjoint
  let j : Fin e.factorial := ⟨0, Nat.factorial_pos _⟩
  let l : Fin p.factorial := ⟨0, Nat.factorial_pos _⟩
  let g := u.hom ≫ biproduct.π (fun _ : Fin e.factorial => (DF i e).obj M) j ≫ f
  let h := v.hom ≫ biproduct.π (fun _ : Fin p.factorial => (DF i p).obj N) l
  have : Epi g := by unfold g; infer_instance
  have hh : Epi h := by unfold h; infer_instance
  have hw : Epi w.inv := inferInstance
  exact ⟨_, epi_comp' hw (epi_comp' (G.map_epi g) hh)⟩

private theorem headOfCopies {R : Type v} [Ring R] (X Y : ModuleCat.{v} R)
    [IsSemisimpleModule R X] {d : ℕ} (q : copies d X ⟶ Y) (hq : Epi q) :
    Nonempty (Y ≅ head Y) := by
  let f := (ModuleCat.biproductIsoPi (fun _ : Fin d => X)).inv ≫ q
  have : Epi f := by unfold f; infer_instance
  have : IsSemisimpleModule R Y :=
    IsSemisimpleModule.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp this)
  exact ⟨((Module.jacobson R Y).quotEquivOfEqBot
    (IsSemisimpleModule.jacobson_eq_bot R Y)).symm.toModuleIso⟩

private theorem semisimpleQuotient (V : ModuleCat.{v} (B μ)) [IsSimpleModule (B μ) V]
    (Y : Fam) {d : ℕ} (q : copies d (pl V 0) ⟶ Y) (hq : Epi q) :
    Nonempty (Y ≅ familyHead Y) := by
  refine ⟨Pi.isoMk fun x => Pi.isoMk fun b => ?_⟩
  let G := evaluate Q x b
  have hs : IsSemisimpleModule (B b.val) (pl V 0 x b) := by
    by_cases hb : b.val = μ
    · subst μ
      rw [restrictPow_zero_self b V]
      infer_instance
    have := ModuleCat.isZero_iff_subsingleton.mp (placed_support 0 V x b hb)
    exact (isSemisimpleModule_iff _ _).mpr Subsingleton.instComplementedLattice
  have hv : Epi (mapCopies G (pl V 0) d).inv := inferInstance
  exact (headOfCopies (pl V 0 x b) (Y x b) _ (epi_comp' hv (G.map_epi q))).some

include hQ hlead hQlin in
private theorem identifyQuotient (D : ModuleCat.{v} (B β)) [IsSimpleModule (B β) D]
    (V : ModuleCat.{v} (B μ)) [IsSimpleModule (B μ) V] (p d : ℕ)
    (q : copies d (pl V 0) ⟶ power i p D) (hq : Epi q)
    (hn : Nontrivial (power i p D ⟶ pl V 0)) :
    Nonempty (power i p D ≅ pl V 0) := by
  have eq : μ = β + Multiset.replicate p i := by
    rw [add_comm β]
    by_contra h
    obtain ⟨f, hf⟩ := exists_ne (0 : power i p D ⟶ pl V 0)
    exact hf (eq_zero_of_component f ((dividedF_support i p (placed_support 0 D)
      _ (blk μ) h).eq_of_src _ _))
  obtain ⟨u⟩ := semisimpleQuotient Q V _ q hq
  obtain ⟨v⟩ := headAt hQ hlead hQlin D V p eq hn
  exact ⟨u ≪≫ v⟩

include hQ hlead hdeg in
-- At the endpoint the unequal EF coefficient is choose p p = 1.
private theorem endpointHom (D : ModuleCat.{v} (B β)) (U : ModuleCat.{v} (B μ))
    [hu : IsSimpleModule (B μ) U] (hz : eps RD (wt κ) i U = 0)
    (e p : ℕ) (hp : ((e+p : ℕ) : ℤ) = phi RD (wt κ) i U)
    (u : (DE i e).obj (pl D 0) ≅ pl U 0) :
    Nontrivial (power i p D ⟶ power i (e+p) U) := by
  obtain ⟨w⟩ := efString Q hQ hlead hdeg i U hu hz p (e+p) (by omega) hp.le
  rw [← hp, Int.toNat_natCast, Nat.sub_self, zero_add, Nat.choose_self, Nat.add_sub_cancel] at w
  let v : (DE i p).obj (power i (e+p) U) ≅ power i e U := w ≪≫ oneCopy _
  let l := dividedAdjunction.{0,v,0,0} Q (cyc k κ) RD (wt κ) i p
  exact (l.homEquiv (pl D 0) (power i (e+p) U)).nontrivial_congr.mpr
    ((Iso.homCongr (Iso.refl (pl D 0)) v).nontrivial_congr.mpr
      (socleMap Q hQ hlead hdeg i D U e u))

include hQ hlead hdeg hQlin in
private theorem inductionEndpoint (D : ModuleCat.{v} (B β)) [IsSimpleModule (B β) D]
    (U : ModuleCat.{v} (B μ)) [hu : IsSimpleModule (B μ) U] (hz : eps RD (wt κ) i U = 0)
    (e p : ℕ) (hp : ((e+p : ℕ) : ℤ) = phi RD (wt κ) i U)
    (u : (DE i e).obj (pl D 0) ≅ pl U 0) (f : power i e U ⟶ pl D 0) (hf : Epi f) :
    represented (power i p D) (fun γ V => IsSimpleModule (B γ) V ∧
      (eps RD (wt κ) i V : ℤ) = phi RD (wt κ) i U ∧ phi RD (wt κ) i V = 0) := by
  obtain ⟨γ, V, ⟨v⟩, hv, he, hφ⟩ := represented_dividedF_top Q hQ hlead hdeg i U hu hz
  rw [← hp, Int.toNat_natCast] at v
  have hn := (Iso.homCongr (Iso.refl (power i p D)) v).nontrivial_congr.mp
    (endpointHom Q hQ hlead hdeg i D U hz e p hp u)
  obtain ⟨q, hq⟩ := quotientCopies Q i (pl U 0) (pl D 0) e p f hf
  let t : copies (e+p).factorial (pl V 0) ≅ copies (e+p).factorial (power i (e+p) U) :=
    biproduct.mapIso (fun _ => v.symm)
  have ht : Epi t.hom := inferInstance
  exact ⟨γ, V, identifyQuotient Q hQ hlead hQlin i D V p _ _ (epi_comp' ht hq) hn, hv, he, hφ⟩

include hQ hlead hdeg hQlin in
/-- H1, paper thm:crystal(1), Brundan–Davidson (arXiv:1603.08938v2,
Thm 4.31(3),(4) and their F-versions). Maximal restriction uses
Khovanov–Lauda I (arXiv:0803.4121v2, Lemma 3.8). -/
theorem h1_of : ∀ (i : I) (β : Multiset I) (D : ModuleCat.{v} (B β)), IsSimpleModule (B β) D →
    let e := eps RD (wt κ) i D
    let p := phi RD (wt κ) i D
    let M := restrictPow RD (wt κ) i D 0
    0 ≤ p ∧
    represented ((dividedE Q (cyc k κ) RD (wt κ) i e).obj M)
      (fun γ U => IsSimpleModule (B γ) U ∧ eps RD (wt κ) i U = 0 ∧ phi RD (wt κ) i U = e + p) ∧
    represented ((dividedF Q (cyc k κ) RD (wt κ) i p.toNat).obj M)
      (fun γ V => IsSimpleModule (B γ) V ∧ (eps RD (wt κ) i V : ℤ) = e + p ∧ phi RD (wt κ) i V = 0) := by
  intro i β D hd
  let e := eps RD (wt κ) i D
  let p := phi RD (wt κ) i D
  obtain ⟨μ, U, ⟨u⟩, hu, hz, hw⟩ := restrictionEndpoint Q hQ hlead hQlin i D e rfl
  obtain ⟨f, hf, hn⟩ := quotientMap Q i D U e u
  have hp : 0 ≤ p := by
    by_contra! h
    have lt : phi RD (wt κ) i U < (e : ℤ) := by rw [hw]; exact add_lt_of_neg_right _ h
    exact hn ((induction_isZero_of_phi_lt Q hQ hlead hdeg i U hu hz e lt).2.eq_of_src _ _)
  refine ⟨hp, ⟨μ, U, ⟨u⟩, hu, hz, hw⟩, ?_⟩
  have eq : ((e+p.toNat : ℕ) : ℤ) = phi RD (wt κ) i U := by
    rw [Nat.cast_add, Int.toNat_of_nonneg hp, hw]
  have h := inductionEndpoint Q hQ hlead hdeg hQlin i D U hz e p.toNat eq u f hf
  rw [hw] at h
  exact h

end
end KleshchevMartin
