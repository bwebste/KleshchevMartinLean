/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.Vacuum

/-!
# A natural endomorphism of the identity of a weight space acts on each block by a central element

Let `η` be an endomorphism of the identity functor of the weight space at `x` (the product of the
blocks `R^Λ(δ)-mod` of weight `x`), for instance a bubble acting through the 2-representation.  On
the block `δ` it acts on every object by left multiplication by the element
`blockElt η δ = η(1)` of the regular module, placed alone at the block `δ` (`app_eq_blockElt_smul`),
and this element is central (`blockElt_comm`).  This replaces "the bubbles act by central elements"
in the proof of `lem:bubble`; no centrality of symmetric polynomials (`KLRAlgebra.polNu_mem_center`,
which needs `IsDomain k`) is used.
-/

open CategoryTheory Categorification Categorification.KLR Categorification.KLR.CyclotomicAction
open Categorification.TwoRep QuantumGroup Polynomial

namespace KleshchevMartin

universe u₀ v₀ w₀ u₁

variable {I : Type u₀} [DecidableEq I] {k : Type v₀} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → k[X]}
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw)

/-- The object of the weight space at `x` which is `W` at the block `δ` and zero elsewhere. -/
noncomputable def singleBlock {x : Xw} (δ : WeightBlocks RD Λ x)
    (W : ModuleCat.{max (max u₀ v₀) w₀} (CycKLR k Q a δ.1)) : weightSpace.{u₀, v₀, w₀} Q a RD Λ x :=
  Function.update (fun b => ModuleCat.of (CycKLR k Q a b.1) PUnit.{max (max u₀ v₀) w₀ + 1}) δ W

theorem singleBlock_self {x : Xw} (δ : WeightBlocks RD Λ x)
    (W : ModuleCat.{max (max u₀ v₀) w₀} (CycKLR k Q a δ.1)) :
    singleBlock.{u₀, v₀, w₀} RD Λ δ W δ = W := by
  simp [singleBlock]

/-- A map out of `singleBlock δ W`, given by a map `W ⟶ V δ`. -/
noncomputable def fromSingle {x : Xw} (δ : WeightBlocks RD Λ x)
    {W : ModuleCat.{max (max u₀ v₀) w₀} (CycKLR k Q a δ.1)} {V : weightSpace.{u₀, v₀, w₀} Q a RD Λ x}
    (g : W ⟶ V δ) : singleBlock.{u₀, v₀, w₀} RD Λ δ W ⟶ V :=
  fun b => if h : b = δ then by subst h; exact eqToHom (singleBlock_self RD Λ b W) ≫ g else 0

theorem fromSingle_self {x : Xw} (δ : WeightBlocks RD Λ x)
    {W : ModuleCat.{max (max u₀ v₀) w₀} (CycKLR k Q a δ.1)} {V : weightSpace.{u₀, v₀, w₀} Q a RD Λ x}
    (g : W ⟶ V δ) :
    fromSingle RD Λ δ g δ = eqToHom (singleBlock_self RD Λ δ W) ≫ g := by
  simp only [fromSingle, ↓reduceDIte]

variable (Q a) in
/-- The regular module of the block `δ`, lifted to the universe of the weight space. -/
noncomputable abbrev regMod {x : Xw} (δ : WeightBlocks RD Λ x) : ModuleCat.{max (max u₀ v₀) w₀} (CycKLR k Q a δ.1) :=
  ModuleCat.of _ (ULift.{w₀} (CycKLR k Q a δ.1))

/-- The element by which `η` acts on the block `δ`: its value at `1` on the regular module. -/
noncomputable def blockElt {x : Xw} (η : 𝟙 (weightSpace.{u₀, v₀, w₀} Q a RD Λ x) ⟶ 𝟙 _)
    (δ : WeightBlocks RD Λ x) : CycKLR k Q a δ.1 :=
  ((eqToHom (singleBlock_self RD Λ δ (regMod.{u₀, v₀, w₀} Q a RD Λ δ)).symm ≫
    η.hom.app (singleBlock RD Λ δ (regMod.{u₀, v₀, w₀} Q a RD Λ δ)) δ ≫
      eqToHom (singleBlock_self RD Λ δ (regMod.{u₀, v₀, w₀} Q a RD Λ δ))).hom (ULift.up 1)).down

/-- **`η` acts on the block `δ` of every object by left multiplication by `blockElt η δ`.** -/
theorem app_eq_blockElt_smul {x : Xw} (η : 𝟙 (weightSpace.{u₀, v₀, w₀} Q a RD Λ x) ⟶ 𝟙 _)
    (δ : WeightBlocks RD Λ x) (V : weightSpace.{u₀, v₀, w₀} Q a RD Λ x) (m : V δ) :
    (η.hom.app V δ).hom m = blockElt RD Λ η δ • m := by
  let R := regMod.{u₀, v₀, w₀} Q a RD Λ δ
  let g : R ⟶ V δ := ModuleCat.ofHom ((LinearMap.toSpanSingleton _ _ m).comp
    (ULift.moduleEquiv (R := CycKLR k Q a δ.1)).toLinearMap)
  have nat : η.hom.app (singleBlock RD Λ δ R) ≫ fromSingle RD Λ δ g =
      fromSingle RD Λ δ g ≫ η.hom.app V :=
    (η.hom.naturality (fromSingle RD Λ δ g)).symm
  have natδ := congrFun nat δ
  change η.hom.app (singleBlock RD Λ δ R) δ ≫ fromSingle RD Λ δ g δ =
    fromSingle RD Λ δ g δ ≫ η.hom.app V δ at natδ
  rw [fromSingle_self] at natδ
  have key : (eqToHom (singleBlock_self RD Λ δ R).symm ≫ η.hom.app (singleBlock RD Λ δ R) δ ≫
      eqToHom (singleBlock_self RD Λ δ R) ≫ g) = g ≫ η.hom.app V δ := by
    erw [natδ]
    erw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rfl
  have h := congrArg (fun f => f.hom (ULift.up 1 : ULift.{w₀} (CycKLR k Q a δ.1))) key
  change g.hom ((eqToHom (singleBlock_self RD Λ δ R).symm ≫ η.hom.app (singleBlock RD Λ δ R) δ ≫
      eqToHom (singleBlock_self RD Λ δ R)).hom (ULift.up 1)) = (η.hom.app V δ).hom (g.hom (ULift.up 1)) at h
  have hg : ∀ y : ULift.{w₀} (CycKLR k Q a δ.1), g.hom y = y.down • m := fun y => rfl
  rw [hg, hg, one_smul] at h
  exact h.symm

/-- **The element `blockElt η δ` is central.** -/
theorem blockElt_comm {x : Xw} (η : 𝟙 (weightSpace.{u₀, v₀, w₀} Q a RD Λ x) ⟶ 𝟙 _)
    (δ : WeightBlocks RD Λ x) (r : CycKLR k Q a δ.1) :
    blockElt RD Λ η δ * r = r * blockElt RD Λ η δ := by
  let R := regMod.{u₀, v₀, w₀} Q a RD Λ δ
  let V := singleBlock RD Λ δ R
  let e : R ≅ V δ := eqToIso (singleBlock_self RD Λ δ R).symm
  have he : ∀ y : CycKLR k Q a δ.1, e.hom.hom (ULift.up y) = y • e.hom.hom (ULift.up 1) := by
    intro y
    rw [← map_smul]
    congr 1
    exact ULift.ext _ _ (mul_one y).symm
  have h1 := app_eq_blockElt_smul RD Λ η δ V (e.hom.hom (ULift.up r))
  rw [he r] at h1
  erw [LinearMap.map_smul, app_eq_blockElt_smul] at h1
  rw [smul_smul] at h1
  erw [smul_smul] at h1
  erw [← he, ← he] at h1
  have h2 := congrArg (fun z => (e.inv.hom z).down) h1
  have hi : ∀ y : CycKLR k Q a δ.1, (e.inv.hom (e.hom.hom (ULift.up y))).down = y := fun y => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id]; rfl
  erw [hi, hi] at h2
  exact h2.symm

end KleshchevMartin
