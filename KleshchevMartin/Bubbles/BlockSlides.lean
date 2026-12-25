/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.CycSlides
import KleshchevMartin.Bubbles.BlockElt
import Categorification.KLR.CyclotomicAction.Vacuum

/-!
# Clockwise bubble slides on cyclotomic blocks

For `lem:bubble`, evaluate the categorical slides on the unit tensor in the induced
regular module. Projecting to the chosen summand and multiplying the tensor factors
recovers the corner identity. The last strand embedding is nonunital.
-/

open Categorification Categorification.KLR Categorification.KLR.CyclotomicAction CategoryTheory
open Categorification.KL3.Diagram QuantumGroup UDot StringDiagrams Bicategory
open Categorification.TwoRep Categorification.Diagrams.BicatInterp

namespace KleshchevMartin

universe u v w u₁

variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → Polynomial k}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

open InductionAlong CategoryTheory.Limits
noncomputable section

section Generator
variable (Q a) {x y : Xw} (j : I) (h : x + RD.iX j = y)
  (β : WeightBlocks RD Λ x) (V : weightSpace.{u, v, w} Q a RD Λ x) (n : V β)

local notation "D" => blockSucc RD Λ j h β
local notation "embJ" => lastEmb Q a j (β := Subtype.val β) (δ := Subtype.val D) rfl

/-- Image of the unit tensor in the successor block. -/
def blockGen : (globalE.{u, v, w} Q a RD Λ j h).obj.obj V D :=
  (blockι (blockSucc RD Λ j h) (indBlock Q a RD Λ j h) V
    (d := D) ⟨β, rfl⟩).hom (Ind.tmul (unitGen embJ) n)

local notation "g" => blockGen Q a RD Λ j h β V n

theorem blockGen_map (η : 𝟙 (weightSpace.{u, v, w} Q a RD Λ x) ⟶ 𝟙 _) :
    ((globalE.{u, v, w} Q a RD Λ j h).obj.map (η.hom.app V) D).hom g =
      embJ (blockElt RD Λ η β) • g := by
  refine (blockι_map_apply (blockSucc RD Λ j h)
    (R := fun d : WeightBlocks RD Λ y => CycKLR k Q a d.1)
    (indBlock Q a RD Λ j h) (η.hom.app V) (d := D) ⟨β, rfl⟩ (Ind.tmul (unitGen embJ) n)).trans ?_
  erw [ind_map_tmul, app_eq_blockElt_smul, ← smul_tmul_unitGen, map_smul]
  rfl

theorem blockGen_dot :
    ((globalDot.{u, v, w} Q a RD Λ j h).hom.app V D).hom g =
      dotElt Q a j (β := β.1) (δ := (D).1) rfl • g := by
  refine (blockι_blockSumMap_apply (blockSucc RD Λ j h)
    (R := fun d : WeightBlocks RD Λ y => CycKLR k Q a d.1)
    (fun _ _ hb => dot.{u, v, w} Q a j (blockSucc_eq RD Λ j hb))
    V (d := D) ⟨β, rfl⟩ (Ind.tmul (unitGen embJ) n)).trans ?_
  erw [dot_app_unitGen, map_smul]
  rfl

private theorem coord_exists (p : V β →ₗ[CycKLR k Q a β.1] CycKLR k Q a β.1) (hp : p n = 1) :
    ∃ F : ((globalE.{u, v, w} Q a RD Λ j h).obj.obj V D : Type _) →ₗ[CycKLR k Q a (D).1]
        CycKLR k Q a (D).1, F g = embJ 1 := by
  refine ⟨(Ind.lift (φ := embJ) (fun z m => z.1 * embJ (p m))
    (fun _ _ _ => add_mul _ _ _)
    (fun _ _ _ => by rw [map_add, map_add, mul_add])
    (fun z r m => by
      change z.1 * _ * _ = _
      rw [map_smul, smul_eq_mul, map_mul, mul_assoc]; rfl)
    (fun _ _ _ => mul_assoc _ _ _)).comp
      (biproduct.π (fun t : {b // blockSucc RD Λ j h b = D} =>
        (indBlock Q a RD Λ j h t.1 D t.2).obj (V t.1)) ⟨β, rfl⟩).hom, ?_⟩
  unfold blockGen
  erw [LinearMap.comp_apply, biproduct_ι_π_apply, Ind.lift_tmul, hp]
  exact (map_mul embJ 1 1).symm.trans (by rw [one_mul])

end Generator

private theorem regular_gen (Q : I → I → MvPolynomial (Fin 2) k) (a : I → Polynomial k)
    {x y : Xw} (j : I) (h : x + RD.iX j = y) (β : WeightBlocks RD Λ x) :
    let d := blockSucc RD Λ j h β
    ∃ (V : weightSpace.{u, v, w} Q a RD Λ x) (n : V β)
      (F : ((globalE.{u, v, w} Q a RD Λ j h).obj.obj V d : Type _) →ₗ[CycKLR k Q a d.1]
        CycKLR k Q a d.1),
      F (blockGen Q a RD Λ j h β V n) = lastEmb Q a j (β := β.1) (δ := d.1) rfl 1 := by
  let R := regMod.{u, v, w} Q a RD Λ β
  let V := singleBlock.{u, v, w} RD Λ β R
  let e : R ≅ V β := eqToIso (singleBlock_self RD Λ β R).symm
  refine ⟨V, e.hom.hom (ULift.up 1), coord_exists Q a RD Λ j h β V _
    ((ULift.moduleEquiv (R := CycKLR k Q a β.1)).toLinearMap.comp e.inv.hom) ?_⟩
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply e.inv.hom, ← ModuleCat.hom_comp, e.hom_inv_id]
  rfl

/-- Central coefficient of the clockwise series at one block (`lem:bubble`). -/
def blockCw {x : Xw} (β : WeightBlocks RD Λ x) (i : I) (d : ℤ) :=
  blockElt RD Λ (cycBubble.{u, v, w} hQ hlead ha RD Λ hΛ hdeg x
    (cwL RD k x i (ip RD i x - 1 + d))) β

variable
  (hsl : ∀ j l, j ≠ l → RD.pair (RD.iY j) (RD.iX l) = 0 ∨ RD.pair (RD.iY j) (RD.iX l) = -1)
  (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
    Q j l = MvPolynomial.C c *
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

variable {x : Xw} (β : WeightBlocks RD Λ x) {i j : I}

local notation "D" => blockSucc RD Λ j (up_weight x j) β
local notation "embJ" => lastEmb Q a j (β := Subtype.val β) (δ := Subtype.val D) rfl
local notation "Y" => dotElt Q a j (β := Subtype.val β) (δ := Subtype.val D) rfl

include hsl hQlin in
/-- Orthogonal colours in `lem:bubble` (KL III, arXiv:0807.3250v1, Prop. 3.4). -/
theorem block_slide_cw_ne_zero (hij : i ≠ j) (h0 : RD.pair (RD.iY i) (RD.iX j) = 0)
    (m : ℕ) :
    embJ 1 * blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D i m =
      embJ (blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β i m) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have hz := congrArg (algebraMap k (CycKLR k Q a (D).1)) (hk.elim 0 1)
    rw [map_zero, map_one] at hz
    exact (subsingleton_of_zero_eq_one hz).elim _ _
  obtain ⟨V, n, F, hF⟩ := regular_gen.{u, v, w} RD Λ Q a j (up_weight x j) β
  have H := cyc_slide_cw_ne_zero.{u, v, w} hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h0 x m V
  have e := congrArg (fun f => F ((f D).hom (blockGen Q a RD Λ j (up_weight x j) β V n))) H
  erw [app_eq_blockElt_smul, blockGen_map, map_smul, map_smul, hF] at e
  unfold blockCw
  erw [← blockElt_comm]
  exact e.trans ((map_mul embJ _ 1).symm.trans (by rw [mul_one]))

section Read
variable {x' : Xw} {W : weightSpace.{u, v, w} Q a RD Λ x'}
  (d : WeightBlocks RD Λ x') (z : W d) (F : W d →ₗ[CycKLR k Q a d.1] CycKLR k Q a d.1)
  {B L M N T : W ⟶ W}

variable {p r l m q y : CycKLR k Q a d.1}

private theorem readSub (H : B = L - M ≫ T) (hp : F z = p)
    (hr : (B d).hom z = r • z) (hl : (L d).hom z = l • z)
    (hm : (M d).hom z = m • z) (hy : (T d).hom z = y • z) :
    r * p = l * p - m * (y * p) := by
  have E : F ((B d).hom z) = F ((L d).hom z) - F ((T d).hom ((M d).hom z)) := by
    subst B
    exact map_sub F _ _
  rw [hr, hl, hm, map_smul, map_smul, map_smul, hy, map_smul, map_smul, hp] at E
  exact E

private theorem readSame (H : B = (L ≫ T ≫ T) - 2 • (M ≫ T) + N) (hp : F z = p)
    (hr : (B d).hom z = r • z) (hl : (L d).hom z = l • z)
    (hm : (M d).hom z = m • z) (hq : (N d).hom z = q • z) (hy : (T d).hom z = y • z) :
    r * p = l * (y * (y * p)) - 2 • (m * (y * p)) + q * p := by
  have E : F ((B d).hom z) = F ((T d).hom ((T d).hom ((L d).hom z))) -
      2 • F ((T d).hom ((M d).hom z)) + F ((N d).hom z) := by
    subst B
    change F ((T d).hom ((T d).hom ((L d).hom z)) -
      2 • (T d).hom ((M d).hom z) + (N d).hom z) = _
    rw [map_add, map_sub, map_nsmul]
  simp only [hr, hl, hm, hq, map_smul, hy, hp] at E
  exact E

end Read

private theorem reorderSame {R : Type*} [Ring R] (p y a b c : R)
    (hy : p * y = y * p) (ha : a * p = p * a) (hb : b * p = p * b) (hc : c * p = p * c) :
    a * (y * (y * p)) - 2 • (b * (y * p)) + c * p =
      p * (a * y ^ 2 - 2 * b * y + c) := by
  rw [← hy, ← mul_assoc y, ← hy, mul_assoc p, ← mul_assoc a, ha, ← mul_assoc b, hb, hc,
    pow_two, two_mul, add_mul, mul_add, mul_sub, mul_add, two_smul]
  simp only [mul_assoc]

include hsl hQlin in
/-- Adjacent colours, constant term in `lem:bubble` (KL III, arXiv:0807.3250v1, Prop. 3.4). -/
theorem block_slide_cw_ne_one_zero (hij : i ≠ j) (h1 : RD.pair (RD.iY i) (RD.iX j) = -1) :
    embJ 1 * blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D i (0 : ℕ) =
      embJ (blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β i (0 : ℕ)) := by
  obtain ⟨V, n, F, hF⟩ := regular_gen.{u, v, w} RD Λ Q a j (up_weight x j) β
  have H := cyc_slide_cw_ne_one_zero.{u, v, w} hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h1 x V
  have e := congrArg (fun f => F ((f D).hom (blockGen Q a RD Λ j (up_weight x j) β V n))) H
  erw [app_eq_blockElt_smul, blockGen_map, map_smul, map_smul, hF] at e
  unfold blockCw
  erw [← blockElt_comm]
  exact e.trans ((map_mul embJ _ 1).symm.trans (by rw [mul_one]))

include hsl hQlin in
/-- Adjacent colours in `lem:bubble` (KL III, arXiv:0807.3250v1, Prop. 3.4). -/
theorem block_slide_cw_ne_one_succ (hij : i ≠ j) (h1 : RD.pair (RD.iY i) (RD.iX j) = -1)
    (m : ℕ) :
    embJ 1 * blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D i (m + 1 : ℕ) =
      embJ (blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β i (m + 1 : ℕ)) -
      embJ (blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β i m) * Y := by
  obtain ⟨V, n, F, hF⟩ := regular_gen.{u, v, w} RD Λ Q a j (up_weight x j) β
  have H := cyc_slide_cw_ne_one_succ.{u, v, w} hQ hlead ha RD Λ hΛ hdeg hsl hQlin hij h1 x m V
  have e := readSub RD Λ D (blockGen Q a RD Λ j (up_weight x j) β V n) F H hF
    (app_eq_blockElt_smul RD Λ _ D _ _)
    (blockGen_map Q a RD Λ j (up_weight x j) β V n _)
    (blockGen_map Q a RD Λ j (up_weight x j) β V n _)
    (blockGen_dot Q a RD Λ j (up_weight x j) β V n)
  unfold blockCw
  erw [← blockElt_comm]
  refine e.trans ?_
  erw [← map_mul, mul_one,
    ← intertwines_dotElt Q a j (β := β.1) (δ := (D).1) rfl 1, ← mul_assoc, ← map_mul, mul_one]

include hsl hQlin in
/-- Same colour in `lem:bubble` (KL III, arXiv:0807.3250v1, Prop. 3.4). -/
theorem block_slide_cw_same (m : ℕ) :
    embJ (blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg β j m) =
      embJ 1 * (blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D j (m - 2 : ℤ) * Y ^ 2 -
        2 * blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D j (m - 1 : ℤ) * Y +
        blockCw.{u, v, w} hQ hlead ha RD Λ hΛ hdeg D j m) := by
  obtain ⟨V, n, F, hF⟩ := regular_gen.{u, v, w} RD Λ Q a j (up_weight x j) β
  have H := cyc_slide_cw_same.{u, v, w} hQ hlead ha RD Λ hΛ hdeg hsl hQlin x j m V
  have e := readSame RD Λ D (blockGen Q a RD Λ j (up_weight x j) β V n) F H hF
    (blockGen_map Q a RD Λ j (up_weight x j) β V n _)
    (app_eq_blockElt_smul RD Λ _ D _ _)
    (app_eq_blockElt_smul RD Λ _ D _ _)
    (app_eq_blockElt_smul RD Λ _ D _ _)
    (blockGen_dot Q a RD Λ j (up_weight x j) β V n)
  unfold blockCw
  erw [ip_wt_up, A_self, show 2 + ip RD j x - 1 = ip RD j x + 1 by omega]
  erw [← map_mul, mul_one] at e
  refine e.trans ?_
  exact reorderSame _ _ _ _ _ (intertwines_dotElt Q a j _ 1)
    (blockElt_comm RD Λ _ D _) (blockElt_comm RD Λ _ D _) (blockElt_comm RD Λ _ D _)

end
end KleshchevMartin
