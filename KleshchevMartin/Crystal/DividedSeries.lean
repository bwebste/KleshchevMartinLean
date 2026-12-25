/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.Properties
import KleshchevMartin.Theorem.SplittingAPI
import KleshchevMartin.Bubbles.NewDots
import KleshchevMartin.Bubbles.Bubble

/-! # Central series for `prop:splitting` and `prop:neighbour`

We compute how adding one strand changes the coefficients at its colour and
show that divided restriction preserves the coefficients at other colours. -/

open Categorification Categorification.KLR Polynomial KLRAlgebra
open Categorification.KLR.CyclotomicAction
namespace KleshchevMartin
noncomputable section

open CategoryTheory Crystal KleshchevMartin.DividedPowers
open AffineA (RD wt cyc cyc_eq)
open CategoryTheory.Limits
open scoped ZeroObject

universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)
variable {β : Multiset (Fin (n + 3))} {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)}

variable  {f : D →ₗ[CycKLR k Q (cyc k κ) β] X} {g : X →ₗ[CycKLR k Q (cyc k κ) β] D}
variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)

/-- The exponent function that selects just the strands of colour `j` in `dotFactor`. -/
def singleColour (j : I) (l : I) : ℕ := if l = j then 1 else 0

private lemma singleCoeff (s : Seq β) (j : I) (d : ℕ) :
    (dotFactor k s (singleColour j)).coeff d =
      (-1 : k) ^ d • (∑ t ∈ (Finset.univ.filter fun b => s.1 b = j).powersetCard d,
        ∏ b ∈ t, MvPolynomial.X b : MvPolynomial (Fin β.card) k) := by
  have e : dotFactor k s (singleColour j) =
      ∏ b ∈ Finset.univ.filter (fun b => s.1 b = j),
        (1 + Polynomial.C (-MvPolynomial.X b) * Polynomial.X :
          Polynomial (MvPolynomial (Fin β.card) k)) := by
    rw [dotFactor, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases h : s.1 b = j <;> simp [singleColour, h, sub_eq_add_neg]
    ring
  rw [e, Finset.prod_one_add, finsetSum_coeff, Finset.powersetCard_eq_filter,
    Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, coeff_C_mul_X_pow]
  by_cases h : t.card = d
  · simp [Finset.prod_neg, h, ← algebraMap_smul (MvPolynomial (Fin β.card) k)]
  · simp [h, Ne.symm h]

lemma singleDot (Q : I → I → MvPolynomial (Fin 2) k) (β : Multiset I)
    (j : I) (d : ℕ) :
    dotCoeff k Q (cyc k κ) β (singleColour j) d = (-1 : k) ^ d • z k Q (cyc k κ) β j d := by
  rw [dotCoeff, z, ← map_smul, ← map_smul]
  exact congrArg _ (congrArg _ (funext fun s => singleCoeff s j d))

variable [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]

lemma singleAction (E : SelfExtension f g) (j : I) (d : ℕ) (x : X) :
    dotCoeff k Q (cyc k κ) β (singleColour j) d • x =
      (if d = 0 then x else 0) + algebraMap k (B β) (blockSeries hQ hQlin E j d) • f (g x) := by
  let := Module.restrictScalars k (B β) D
  let := Module.restrictScalars k (B β) X
  let := IsScalarTower.restrictScalars k (B β) D
  let := IsScalarTower.restrictScalars k (B β) X
  rw [singleDot, smul_assoc, IsScalarTower.algebraMap_smul]
  exact SelfExtension.p_coeff κ (cyc_eq k κ) (fun j l h => by
    obtain ⟨c, hc, eq⟩ := hQlin j l h
    exact ⟨c, _, hc, eq⟩) hQ E j d x

open InductionAlong
local notation "P" => restrictPow RD (wt κ) 0 X 0

/-- The action on `V` of the coefficient of `u⁻ᵈ` in the normalized series for colour `j`. -/
def colourMap (j : I) (d : ℕ) (V : ModuleCat.{v} (B β)) : End V :=
  let z' := dotCoeff k Q (cyc k κ) β (singleColour j) d
  have hc : z' ∈ Subalgebra.center k (B β) := by
    unfold z'
    rw [singleDot]
    apply Subalgebra.smul_mem
    apply z_mem_center hQ
    intro i l h
    obtain ⟨c, hc, e⟩ := hQlin i l h
    rw [e]
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hc.ne_zero)
      (pow_ne_zero _ (sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by decide : (0 : Fin 2) ≠ 1))))
  ModuleCat.ofHom
    { toFun := fun x => z' • x
      map_add' := smul_add z'
      map_smul' := fun r x => by
        change z' • r • x = r • z' • x
        rw [← mul_smul, ← mul_smul, Subalgebra.mem_center_iff.mp hc r] }

/-- The coefficient of u⁻ᵈ in the normalized central series on each block. -/
def colour (j : I) (d : ℕ) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) : End M :=
  fun x b => colourMap hQ hQlin j d (M x b)

lemma colourNat (j : I) (d : ℕ) {M N : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (u : M ⟶ N) :
    u ≫ colour hQ hQlin j d N = colour hQ hQlin j d M ≫ u := by
  funext x b
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun m => (map_smul (u x b).hom
    (dotCoeff k Q (cyc k κ) b.val (singleColour j) d) m).symm

private lemma colourConj (E : SelfExtension f g) (j : I) (d : ℕ)
    {U V : ModuleCat.{v} (B β)} (u : U = D) (v : V = X) :
    colourMap hQ hQlin j d V =
      (if d = 0 then 𝟙 V else 0) + blockSeries hQ hQlin E j d •
        ((eqToHom v ≫ ModuleCat.ofHom g ≫ eqToHom u.symm) ≫
          eqToHom u ≫ ModuleCat.ofHom f ≫ eqToHom v.symm) := by
  subst U V
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  split <;> apply ModuleCat.hom_ext <;> refine LinearMap.ext fun m => ?_
  · exact (singleAction hQ hQlin E j d m).trans (by rw [ite_eq_left ‹d = 0›]; rfl)
  · exact (singleAction hQ hQlin E j d m).trans (by rw [ite_eq_right ‹d ≠ 0›]; rfl)

/-- Paper `prop:splitting`. Recover the scalar series on a placed self-extension. -/
lemma colourPlaced (E : SelfExtension f g) (j : I) (d : ℕ) :
    colour hQ hQlin j d P =
      (if d = 0 then 𝟙 P else 0) + blockSeries hQ hQlin E j d •
        (placedMap g ≫ placedMap f) := by
  funext x b
  by_cases h : β = b.val
  · subst β
    change colourMap hQ hQlin j d (restrictPow RD (wt κ) 0 X 0 x b) = _
    change _ = (if d = 0 then 𝟙 (restrictPow RD (wt κ) 0 X 0) else 0) x b + blockSeries hQ hQlin E j d • (placedMap g x b ≫ placedMap f x b)
    rw [show (if d = 0 then 𝟙 (restrictPow RD (wt κ) 0 X 0) else 0) x b =
      (if d = 0 then 𝟙 _ else 0) by split <;> rfl]
    change _ = (if d = 0 then 𝟙 _ else 0) + blockSeries hQ hQlin E j d •
      (placedMap g x b ≫ placedMap f x b)
    rw [placedMap_self, placedMap_self]
    exact colourConj hQ hQlin E j d (restrictPow_zero_self b D) (restrictPow_zero_self b X)
  · have z : IsZero (P x b) := by
      change IsZero (if e : β = b.val then e ▸ X else (0 : ModuleCat (B b.val)))
      rw [dite_eq_right h]
      exact isZero_zero _
    exact z.eq_of_src _ _

/-- The placed nilpotent `ν = f ∘ g` of a self-extension of a simple module is nonzero. -/
theorem placedNu_ne_zero (E : SelfExtension f g) : placedMap g ≫ placedMap f ≠ 0 := by
  intro h
  rw [← placedMap_comp] at h
  let b : WeightBlocks RD (wt κ) (blockWeight RD (wt κ) β) := ⟨β, rfl⟩
  have he : placedMap (f.comp g) (blockWeight RD (wt κ) β) b = 0 :=
    congrFun (congrFun h (blockWeight RD (wt κ) β)) b
  erw [placedMap_self b (f.comp g)] at he
  have hfg : ModuleCat.ofHom (f.comp g) = 0 := by
    simpa using congrArg (fun u => eqToHom (restrictPow_zero_self b X).symm ≫
      u ≫ eqToHom (restrictPow_zero_self b X)) he
  let := IsSimpleModule.nontrivial (CycKLR k Q (cyc k κ) β) D
  obtain ⟨d, hd⟩ := exists_ne (0 : D)
  obtain ⟨x, rfl⟩ := E.surj d
  exact hd (E.inj ((congrArg (fun u : End X => u.hom x) hfg).trans (map_zero f).symm))

open Categorification.TwoRep Sl2

lemma colourZero (j : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) : colour hQ hQlin j 0 M = 1 := by
  funext x b
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun m => ?_
  change dotCoeff k Q (cyc k κ) b.val (singleColour j) 0 • m = m
  have he : (fun s : Seq b.val => (dotFactor k s (singleColour j)).coeff 0) = 1 := by
    funext s
    rw [dotFactor, coeff_zero_prod]
    apply Finset.prod_eq_one
    intro b _
    by_cases h : s.1 b = j <;> simp [singleColour, h]
  rw [dotCoeff, he, map_one, map_one, one_smul]

private lemma lastStep (Q : I → I → MvPolynomial (Fin 2) k) (j : I) {δ : Multiset I}
    (h : {j} + β = δ) (d : ℕ) :
    let φ := lastEmb Q (cyc k κ) j h
    dotCoeff k Q (cyc k κ) δ (singleColour j) (d+1) * φ 1 =
      φ (dotCoeff k Q (cyc k κ) β (singleColour j) (d+1)) -
      φ (dotCoeff k Q (cyc k κ) β (singleColour j) d) * dotElt Q (cyc k κ) j h := by
  dsimp only
  rw [dotCoeff_lastEmb, show singleColour j j = 1 by simp [singleColour], pow_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp [coeff_one, sub_eq_add_neg, add_comm]
  · intro p hp _
    simp only [Finset.mem_range] at hp
    simp [coeff_sub, coeff_one, coeff_X, show d + 1 - p ≠ 0 by omega,
      show 1 ≠ d + 1 - p by omega]

private lemma genExt {A R N Z : Type v} [Ring A] [Ring R] [AddCommGroup N] [Module A N]
    [AddCommGroup Z] [Module R Z] {φ : A →ₙ+* R}
    {u v : Ind N φ →ₗ[R] Z}
    (h : ∀ n, u (Ind.tmul (unitGen φ) n) = v (Ind.tmul (unitGen φ) n)) : u = v := by
  apply Ind.ext
  intro z n
  have he : z.val • unitGen φ = z := Subtype.ext z.property
  have ht : z.val • Ind.tmul (unitGen φ) n = Ind.tmul z n := by rw [Ind.smul_tmul, he]
  rw [← ht, map_smul, map_smul, h]

local notation "G" j => induction Q (cyc k κ) RD (wt κ) j
local notation "nhData" j => inductionData Q (cyc k κ) RD (wt κ) j

private lemma genCalc {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {a b c z e : R} {t : V} {u v w : Module.End R V}
    (ha : a * e = b - c * z) (he : e • t = t)
    (hu : u t = b • t) (hv : v t = c • t) (hw : w t = z • t) :
    a • t = u t + -w (v t) := by
  have h := congrArg (fun r : R => r • t) ha
  rw [mul_smul, he, sub_smul, mul_smul] at h
  rw [hu, hv, map_smul, hw, h, sub_eq_add_neg]

private lemma colourGen (j : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (d : ℕ)
    (y : I → ℤ) (b : WeightBlocks RD (wt κ) (y - RD.iX j)) (m : M _ b) :
    let h := sub_add_cancel y (RD.iX j)
    let c := blockSucc RD (wt κ) j h b
    let t := blockGen Q (cyc k κ) RD (wt κ) j h b (M _) m
    let u : ℕ → Module.End (B c.val) ((globalE Q (cyc k κ) RD (wt κ) j h).obj.obj (M _) c) :=
      fun r => ((G j).map (colour hQ hQlin j r M) y c).hom
    dotCoeff k Q (cyc k κ) c.val (singleColour j) (d+1) • t =
      u (d+1) t + -(((globalDot Q (cyc k κ) RD (wt κ) j h).hom.app (M _) c).hom (u d t)) := by
  dsimp only
  let x := y - RD.iX j
  let h := sub_add_cancel y (RD.iX j)
  let c := blockSucc RD (wt κ) j h b
  let φ := lastEmb Q (cyc k κ) j (β := b.val) (δ := c.val) rfl
  let t := blockGen Q (cyc k κ) RD (wt κ) j h b (M x) m
  let p := fun r => dotCoeff k Q (cyc k κ) b.val (singleColour j) r
  let u : ℕ → Module.End (B c.val) ((globalE Q (cyc k κ) RD (wt κ) j h).obj.obj (M x) c) := fun r => ((G j).map (colour hQ hQlin j r M) y c).hom
  have hu (r) : u r t = φ (p r) • t := by
    refine (blockι_map_apply (blockSucc RD (wt κ) j h)
      (R := fun b : WeightBlocks RD (wt κ) y => B b.val)
      (indBlock Q (cyc k κ) RD (wt κ) j h) (colour hQ hQlin j r M x) (d := c) ⟨b, rfl⟩
      (Ind.tmul (unitGen φ) m)).trans ?_
    erw [ind_map_tmul]
    erw [← smul_tmul_unitGen, map_smul]
    rfl
  have ht : φ 1 • t = t := by
    unfold t blockGen
    erw [← map_smul, smul_tmul_unitGen, one_smul]
    rfl
  exact genCalc (R := B c.val) (t := t) (u := u (d+1)) (v := u d)
    (w := ((globalDot Q (cyc k κ) RD (wt κ) j h).hom.app (M x) c).hom)
    (lastStep Q j (β := b.val) (δ := c.val) rfl d) ht (hu _) (hu _)
    (blockGen_dot Q (cyc k κ) RD (wt κ) j h b (M x) m)

lemma colourStep (j : I) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (d : ℕ) :
    colour hQ hQlin j (d+1) ((G j).obj M) =
      (G j).map (colour hQ hQlin j (d+1) M) +
        ((nhData j).X.app M ≫ (G j).map (colour hQ hQlin j d M)) := by
  rw [← (nhData j).X.naturality]
  funext y δ
  apply biproduct.hom_ext'
  rintro ⟨b, rfl⟩
  apply ModuleCat.hom_ext
  apply genExt
  intro m
  exact colourGen hQ hQlin j M d y b m

section
variable {A : Type*} [Category* A] [Preadditive A] {T : A ⥤ A} [T.Additive]

/-- The ring homomorphism on endomorphisms induced by the additive functor `T`. -/
def mapRing (T : A ⥤ A) [T.Additive] (N : A) : End N →+* End (T.obj N) where
  toFun := T.map
  map_one' := T.map_id _
  map_zero' := T.map_zero _ _
  map_add' _ _ := T.map_add
  map_mul' u v := T.map_comp v u

end

section
variable {A : Type*} [Category* A] {T : A ⥤ A}

private lemma commuteRight {R : A ⥤ A} (adj : T ⊣ R) (p : ∀ M : A, End M)
    (nat : ∀ {M N} (u : M ⟶ N), u ≫ p N = p M ≫ u)
    (step : ∀ M, p (T.obj M) = T.map (p M)) (N : A) :
    p (R.obj N) = R.map (p N) := by
  apply (adj.homEquiv (R.obj N) N).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ← step]
  exact (nat (adj.counit.app N)).symm.trans (adj.counit.naturality (p N)).symm

private lemma commutePow (p : ∀ M : A, End M)
    (step : ∀ M, p (T.obj M) = T.map (p M)) (M : A) (m : ℕ) :
    p ((Epow T m).obj M) = (Epow T m).map (p M) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (step _).trans (congrArg T.map ih)

private lemma commuteImage [Abelian A] (p : ∀ M : A, End M)
    (nat : ∀ {M N} (u : M ⟶ N), u ≫ p N = p M ≫ u)
    (step : ∀ M, p (T.obj M) = T.map (p M)) (M : A) (m : ℕ) (e : End (Epow T m)) :
    p ((imageFunctor e).obj M) = (imageFunctor e).map (p M) := by
  apply (cancel_mono (image.ι (e.app M))).mp
  exact (nat (image.ι (e.app M))).symm.trans (newDots_image e _ _ (commutePow p step M m))
end

private lemma otherLast (Q : I → I → MvPolynomial (Fin 2) k) (j l : I) (hl : l ≠ j)
    {δ : Multiset I} (h : {j} + β = δ) (d : ℕ) :
    dotCoeff k Q (cyc k κ) δ (singleColour l) d * lastEmb Q (cyc k κ) j h 1 =
      lastEmb Q (cyc k κ) j h (dotCoeff k Q (cyc k κ) β (singleColour l) d) := by
    rw [dotCoeff_lastEmb, show singleColour l j = 0 from ite_eq_right hl.symm, pow_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · simp
    · intro p hp hne
      simp only [Finset.mem_range] at hp
      simp [coeff_one, show d - p ≠ 0 by omega]

private lemma colourOtherGen (j l : I) (hl : l ≠ j)
    (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) (d : ℕ)
    (y : I → ℤ) (b : WeightBlocks RD (wt κ) (y - RD.iX j)) (m : M _ b) :
    let h := sub_add_cancel y (RD.iX j)
    let c := blockSucc RD (wt κ) j h b
    let t := blockGen Q (cyc k κ) RD (wt κ) j h b (M _) m
    dotCoeff k Q (cyc k κ) c.val (singleColour l) d • t =
      ((G j).map (colour hQ hQlin l d M) y c).hom t := by
  dsimp only
  let x := y - RD.iX j
  let h := sub_add_cancel y (RD.iX j)
  let c := blockSucc RD (wt κ) j h b
  let φ := lastEmb Q (cyc k κ) j (β := b.val) (δ := c.val) rfl
  let t := blockGen Q (cyc k κ) RD (wt κ) j h b (M x) m
  have ht : φ 1 • t = t := by
    unfold t blockGen
    erw [← map_smul, smul_tmul_unitGen, one_smul]
    rfl
  have he := otherLast (κ := κ) Q j l hl (β := b.val) (δ := c.val) rfl d
  have hsm := congrArg (fun r : B c.val => r • t) he
  rw [mul_smul, ht] at hsm
  refine hsm.trans ?_
  symm
  refine (blockι_map_apply (blockSucc RD (wt κ) j h)
    (R := fun b : WeightBlocks RD (wt κ) y => B b.val)
    (indBlock Q (cyc k κ) RD (wt κ) j h) (colour hQ hQlin l d M x) (d := c) ⟨b, rfl⟩
    (Ind.tmul (unitGen φ) m)).trans ?_
  erw [ind_map_tmul]
  erw [← smul_tmul_unitGen, map_smul]
  rfl

private lemma colourOther (j l : I) (hl : l ≠ j) (d : ℕ)
    (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) :
    colour hQ hQlin l d ((G j).obj M) = (G j).map (colour hQ hQlin l d M) := by
  funext y δ
  apply biproduct.hom_ext'
  rintro ⟨b, rfl⟩
  apply ModuleCat.hom_ext
  apply genExt
  intro m
  exact colourOtherGen hQ hQlin j l hl M d y b m

/-- Paper `prop:splitting` and `prop:neighbour`. Restricting strands of another
colour transports the series through the divided summand. -/
theorem colour_dividedE_of_ne (j l : I) (hl : l ≠ j) (m d : ℕ)
    (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) :
    colour hQ hQlin l d ((dividedE Q (cyc k κ) RD (wt κ) j m).obj M) =
      (dividedE Q (cyc k κ) RD (wt κ) j m).map (colour hQ hQlin l d M) :=
  commuteImage (colour hQ hQlin l d) (colourNat hQ hQlin l d)
    (commuteRight (indRes Q (cyc k κ) RD (wt κ) j) (colour hQ hQlin l d)
      (colourNat hQ hQlin l d) (colourOther hQ hQlin j l hl d)) M m
    ((restrictionData Q (cyc k κ) RD (wt κ) j).γ (k := ℤ) m
      ⟨NilHecke.idemNH ℤ m, NilHecke.idemNH_mem⟩)

end
end KleshchevMartin
