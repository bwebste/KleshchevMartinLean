/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.Truncation
import KleshchevMartin.Crystal.Basic
import KleshchevMartin.Bubbles.NilHecke

/-! # New-strand coefficients in `cor:new-dots`

At the bottom of a string, the truncation relation (`lem:truncation`) and the
nilHecke identity (`lem:nilhecke`) identify the coefficients on divided induction
with the induced clockwise bubbles. -/

open Categorification Categorification.KLR Categorification.KLR.CyclotomicAction
open CategoryTheory Bicategory Limits Categorification.TwoRep
open Categorification.KL3.Diagram QuantumGroup Polynomial

namespace KleshchevMartin
open KleshchevMartin.DividedPowers Sl2
noncomputable section
universe u v w u₁
variable {I : Type u} [DecidableEq I] {k : Type v} [CommRing k] [Nontrivial k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → k[X]}
  (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))


variable (j : I) {β : Multiset I}
  (M : ModuleCat.{max (max u v) w} (CycKLR k Q a β))

local notation "μ" => blockWeight RD Λ β
local notation "Hj" => RD.pair (RD.iY j) μ
local notation "P" => Crystal.restrictPow RD Λ j M 0

/-- Paper `cor:new-dots`, for use in `prop:neighbour`. Compare coefficients after
including the divided power into ordinary induction. The Sl2 dot is the negative
of the dot in `truncation_dot`, hence the plus in each factor. -/
def NewDots : Prop :=
  IsZero ((globalF Q a RD Λ j (sub_add_cancel μ _)).obj.obj (P μ)) →
  ∀ q : ℕ, (q : ℤ) = -Hj →
  let D := inductionData.{u,v,w,u₁} Q a RD Λ j
  let F := dividedF.{u,v,w,u₁} Q a RD Λ j q
  let e := (D.γ (k := ℤ) q ⟨NilHecke.idemNH ℤ q, NilHecke.idemNH_mem⟩).app P
  let b : ℕ → End P := fun d x =>
    (cycBubble.{u,v,w} hQ hlead ha RD Λ hΛ hdeg x
      (cwL RD k x j (RD.pair (RD.iY j) x - 1 + d))).hom.app (P x)
  let y : Fin q → End ((Epow (induction Q a RD Λ j) q).obj P) :=
    fun i => (D.xE q i).app P
  ∀ d : ℕ, d ≤ q →
    image.ι e ≫ (((List.finRange q).map fun i => X + Polynomial.C (y i)).prod.coeff (q - d) :
      End ((Epow (induction Q a RD Λ j) q).obj P)) = F.map (b d) ≫ image.ι e

section
variable {A : Type*} [Category* A] [Abelian A] {G : A ⥤ A}

/-- Descent in paper `cor:new-dots`. An operator equal to an induced coefficient
preserves the image of every natural endomorphism of the induction power. -/
theorem newDots_image (e : End G) {N : A} (b : End N) (z : End (G.obj N))
    (hz : z = G.map b) :
    image.ι (e.app N) ≫ z = (imageFunctor e).map b ≫ image.ι (e.app N) := by
  subst z
  exact (image.map_homMk'_ι (k := e.app N) (l := e.app N) (m := G.map b) (n := G.map b) (e.naturality b)).symm

end

section
variable {A : Type*} [Category* A] [Preadditive A] {G : A ⥤ A} [G.Additive]

private def negDotPow {N : A} (x : End N) (n : ℕ) : End N := (-x) ^ n

/-- Paper `cor:new-dots`. Transport a polynomial relation on the innermost
strand through any number of additional inductions. -/
theorem newDots_iterate (D : NilHeckeData G) (N : A) (b : ℕ → End N) (q : ℕ)
    (h : ∑ d ∈ Finset.range (q + 1), G.map (b d) ≫
      negDotPow (D.X.app N) (q - d) = 0) (r : ℕ) :
    ∑ d ∈ Finset.range (q + 1), (Epow G (r + 1)).map (b d) ≫
      negDotPow ((D.xE (r + 1) 0).app N) (q - d) = 0 := by
  induction r with
  | zero =>
    rw [D.xE_succ_self]
    exact h
  | succ r ih =>
    have t := congrArg G.map ih
    rw [G.map_sum, G.map_zero] at t
    rw [D.xE_succ_of_lt (Nat.zero_lt_succ r)]
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) t
    rw [G.map_comp]
    unfold negDotPow
    let x : End ((Epow G (r + 1)).obj N) := (D.xE (r + 1) 0).app N
    have hp := map_pow (G.mapEnd _) (-x) (q - d)
    dsimp only [x] at hp
    simp only [Functor.mapEnd_apply] at hp
    rw [hp]
    exact congrArg (fun z : End (G.obj ((Epow G (r + 1)).obj N)) =>
      G.map ((Epow G (r + 1)).map (b d)) ≫ z ^ (q - d)) (G.map_neg (f := x)).symm

end

open scoped ZeroObject
omit [Nontrivial k] in
private theorem offWeight (x : Xw) (hx : x ≠ μ) : IsZero (P x) := by
  apply (IsZero.iff_id_eq_zero _).2
  funext δ
  refine (IsZero.iff_id_eq_zero (P x δ)).1 ?_
  have hn : β ≠ δ.val := fun e => hx (δ.property.symm.trans (congrArg _ e.symm))
  change IsZero (if e : β = δ.val then e ▸ M else
    (0 : ModuleCat.{max (max u v) w} (CycKLR k Q a δ.val)))
  rw [dite_eq_right hn]
  exact isZero_zero _

omit [Nontrivial k] in
/-- Central coefficients for the polynomial in paper `cor:new-dots`. -/
def newDotsCoeff (d : ℕ) : Subring.center (End P) :=
  ⟨fun x => (cycBubble.{u,v,w} hQ hlead ha RD Λ hΛ hdeg x
    (cwL RD k x j (RD.pair (RD.iY j) x - 1 + d))).hom.app (P x),
    Subring.mem_center_iff.mpr fun g => funext fun x =>
      ((cycBubble.{u,v,w} hQ hlead ha RD Λ hΛ hdeg x
        (cwL RD k x j (RD.pair (RD.iY j) x - 1 + d))).hom.naturality (g x)).symm⟩

local notation "B" => newDotsCoeff hQ hlead ha RD Λ hΛ hdeg j M

omit [Nontrivial k] in
theorem newDotsCoeff_zero
    (h : IsZero ((globalF Q a RD Λ j (sub_add_cancel μ _)).obj.obj (P μ))) :
    B 0 = 1 := by
  apply Subtype.ext
  funext x
  by_cases hx : x = μ
  · subst x
    exact (truncation_bubbles hQ hlead ha RD Λ hΛ hdeg j β (P μ) h).1
  · exact (offWeight RD Λ j M x hx).eq_of_src _ _

omit [Nontrivial k] in
private theorem componentRelation
    (h : IsZero ((globalF Q a RD Λ j (sub_add_cancel μ _)).obj.obj (P μ)))
    (q : ℕ) (hq : (q : ℤ) = -Hj) (x y : Xw) (e : x + RD.iX j = y) :
    ∑ d ∈ Finset.range (q + 1),
      (globalE Q a RD Λ j e).obj.map ((B d).val x) ≫
        negDotPow (-((globalDot Q a RD Λ j e).hom.app (P x) : End _)) (q - d) = 0 := by
  by_cases hx : x = μ
  · subst x
    have ey := e.symm.trans (up_weight μ j)
    cases ey
    have t := truncation_dot hQ hlead ha RD Λ hΛ hdeg j β (P μ) h
    rw [show (-Hj + 1).toNat = q + 1 by omega] at t
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) t
    rw [show (-Hj - (d : ℤ)).toNat = q - d by omega]
    refine congrArg (fun z => (globalE Q a RD Λ j (up_weight μ j)).obj.map ((B d).val μ) ≫ z) ?_
    unfold negDotPow
    rw [neg_neg]
    generalize q - d = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact congrArg (fun z => z ≫ (globalDot Q a RD Λ j (up_weight μ j)).hom.app (P μ)) ih
  · exact ((globalE Q a RD Λ j e).obj.map_isZero (offWeight RD Λ j M x hx)).eq_of_src _ _

omit [Nontrivial k] in
/-- First-strand relation on ordinary induction in paper `cor:new-dots`. -/
theorem newDots_relation
    (h : IsZero ((globalF Q a RD Λ j (sub_add_cancel μ _)).obj.obj (P μ)))
    (q : ℕ) (hq : (q : ℤ) = -Hj) :
    ∑ d ∈ Finset.range (q + 1), (induction Q a RD Λ j).map (B d).val ≫
      negDotPow ((inductionData Q a RD Λ j).X.app P) (q - d) = 0 := by
  funext y
  let N := (induction Q a RD Λ j).obj P
  let ev : End N →+* End (N y) :=
    { toFun := fun f => f y
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let term : ℕ → End N := fun d => (induction Q a RD Λ j).map (B d).val ≫
    negDotPow ((inductionData Q a RD Λ j).X.app P) (q - d)
  refine (map_sum ev term (Finset.range (q + 1))).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
    (componentRelation hQ hlead ha RD Λ hΛ hdeg j M h q hq _ y (sub_add_cancel y _))
  let z : End N := (inductionData Q a RD Λ j).X.app P
  have hp := map_pow ev (-z) (q - d)
  rw [map_neg] at hp
  exact congrArg (fun t : End (N y) => ev ((induction Q a RD Λ j).map (B d).val) ≫ t) hp

section
variable {A : Type*} [Category* A] [Preadditive A] {G : A ⥤ A} [G.Additive]

private theorem powAdditive (G : A ⥤ A) [G.Additive] (q : ℕ) : (Epow G q).Additive := by
  induction q with
  | zero => exact inferInstanceAs (𝟭 A).Additive
  | succ q ih => exact inferInstanceAs (Epow G q ⋙ G).Additive

private theorem dotZero (N : A) (h : IsZero N) (q : ℕ)
    (z : End ((Epow G q).obj N)) (b : End N) :
    z = (Epow G q).map b :=
  have := powAdditive G q
  ((Epow G q).map_isZero h).eq_of_src _ _

private theorem dotEmpty (N : A) (y : Fin 0 → End N) (b : End N) (hb : b = 1) :
    ((List.finRange 0).map fun i => X + Polynomial.C (y i)).prod.coeff 0 = b := by
  simp [hb]

end

section
variable {R : Type*} [CommRing R]

private def dotPoly (b : ℕ → R) (q : ℕ) : R[X] :=
  ∑ d ∈ Finset.range (q + 1), Polynomial.C (b d) * X ^ (q - d)

private theorem dotCoeff (b : ℕ → R) (q n : ℕ) (hn : n ≤ q) :
    (dotPoly b q).coeff (q - n) = b n := by
  rw [dotPoly, finsetSum_coeff, Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · simp
  · intro m hm hmn
    simp only [Finset.mem_range] at hm
    simp [show q - n ≠ q - m by omega]

private theorem dotMonic [Nontrivial R] (b : ℕ → R) (hb : b 0 = 1) (q : ℕ) :
    (dotPoly b q).Monic ∧ (dotPoly b q).natDegree = q := by
  have hc : (dotPoly b q).coeff q = 1 := (dotCoeff b q 0 (Nat.zero_le _)).trans hb
  have hl : (dotPoly b q).natDegree ≤ q := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [dotPoly, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m _
    simp [show n ≠ q - m by omega]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one q hl hc,
    natDegree_eq_of_le_of_coeff_ne_zero hl (hc ▸ one_ne_zero)⟩

end

section
open KLRAlgebra KLR.NilHecke
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
  {m : ℕ} {X' : Fin m → S} {D : ℕ → S} (hF : IsNilHeckeFamily m X' D)

-- Adapted from Ellis's `genB_rel` and `liftR` in `Categorification.KLR.Examples.NilHecke`.
-- We need the quotient presentation directly since R need not be a domain.
private abbrev νm (m : ℕ) : Multiset Unit := Multiset.replicate m ()

private theorem card_νm (m : ℕ) : Multiset.card (νm m) = m := Multiset.card_replicate m ()

private noncomputable def dotGen (X' : Fin m → S) (D : ℕ → S) : Gen (νm m) → S
  | .idem _ => 1
  | .dot a => X' (Fin.cast (card_νm m) a)
  | .cross j => D j

include hF in
private theorem dotGen_rel ⦃a b : FreeAlgebra R (Gen (νm m))⦄ (h : Rel R (nhQ R) (νm m) a b) :
    FreeAlgebra.lift R (dotGen X' D) a = FreeAlgebra.lift R (dotGen X' D) b := by
  have : Unique (Seq (νm m)) := Seq.uniqueOfForall (i := ()) fun _ _ => rfl
  have hl : ∀ (t : Seq (νm m)) (a b : Fin (Multiset.card (νm m))), t.lbl a = t.lbl b :=
    fun _ _ _ => rfl
  cases h with
  | idem_mul s t =>
    rw [ite_eq_left (Subsingleton.elim s t)]; simp [fe, dotGen]
  | idem_sum => simp [fe, dotGen]
  | dot_idem a t => simp [fe, fx, dotGen]
  | cross_idem j t => simp [fe, fψ, dotGen]
  | cross_zero j h =>
    simp only [fψ, FreeAlgebra.lift_ι_apply, dotGen, map_zero]
    exact hF.d_zero j (by rw [card_νm] at h; exact h)
  | dot_dot a b => simp only [fx, map_mul, FreeAlgebra.lift_ι_apply, dotGen]; exact hF.x_comm _ _
  | cross_cross j l h =>
    simp only [fψ, map_mul, FreeAlgebra.lift_ι_apply, dotGen]; exact hF.d_comm j l h
  | dot_cross a j h₁ h₂ =>
    simp only [fx, fψ, map_mul, FreeAlgebra.lift_ι_apply, dotGen]
    exact (hF.d_x_comm j _ h₁ h₂).symm
  | dot_cross_left j h t =>
    rw [ite_eq_left (hl t _ _)]
    simp only [fx, fψ, fe, map_mul, map_sub, FreeAlgebra.lift_ι_apply, dotGen, mul_one]
    exact hF.x_d_sub j (by rw [card_νm] at h; exact h)
  | dot_cross_right j h t =>
    rw [ite_eq_left (hl t _ _)]
    simp only [fx, fψ, fe, map_mul, map_sub, FreeAlgebra.lift_ι_apply, dotGen, mul_one]
    exact hF.d_x_sub j (by rw [card_νm] at h; exact h)
  | cross_sq j h t =>
    rw [ite_eq_left (hl t _ _)]
    simp only [fψ, fe, map_mul, FreeAlgebra.lift_ι_apply, dotGen, mul_one, map_zero]
    exact hF.d_sq j
  | braid j h t =>
    rw [ite_eq_right (fun c => c.2 (hl t _ _))]
    simp only [fψ, fe, map_mul, map_sub, FreeAlgebra.lift_ι_apply, dotGen, mul_one, map_zero]
    exact sub_eq_zero.2 (hF.braid j)

/-- The algebra map out of `R(m i)` (labels in a one-point set) determined by a nilHecke
family. -/
private noncomputable def liftR : KLRAlgebra R (nhQ R) (νm m) →ₐ[R] S :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (dotGen X' D), fun _ _ h => dotGen_rel hF h⟩

private theorem liftR_mk (a : FreeAlgebra R (Gen (νm m))) :
    liftR hF (mk R (nhQ R) (νm m) a) = FreeAlgebra.lift R (dotGen X' D) a :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _


private theorem liftR_x (i : Fin m) :
    liftR (R := R) hF (x ⟨i, by simp [νm]⟩) = X' i := by
  rw [x, liftR_mk, fx, FreeAlgebra.lift_ι_apply]
  rfl

end

section
variable {A : Type*} [Category* A] [Preadditive A] {G : A ⥤ A}

private def induced (G : A ⥤ A) [G.Additive] (N : A) :
    Subring.center (End N) →+* End (G.obj N) where
  toFun b := G.map b.val
  map_one' := G.map_id _
  map_mul' b c := G.map_comp c.val b.val
  map_zero' := G.map_zero _ _
  map_add' b c := G.map_add (f := b.val) (g := c.val)

private theorem actionExists (D : NilHeckeData G) [G.Additive] (N : A) (q : ℕ) :
    ∃ φ : NH (Subring.center (End N)) q →+* End ((Epow G q).obj N),
      (∀ b : Subring.center (End N), φ (algebraMap (Subring.center (End N)) _ b) = (Epow G q).map b.val) ∧
      ∀ i : Fin q, φ (KLRAlgebra.x ⟨i, by simp⟩) = -((D.xE q i).app N : End _) := by
  let := powAdditive G q
  let R := Subring.center (End N)
  let ρ := induced (Epow G q) N
  let S := Subring.centralizer (Set.range ρ)
  let σ : R →+* S := ρ.codRestrict S fun b => Subring.mem_centralizer_iff.mpr (by
    rintro _ ⟨c, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm])
  let : Algebra R S := σ.toAlgebra' fun c x =>
    Subtype.ext (Subring.mem_centralizer_iff.mp x.property _ ⟨c, rfl⟩)
  let ev : End (Epow G q) →+* S :=
    { toFun := fun t => ⟨t.app N, Subring.mem_centralizer_iff.mpr (by
        rintro _ ⟨b, rfl⟩
        exact (t.naturality b.val).symm)⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have h := D.isNilHeckeFamily q
  have hf : KLR.NilHecke.IsNilHeckeFamily q (fun i => -ev (D.xE q i))
      (fun l => -ev (D.τE q l)) := by
    constructor
    · intro a b
      simpa only [map_mul, map_one, map_zero, map_sub, neg_mul, mul_neg, neg_neg, neg_inj] using
        congrArg ev (h.x_comm a b)
    · intro l a u v
      simpa only [map_mul, map_one, map_zero, map_sub, neg_mul, mul_neg, neg_neg, neg_inj] using
        congrArg ev (h.d_x_comm l a u v)
    · intro l m u
      simpa only [map_mul, map_one, map_zero, map_sub, neg_mul, mul_neg, neg_neg, neg_inj] using
        congrArg ev (h.d_comm l m u)
    · intro l
      simpa only [map_mul, map_one, map_zero, map_sub, neg_mul, mul_neg, neg_neg, neg_inj] using
        congrArg ev (h.d_sq l)
    · intro l
      simpa only [map_mul, map_one, map_zero, map_sub, neg_mul, mul_neg, neg_neg, neg_inj] using
        congrArg ev (h.braid l)
    · intro l u
      simpa only [map_mul, map_one, map_zero, map_sub, neg_mul, mul_neg, neg_neg, neg_inj] using
        congrArg ev (h.x_d_sub l u)
    · intro l u
      simpa only [map_mul, map_one, map_zero, map_sub, neg_mul, mul_neg, neg_neg, neg_inj] using
        congrArg ev (h.d_x_sub l u)
    · intro l u
      simp [h.d_zero l u]
  let ψ := liftR (R := R) hf
  refine ⟨S.subtype.comp ψ.toRingHom, fun b => ?_, fun i => ?_⟩
  · exact congrArg S.subtype (ψ.commutes b)
  · exact congrArg S.subtype (liftR_x (R := R) hf i)

end

section
variable {R S : Type*} [CommRing R] [Nontrivial R] [Ring S]

private theorem dotTransfer (r : ℕ) (b : ℕ → R) (hb : b 0 = 1)
    (y : Fin (r + 1) → S) (ρ : R →+* S) (φ : NH R (r + 1) →+* S)
    (hs : ∀ c : R, φ (algebraMap R _ c) = ρ c)
    (hx : ∀ i : Fin (r + 1), φ (KLRAlgebra.x ⟨i, by rw [Multiset.card_replicate]; exact i.isLt⟩) = -y i)
    (hr : ∑ d ∈ Finset.range (r + 1 + 1), (-y 0) ^ (r + 1 - d) * ρ (b d) = 0)
    (d : ℕ) (hd : d ≤ r + 1) :
    ((List.finRange (r + 1)).map fun i => X + Polynomial.C (y i)).prod.coeff
      (r + 1 - d) = ρ (b d) := by
  have hk : nhIdeal (r + 1) (dotPoly b (r + 1)) ≤ TwoSidedIdeal.ker φ := by
    apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨h, rfl⟩
    apply (TwoSidedIdeal.mem_ker φ).mpr
    rw [dotPoly, map_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) hr
    rw [mul_comm, map_mul, map_pow, aeval_X, aeval_C, map_mul, map_pow, hs, ← hx 0]
    rfl
  obtain ⟨hm, hn⟩ := dotMonic b hb (r + 1)
  have t := (TwoSidedIdeal.mem_ker φ).mp
    (hk (nilhecke R (r + 1) _ hm hn (r + 1 - d)))
  rw [coeff_sub, map_sub, sub_eq_zero, coeff_map, dotCoeff b _ _ hd, hs,
    ← coeff_map, Polynomial.map_list_prod, List.map_map] at t
  simpa only [Function.comp_def, Polynomial.map_sub, map_X, map_C, hx, map_neg,
    sub_neg_eq_add] using t

end

section
variable {A : Type*} [Category* A] [Preadditive A] {G : A ⥤ A} [G.Additive]

private theorem dotOrdinary (D : NilHeckeData G) (N : A) (b : ℕ → Subring.center (End N))
    (hb : b 0 = 1) (q : ℕ)
    (h : ∑ d ∈ Finset.range (q + 1), G.map (b d).val ≫
      negDotPow (D.X.app N) (q - d) = 0) (d : ℕ) (hd : d ≤ q) :
    let y : Fin q → End ((Epow G q).obj N) := fun i => (D.xE q i).app N
    (((List.finRange q).map fun i => X + Polynomial.C (y i)).prod.coeff (q - d) :
      End ((Epow G q).obj N)) = (Epow G q).map (b d).val := by
  dsimp only
  by_cases hz : IsZero N
  · exact dotZero N hz q _ _
  cases q with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hd
    exact dotEmpty N _ _ (congrArg Subtype.val hb)
  | succ r =>
    let : Nontrivial (Subring.center (End N)) :=
      ⟨1, 0, fun e => hz ((IsZero.iff_id_eq_zero N).mpr (congrArg Subtype.val e))⟩
    let := powAdditive G (r + 1)
    obtain ⟨φ, hs, hx⟩ := actionExists D N (r + 1)
    exact dotTransfer (S := End ((Epow G (r + 1)).obj N)) r b hb (fun i => (D.xE (r + 1) i).app N)
      (induced (Epow G (r + 1)) N) φ hs hx
      (newDots_iterate D N (fun l => (b l).val) (r + 1) h r) d hd

end

omit [Nontrivial k] in
/-- Paper `cor:new-dots`. The coefficients on the divided power are the
induced clockwise bubbles at the bottom of the string. -/
theorem newDots : NewDots hQ hlead ha RD Λ hΛ hdeg j M := by
  intro h q hq D F e b y d hd
  exact newDots_image (D.γ (k := ℤ) q ⟨NilHecke.idemNH ℤ q, NilHecke.idemNH_mem⟩)
    (b d) _ (dotOrdinary D P B (newDotsCoeff_zero hQ hlead ha RD Λ hΛ hdeg j M h)
      q (newDots_relation hQ hlead ha RD Λ hΛ hdeg j M h q hq) d hd)

end
end KleshchevMartin
