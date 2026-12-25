/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.DividedSeries

/-! # Transport of the series in `prop:neighbour`

We use the bubble formula (`lem:bubble`) and the new-strand coefficients
(`cor:new-dots`) to compute the series after extremal divided induction. -/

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

private lemma dotAdd (Q : I → I → MvPolynomial (Fin 2) k) (β : Multiset I)
    (u v : I → ℕ) (d : ℕ) :
    dotCoeff k Q (cyc k κ) β (u + v) d =
      ∑ p ∈ Finset.range (d + 1),
        dotCoeff k Q (cyc k κ) β u p * dotCoeff k Q (cyc k κ) β v (d - p) := by
  unfold dotCoeff
  simp only [← map_mul, ← map_sum]
  apply congrArg
  apply congrArg
  funext s
  have e : dotFactor k s (u + v) = dotFactor k s u * dotFactor k s v := by
    simp only [dotFactor, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_apply]

variable [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]

private lemma eraseInactive (E : SelfExtension f g) (i : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (u v : I → ℕ) (hv : v i = 0) (d : ℕ) (x : X) :
    dotCoeff k Q (cyc k κ) β (u + v) d • x = dotCoeff k Q (cyc k κ) β u d • x := by
  by_cases he : v = 0
  · rw [he, add_zero]
  obtain ⟨l, hl⟩ := Function.ne_iff.mp he
  change v l ≠ 0 at hl
  have hli : l ≠ i := by rintro rfl; contradiction
  let w := v - singleColour l
  have hw : w + singleColour l = v := by
    funext b
    by_cases hb : b = l
    · subst b
      simp [w, singleColour]; omega
    · simp [w, singleColour, hb]
  have wi : w i = 0 := by simp [w, hv]
  rw [← hw, ← add_assoc, dotAdd, Finset.sum_smul,
    Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [mul_smul, singleAction hQ hQlin E, hz l hli]
    simpa using eraseInactive E i hz u w wi d x
  · intro p hp hne
    simp only [Finset.mem_range] at hp
    rw [mul_smul, singleAction hQ hQlin E, hz l hli]
    simp [show d - p ≠ 0 by omega]
termination_by ∑ l, v l
decreasing_by
  apply Finset.sum_lt_sum
  · intro b _
    exact Nat.sub_le _ _
  · exact ⟨l, Finset.mem_univ _, by simp [singleColour]; omega⟩

private lemma inactiveAction (E : SelfExtension f g) (i : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (v : I → ℕ) (hv : v i = 0) (d : ℕ) (x : X) :
    dotCoeff k Q (cyc k κ) β v d • x = if d = 0 then x else 0 := by
  have e := eraseInactive hQ hQlin E i hz 0 v hv d x
  rw [zero_add] at e
  rw [e]
  have he : (fun s : Seq β => (dotFactor k s 0).coeff d) =
      (if d = 0 then 1 else 0 : Seq β → MvPolynomial (Fin β.card) k) := by
    by_cases hd : d = 0 <;> funext s <;> simp [dotFactor, coeff_one, hd]
  rw [dotCoeff, he]
  split <;> simp

open QuantumGroup Categorification.KL3.Diagram
local notation "μ" => blockWeight RD (wt κ) β

private lemma bubbleAction (E : SelfExtension f g) (i j : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (d : ℕ)
    (V : weightSpace.{0,v,0} Q (cyc k κ) RD (wt κ) μ) (hV : V ⟨β, rfl⟩ = X)
    (x : V ⟨β, rfl⟩) :
    ((cycBubble.{0,v,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg μ
      (cwL RD k μ j (RD.pair (RD.iY j) μ - 1 + d))).hom.app V ⟨β, rfl⟩).hom x =
      dotCoeff k Q (cyc k κ) β (singleColour i) d • x := by
  subst X
  let G := SimpleGraph.cycleGraph (n + 3)
  change (CartanDatum.ofGraph G).dot i j = -1 at hadj
  have hij : i ≠ j := by
    rintro rfl
    simp [CartanDatum.ofGraph] at hadj
  have hji : RD.pair (RD.iY j) (RD.iX i) = -1 :=
    (CartanDatum.ofGraph G).symm j i |>.trans hadj
  let v : I → ℕ := fun l => if l = j then 0 else (-RD.pair (RD.iY j) (RD.iX l)).toNat
  have vi : v i = 1 := by simp [v, hij, hji]
  have e : singleColour i + (v - singleColour i) = v := by
    funext l
    by_cases h : l = i <;> simp [singleColour, h, vi]
  have t := eraseInactive hQ hQlin E i hz (singleColour i) (v - singleColour i)
    (by simp [vi, singleColour]) d x
  rw [e] at t
  refine Eq.trans ?_ ((bubble.{0,v,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ)
    hdeg κ (cyc_eq k κ) AffineA.hsl hQlin j β V d x).trans t)
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [inactiveAction hQ hQlin E i hz _ (ite_eq_right hij)]
    simp
  · intro p hp hne
    simp only [Finset.mem_range] at hp
    rw [inactiveAction hQ hQlin E i hz _ (ite_eq_right hij)]
    simp [show d - p ≠ 0 by omega]
    exact LinearMap.map_zero _

open InductionAlong

private lemma resZero {A R U V : Type*} [Ring A] [Ring R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (φ : A →ₙ+* R) {u : U →ₗ[R] V} {w : V →ₗ[R] U}
    (e : SelfExtension u w) (h : Subsingleton (Res φ U)) : Subsingleton (Res φ V) := by
  have kill (x : U) (hx : φ 1 • x = x) : x = 0 :=
    congrArg Subtype.val (h.elim (⟨x, hx⟩ : fixedSub φ U) 0)
  have all (x : fixedSub φ V) : x = 0 := by
    have he : φ 1 • x.val = x.val := x.property
    have hw : w x.val = 0 := kill _ (by rw [← map_smul, he])
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (e.exact.symm ▸
      (LinearMap.mem_ker.mpr hw : x.val ∈ LinearMap.ker w) : x.val ∈ LinearMap.range u)
    have h0 := kill y (e.inj (by rw [map_smul, hy, he]))
    exact Subtype.ext (hy.symm.trans (by rw [h0, map_zero]; rfl))
  exact ⟨fun x y => (all x).trans (all y).symm⟩

local notation "P" => restrictPow RD (wt κ) 0 X 0

omit [IsSimpleModule (B β) D] in
private lemma resPlaced (E : SelfExtension f g) {x : I → ℤ} (c : WeightBlocks RD (wt κ) x)
    {A : Type v} [Ring A] (φ : A →ₙ+* B c.val) (hc : β = c.val)
    (h : Subsingleton (Res φ (restrictPow RD (wt κ) 0 D 0 x c))) :
    Subsingleton (Res φ (P x c)) := by
  subst β
  rw [restrictPow_zero_self] at h ⊢
  exact resZero φ E h

omit [IsSimpleModule (B β) D] in
private lemma bottom (E : SelfExtension f g) (j : I) (hj : eps RD (wt κ) j D = 0) :
    IsZero ((globalF Q (cyc k κ) RD (wt κ) j (sub_add_cancel μ _)).obj.obj (P μ)) := by
  let S := Functor.pi (fun x => (globalF.{0,v,0} Q (cyc k κ) RD (wt κ) j (sub_add_cancel x _)).obj)
  let T := Pi.equivalenceOfEquiv (fun x => ∀ b : WeightBlocks RD (wt κ) x,
    ModuleCat.{v} (B b.val)) (Equiv.subRight (RD.iX j))
  have h : IsZero (T.functor.obj (S.obj (restrictPow RD (wt κ) 0 D 0))) :=
    (eps_eq_zero_iff RD (wt κ) j D).mp hj
  have h0 := (T.inverse.map_isZero h).of_iso (T.unitIso.app (S.obj (restrictPow RD (wt κ) 0 D 0)))
  apply (IsZero.iff_id_eq_zero _).mpr
  funext b
  let c := blockSucc RD (wt κ) j (sub_add_cancel μ _) b
  let R := resBlock.{0,v,0} Q (cyc k κ) RD (wt κ) j (sub_add_cancel μ _) b c rfl
  have hd : IsZero (R.obj (restrictPow RD (wt κ) 0 D 0 μ c)) :=
    (IsZero.iff_id_eq_zero _).mpr (congrFun (congrFun ((IsZero.iff_id_eq_zero _).mp h0) μ) b)
  apply (IsZero.iff_id_eq_zero (R.obj (P μ c))).mp
  by_cases hc : β = c.val
  · exact ModuleCat.isZero_iff_subsingleton.mpr
      (resPlaced E c (lastEmb Q (cyc k κ) j (β := b.val) rfl) hc
        (ModuleCat.isZero_iff_subsingleton.mp hd))
  · apply R.map_isZero
    change IsZero (if e : β = c.val then e ▸ X else (0 : ModuleCat (B c.val)))
    rw [dite_eq_right hc]
    exact isZero_zero _



open Categorification.TwoRep Sl2
local notation "G" j => induction Q (cyc k κ) RD (wt κ) j
local notation "nhData" j => inductionData Q (cyc k κ) RD (wt κ) j
section
variable {A : Type*} [Category* A] [Preadditive A] {T : A ⥤ A} [T.Additive]

private def strands (L : NilHeckeData T) (N : A) (q : ℕ) :
    Polynomial (End ((Epow T q).obj N)) :=
  ((List.finRange q).map fun i : Fin q => Polynomial.X + (Polynomial.C (R := End ((Epow T q).obj N))) ((L.xE q i).app N :
    End ((Epow T q).obj N))).prod

private lemma strandsSucc (L : NilHeckeData T) (N : A) (q : ℕ) :
    strands L N (q+1) = (strands L N q).map (mapRing T _) *
      (Polynomial.X + (Polynomial.C (R := End (T.obj ((Epow T q).obj N)))) (L.X.app ((Epow T q).obj N))) := by
  unfold strands
  rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, Polynomial.map_list_prod, List.map_map, List.map_map]
  apply congrArg₂ (· * ·)
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Fin.val_castSucc, L.xE_succ_of_lt i.isLt,
      Polynomial.map_add, map_X, map_C]
    rfl
  · rw [Fin.val_last, L.xE_succ_self]
    rfl

private lemma strandStep (L : NilHeckeData T) (N : A) (q r : ℕ) :
    (strands L N (q+1)).coeff r =
      (if r = 0 then 0 else T.map ((strands L N q).coeff (r-1))) +
      (L.X.app ((Epow T q).obj N) ≫ T.map ((strands L N q).coeff r)) := by
  rw [strandsSucc]
  generalize strands L N q = f
  let M := (Epow T q).obj N
  change ((f.map (mapRing T M)) * (Polynomial.X +
    Polynomial.C (R := End (T.obj M)) (L.X.app M))).coeff r = _
  rw [mul_add, coeff_add, coeff_mul_C, coeff_map]
  cases r with
  | zero => rw [coeff_mul_X_zero, ite_eq_left rfl]; rfl
  | succ r => rw [coeff_mul_X, coeff_map, ite_eq_right (Nat.succ_ne_zero _)]; rfl

private lemma strandCoeffs (L : NilHeckeData T) (N : A) (p : ℕ → ∀ M : A, End M)
    (p0 : ∀ M, p 0 M = 1) (ps : ∀ M d, p (d+1) (T.obj M) =
      T.map (p (d+1) M) + (L.X.app M ≫ T.map (p d M)))
    (base : ∀ d, p (d+1) N = 0) (q : ℕ) :
    (∀ d r, d + r = q → p d ((Epow T q).obj N) = (strands L N q).coeff r) ∧
    (∀ d, q < d → p d ((Epow T q).obj N) = 0) ∧
    (∀ r, q < r → (strands L N q).coeff r = 0) := by
  induction q with
  | zero =>
    refine ⟨fun d r h => ?_, fun d h => ?_, fun r h => ?_⟩
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
      rw [p0]
      change (1 : End N) = (1 : Polynomial (End N)).coeff 0
      rw [coeff_one_zero]
    · cases d with
      | zero => omega
      | succ d => exact base d
    · change (1 : Polynomial (End N)).coeff r = 0
      simp [coeff_one, h.ne']
  | succ q ih =>
    let M := (Epow T q).obj N
    have step (d) : p (d+1) ((Epow T (q+1)).obj N) =
        T.map (p (d+1) M) + (L.X.app M ≫ T.map (p d M)) := ps M d
    refine ⟨fun d r h => ?_, fun d h => ?_, fun r h => ?_⟩
    · rw [strandStep]
      cases r with
      | zero =>
        obtain rfl : d = q+1 := by omega
        rw [step, ite_eq_left rfl, ih.2.1 (q+1) (by omega), ih.1 q 0 rfl, T.map_zero]
      | succ r =>
        rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]
        cases d with
        | zero =>
          rw [p0, ← ih.1 0 r (by omega), p0, ih.2.2 (r+1) (by omega), T.map_zero,
            Limits.comp_zero, add_zero]
          exact (T.map_id M).symm
        | succ d =>
          rw [step, ih.1 (d+1) r (by omega), ih.1 d (r+1) (by omega)]
    · cases d with
      | zero => omega
      | succ d =>
        rw [step, ih.2.1 _ (by omega), ih.2.1 _ (by omega), T.map_zero, Limits.comp_zero, add_zero]
        rfl
    · cases r with
      | zero => omega
      | succ r =>
        rw [strandStep, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel,
          ih.2.2 r (by omega), ih.2.2 (r+1) (by omega), T.map_zero,
          Limits.comp_zero, add_zero]
        rfl
end

private def bubblesOn (j : I) (X : ModuleCat.{v} (B β)) (d : ℕ) :
    End (restrictPow RD (wt κ) 0 X 0) :=
  fun x => (cycBubble.{0,v,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg x
    (cwL RD k x j (RD.pair (RD.iY j) x - 1 + d))).hom.app (restrictPow RD (wt κ) 0 X 0 x)

private lemma bubbleComponent (E : SelfExtension f g) (i j : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (d : ℕ)
    (V : weightSpace.{0,v,0} Q (cyc k κ) RD (wt κ) μ) (hV : V ⟨β, rfl⟩ = X) :
    (cycBubble.{0,v,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg μ
      (cwL RD k μ j (RD.pair (RD.iY j) μ - 1 + d))).hom.app V ⟨β, rfl⟩ =
      colourMap hQ hQlin i d (V ⟨β, rfl⟩) := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (bubbleAction hQ hlead hdeg hQlin E i j hz hadj d V hV)

private lemma bubblePlaced (E : SelfExtension f g) (i j : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (d : ℕ) :
    bubblesOn hQ hlead hdeg j X d = colour hQ hQlin i d P := by
  funext x b
  by_cases h : β = b.val
  · have hx : x = μ := b.property.symm.trans (congrArg _ h.symm)
    subst x
    have hb : b = ⟨β, rfl⟩ := Subtype.ext h.symm
    subst b
    exact bubbleComponent hQ hlead hdeg hQlin E i j hz hadj d (P μ)
      (restrictPow_zero_self (x := μ) ⟨β, rfl⟩ X)
  · have z : IsZero (P x b) := by
      change IsZero (if e : β = b.val then e ▸ X else (0 : ModuleCat (B b.val)))
      rw [dite_eq_right h]
      exact isZero_zero _
    exact z.eq_of_src _ _

include hlead hdeg in
private lemma tailZero (E : SelfExtension f g) (i j : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (hj : eps RD (wt κ) j D = 0)
    (d : ℕ) (hd : -RD.pair (RD.iY j) μ < d) (hp : 0 < d) :
    blockSeries hQ hQlin E i d = 0 := by
  have he : bubblesOn hQ hlead hdeg j X d = 0 := by
    funext x
    by_cases hx : x = μ
    · subst x
      exact (truncation_bubbles hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ)
        hdeg j β (P μ) (bottom E j hj)).2 d hd
    · funext b
      have hn : β ≠ b.val := fun e => hx (b.property.symm.trans (congrArg _ e.symm))
      have z : IsZero (P x b) := by
        change IsZero (if e : β = b.val then e ▸ X else (0 : ModuleCat (B b.val)))
        rw [dite_eq_right hn]
        exact isZero_zero _
      exact z.eq_of_src _ _
  rw [bubblePlaced hQ hlead hdeg hQlin E i j hz hadj, colourPlaced hQ hQlin E,
    ite_eq_right hp.ne', zero_add] at he
  exact (smul_eq_zero.mp he).resolve_right (placedNu_ne_zero E)

private lemma powSmul (j : I) (q : ℕ)
    {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (u : End M) (c : k) :
    (Epow (G j) q).map (c • u) = c • (Epow (G j) q).map u := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (G j).map ((Epow (G j) q).map (c • u)) = _
    rw [ih]
    funext x
    exact (globalE Q (cyc k κ) RD (wt κ) j (sub_add_cancel x _)).obj.map_smul c _

private lemma imageSmul (j : I) (q : ℕ)
    {M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)} (u : End M) (c : k) :
    let T := dividedF Q (cyc k κ) RD (wt κ) j q
    T.map (c • u) = c • T.map u := by
  let e := (nhData j).γ (k := ℤ) q ⟨NilHecke.idemNH ℤ q, NilHecke.idemNH_mem⟩
  intro T
  apply (cancel_mono (image.ι (e.app M))).mp
  erw [Linear.smul_comp, ← newDots_image e u _ rfl, ← newDots_image e (c • u) _ rfl,
    powSmul, Linear.comp_smul]
  rfl

private lemma bubbleImage (E : SelfExtension f g) (i j : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (q d : ℕ) :
    let T := dividedF Q (cyc k κ) RD (wt κ) j q
    T.map (bubblesOn hQ hlead hdeg j X (d+1)) =
      blockSeries hQ hQlin E i (d+1) • T.map (placedMap g ≫ placedMap f) := by
  intro T
  rw [bubblePlaced hQ hlead hdeg hQlin E i j hz hadj, colourPlaced hQ hQlin E,
    ite_eq_right (Nat.succ_ne_zero d), zero_add]
  exact imageSmul j q _ _

private def dotIdentity (j : I) (q d : ℕ) (M : Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)) : Prop :=
    let T := dividedF Q (cyc k κ) RD (wt κ) j q
    let e := ((nhData j).γ (k := ℤ) q ⟨NilHecke.idemNH ℤ q, NilHecke.idemNH_mem⟩).app M
    let b : End M := fun x =>
      (cycBubble.{0,v,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg x
        (cwL RD k x j (RD.pair (RD.iY j) x - 1 + d))).hom.app (M x)
    let y : Fin q → End ((Epow (G j) q).obj M) := fun i => ((nhData j).xE q i).app M
    image.ι e ≫ (((List.finRange q).map fun i => Polynomial.X + Polynomial.C (y i)).prod.coeff
      (q-d) : End ((Epow (G j) q).obj M)) = T.map b ≫ image.ι e

omit [IsSimpleModule (B β) D] in
private lemma dotIdentityAtJ (E : SelfExtension f g) (j : I) (hj : eps RD (wt κ) j D = 0)
    (nd : NewDots.{0,v,0,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg j X)
    (q : ℕ) (hq : (q : ℤ) = -RD.pair (RD.iY j) μ) (d : ℕ) (hd : d ≤ q) :
    dotIdentity hQ hlead hdeg j q d (restrictPow RD (wt κ) j X 0) :=
  by
    have hb : IsZero ((globalF Q (cyc k κ) RD (wt κ) j (sub_add_cancel μ _)).obj.obj
        (restrictPow RD (wt κ) j X 0 μ)) := by
      rw [show restrictPow RD (wt κ) j X 0 = P from rfl]
      exact bottom E j hj
    have hh := nd hb q hq d hd
    unfold dotIdentity
    dsimp only at hh ⊢
    exact hh

omit [IsSimpleModule (B β) D] in
private lemma newDotsPlaced (E : SelfExtension f g) (j : I) (hj : eps RD (wt κ) j D = 0)
    (nd : NewDots.{0,v,0,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg j X)
    (q : ℕ) (hq : (q : ℤ) = -RD.pair (RD.iY j) μ) (d : ℕ) (hd : d ≤ q) :
    let T := dividedF Q (cyc k κ) RD (wt κ) j q
    let e := ((nhData j).γ (k := ℤ) q ⟨NilHecke.idemNH ℤ q, NilHecke.idemNH_mem⟩).app P
    image.ι e ≫ (strands (nhData j) P q).coeff (q-d) =
      T.map (bubblesOn hQ hlead hdeg j X d) ≫ image.ι e := by
  have h := dotIdentityAtJ hQ hlead hdeg E j hj nd q hq d hd
  rw [show restrictPow RD (wt κ) j X 0 = P from rfl] at h
  exact h

private lemma transportColour (E : SelfExtension f g) (i j : I)
    (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (hj : eps RD (wt κ) j D = 0)
    (nd : NewDots.{0,v,0,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg j X)
    (q : ℕ) (hq : (q : ℤ) = -RD.pair (RD.iY j) μ) (d : ℕ) :
    let T := dividedF Q (cyc k κ) RD (wt κ) j q
    colour hQ hQlin j (d+1) (T.obj P) =
      blockSeries hQ hQlin E i (d+1) • T.map (placedMap g ≫ placedMap f) := by
  intro T
  have hij : j ≠ i := by
    rintro rfl
    simp [RD, CartanDatum.ofGraph, Pi.evalAddMonoidHom] at hadj
  have base (r : ℕ) : colour hQ hQlin j (r+1) P = 0 := by
    rw [colourPlaced hQ hQlin E, hz j hij]
    simp
    rfl
  have t := strandCoeffs (nhData j) P (colour hQ hQlin j)
    (colourZero hQ hQlin j) (colourStep hQ hQlin j) base q
  let e := ((nhData j).γ (k := ℤ) q ⟨NilHecke.idemNH ℤ q, NilHecke.idemNH_mem⟩).app P
  apply (cancel_mono (image.ι e)).mp
  erw [← colourNat hQ hQlin j (d+1) (image.ι e)]
  by_cases hd : d+1 ≤ q
  · erw [t.1 (d+1) (q - (d+1)) (by omega)]
    refine (newDotsPlaced hQ hlead hdeg E j hj nd q hq (d+1) hd).trans ?_
    exact congrArg (fun u => u ≫ image.ι e)
      (bubbleImage hQ hlead hdeg hQlin E i j hz hadj q d)
  · erw [t.2.1 (d+1) (by omega), tailZero hQ hlead hdeg hQlin E i j hz hadj hj (d+1)
      (by omega) (by omega), zero_smul, Limits.zero_comp, Limits.comp_zero]
    rfl

/-- Presentation needed for paper prop:neighbour at the bottom of a j-string. -/
def InductionPresentation (Q : I → I → MvPolynomial (Fin 2) k) : Prop :=
  ∀ {γ : Multiset I} {U V : ModuleCat.{v} (CycKLR k Q (cyc k κ) γ)}
    [IsSimpleModule (CycKLR k Q (cyc k κ) γ) U]
    {u : U →ₗ[CycKLR k Q (cyc k κ) γ] V} {w : V →ₗ[CycKLR k Q (cyc k κ) γ] U},
    SelfExtension u w → ∀ j, eps RD (wt κ) j U = 0 →
    representedExtension (dividedF Q (cyc k κ) RD (wt κ) j (phi RD (wt κ) j U).toNat) u w
      (fun _ _ _ _ _ _ _ => True)

/-- Paper prop:neighbour, conditional on cor:new-dots and the common block
presentation of extremal divided induction. -/
theorem neighbour_of (hr : InductionPresentation (κ := κ) Q)
    (H : CrystalProperties κ Q hQ hlead hdeg hQlin) (E : SelfExtension f g)
    (i j : I) (hz : ∀ l, l ≠ i → blockSeries hQ hQlin E l = 0)
    (hi : blockSeries hQ hQlin E i ≠ 0)
    (hadj : RD.pair (RD.iY i) (RD.iX j) = -1) (hj : eps RD (wt κ) j D = 0)
    (nd : NewDots.{0,v,0,0} hQ hlead (AffineA.cyc_monic k κ) RD (wt κ) (AffineA.wt_cyc k κ) hdeg j X) :
    let q := phi RD (wt κ) j D
    (∀ r : ℕ, q < r → blockSeries hQ hQlin E i r = 0) ∧
    representedExtension (dividedF Q (cyc k κ) RD (wt κ) j q.toNat) f g
      (fun _ _ _ h _ _ E' => by
        letI := h
        exact blockSeries hQ hQlin E' j = blockSeries hQ hQlin E i) := by
  intro q
  have hq : q = -RD.pair (RD.iY j) μ := by
    simp only [q, phi, hj, Nat.cast_zero, zero_add, map_neg]
  have hn : 0 ≤ q := (H.h1 j β D inferInstance).1
  have bound (r : ℕ) (h : q < r) : blockSeries hQ hQlin E i r = 0 :=
    tailZero hQ hlead hdeg hQlin E i j hz hadj hj r (by omega) (by omega)
  refine ⟨bound, ?_⟩
  have hpos : 0 < q := by
    by_contra h
    apply hi
    funext r
    cases r with
    | zero => rfl
    | succ r => exact bound _ (by omega)
  have hnat : (q.toNat : ℤ) = -RD.pair (RD.iY j) μ :=
    (Int.toNat_of_nonneg hpos.le).trans hq
  obtain ⟨γ, U, V, h, u, w, e, a₁, a₂, hu, hw, _⟩ := hr E j hj
  refine ⟨γ, U, V, h, u, w, e, a₁, a₂, hu, hw, ?_⟩
  let T := dividedF Q (cyc k κ) RD (wt κ) j q.toNat
  let := h
  funext r
  cases r with
  | zero => rfl
  | succ r =>
    apply smul_left_injective k (placedNu_ne_zero e)
    apply (cancel_epi a₂.hom).mp
    have t := colourNat hQ hQlin j (r+1) a₂.hom
    erw [colourPlaced hQ hQlin e, ite_eq_right (Nat.succ_ne_zero r), zero_add,
      transportColour hQ hlead hdeg hQlin E i j hz hadj hj nd q.toNat hnat r,
      Linear.smul_comp, T.map_comp, Category.assoc, hu, ← Category.assoc, hw,
      Category.assoc, ← Linear.comp_smul] at t
    exact t

end
end KleshchevMartin
