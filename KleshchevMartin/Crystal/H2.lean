/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Crystal.Strings
import KleshchevMartin.Crystal.Heads
import KleshchevMartin.Crystal.DividedSeries
import Categorification.Algebra.NilHeckeModuleRecognition
import Categorification.Algebra.NilHeckeKato
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Endomorphisms in prop:splitting

For p = φ and K = F^{(p)} U, the nilHecke action on Hom(K, F^p U) gives the coinvariant
representation (Chuang–Rouquier, arXiv:math/0407205v2, proof of Proposition 5.20(b)).
The decreasing staircase basis detects p! / (p-m)! independent monomials in the first
m dots. Freeness of the polynomial ring over the symmetric polynomials gives a lower
bound of binom(p,m) for the dimension of the central action. Naturality transfers
this bound to the divided power, where adjunction gives equality.
-/

open CategoryTheory Limits Categorification KLR Sl2
open KleshchevMartin.DividedPowers KleshchevMartin.Crystal

namespace KleshchevMartin
noncomputable section
namespace H2End

open MvPolynomial
open Module (finrank finrank_pi_fintype)
attribute [local instance] Abelian.hasFiniteBiproducts

section Polynomials
variable {k : Type*} [Field k] {m p : ℕ}
local notation "Pol" => MvPolynomial (Fin m) k

private abbrev Box (m p : ℕ) := ∀ a : Fin m, Fin (p - a.val)

private def exps (u : Box m p) (a : Fin p) : ℕ :=
  if h : a.val < m then (u ⟨a, h⟩).val else 0

private def mon (k : Type*) [Field k] (u : Box m p) : MvPolynomial (Fin m) k :=
  ∏ a, X a ^ (u a).val

private lemma box_indep (h : m ≤ p) :
    LinearIndependent k (fun u : Box m p =>
      (Submodule.Quotient.mk (rename (Fin.castLE h) (mon k u)) : Coinv k p)) := by
  have he (u : Box m p) :
      rename (Fin.castLE h) (mon k u) = Categorification.NilHecke.monoX (exps u) := by
    unfold mon Categorification.NilHecke.monoX
    rw [map_prod]
    apply Fintype.prod_of_injective (Fin.castLE h) (Fin.castLE_injective h)
    · intro a ha
      have hn : ¬ a.val < m := fun hl => ha ⟨⟨a, hl⟩, rfl⟩
      simp [exps, hn]
    · intro a
      simp [exps, a.isLt]
  simp only [he]
  apply Categorification.NilHecke.linearIndependent_decStair
  · intro u v e
    funext a
    apply Fin.ext
    simpa [exps, a.isLt] using congrFun e (Fin.castLE h a)
  · intro u a
    unfold exps
    split
    · rename_i ha
      have := (u ⟨a, ha⟩).isLt
      simp only at this
      omega
    · exact Nat.zero_le _

private lemma box_card (m p : ℕ) :
    Fintype.card (Box m p) = m.factorial * p.choose m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    ← Fin.prod_univ_eq_prod_range (fun a => p - a) m, Fintype.card_pi]
  simp

variable {R : Type*} [Ring R] [Algebra k R]

private lemma symm_mem (f : Pol →ₐ[k] R) (A : Subalgebra k R)
    (h : ∀ d, f (esymm (Fin m) k d) ∈ A) {s : Pol} (hs : s.IsSymmetric) :
    f s ∈ A := by
  obtain ⟨P, hP⟩ := (esymmAlgHom_fin_bijective k m).2 ⟨s, hs⟩
  have e : aeval (fun i : Fin m => esymm (Fin m) k (i + 1)) P = s := by
    rw [← esymmAlgHom_apply, hP]
  rw [← e]
  clear e hP
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, AlgHom.commutes]; exact A.algebraMap_mem _
  | add x y hx hy => rw [map_add, map_add]; exact A.add_mem hx hy
  | mul_X x i hx => rw [map_mul, map_mul, aeval_X]; exact A.mul_mem hx (h _)

private lemma symm_bound (f : Pol →ₐ[k] R) (A : Subalgebra k R) [Module.Finite k A]
    (h : ∀ d, f (esymm (Fin m) k d) ∈ A)
    (hi : LinearIndependent k (fun u : Box m p => f (mon k u))) :
    p.choose m ≤ finrank k A := by
  let L : (Staircase m → A) →ₗ[k] R :=
    ∑ u : Staircase m, (LinearMap.mulRight k (f (stairMonomial k u.val))).comp
      (A.val.toLinearMap.comp (LinearMap.proj u))
  have hl (u : Box m p) : ∃ b, L b = f (mon k u) := by
    obtain ⟨g, hg, e⟩ := (staircase_indep_and_span m k).2 (mon k u)
    refine ⟨fun j => ⟨f (g j), symm_mem f A h (hg j)⟩, ?_⟩
    rw [← e, map_sum]
    simp [L, LinearMap.sum_apply]
  choose b hb using hl
  have hind : LinearIndependent k b := LinearIndependent.of_comp L (by
    simpa only [Function.comp_def, hb] using hi)
  have hh := hind.fintype_card_le_finrank
  rw [box_card, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, show Fintype.card (Staircase m) = m.factorial from card_staircase m] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.factorial_pos _)

private def polyNH (k : Type*) [Field k] (n : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] Categorification.NilHecke.nilHecke k n :=
  (Categorification.NilHecke.mulPoly k n).codRestrict _
    Categorification.NilHecke.mulPoly_mem

private lemma nil_of_esymm (f : Pol →ₐ[k] R)
    (h : ∀ d, f (esymm (Fin m) k (d+1)) = 0) (a : Fin m) :
    IsNilpotent (f (X a)) := by
  refine ⟨m, ?_⟩
  rw [← map_pow]
  have hm := X_pow_mem_coinvIdeal (k := k) a
  rw [coinvIdeal_eq_span_esymm] at hm
  generalize (X a : Pol) ^ m = q at hm ⊢
  induction hm using Submodule.span_induction with
  | mem s hs => obtain ⟨i, rfl⟩ := hs; exact h _
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

-- Test a relation on the first m dots against the cyclic vector at the endpoint.
private lemma detect {V : Type*} [AddCommGroup V] [Module k V] (h : m ≤ p)
    (f : Pol →ₐ[k] R)
    (ρ : Categorification.NilHecke.nilHecke k p →ₐ[k] Module.End k V)
    (hd : finrank k V = p.factorial)
    (hz : ∀ d, ρ (polyNH k p (esymm (Fin p) k (d+1))) = 0)
    (ht : ∀ q, f q = 0 → ρ (polyNH k p (rename (Fin.castLE h) q)) = 0) :
    LinearIndependent k (fun u : Box m p => f (mon k u)) := by
  have := Module.finite_of_finrank_pos (show 0 < finrank k V by rw [hd]; exact Nat.factorial_pos _)
  obtain ⟨e, he⟩ := Categorification.NilHecke.nonempty_coinv_equiv ρ hd
    (nil_of_esymm (ρ.comp (polyNH k p)) hz)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.mp (box_indep (k := k) h) c
  let q := ∑ u, c u • mon k u
  have hq := ht q (by simpa [q] using hc)
  have hh := he (polyNH k p (rename (Fin.castLE h) q)) (Submodule.Quotient.mk 1)
  rw [hq, LinearMap.zero_apply, map_eq_zero_iff e e.injective] at hh
  change Categorification.NilHecke.nhAct k p
    ⟨Categorification.NilHecke.mulPoly k p (rename (Fin.castLE h) q), _⟩ _ = 0 at hh
  rw [Categorification.NilHecke.nhAct_mulPoly, coinvMul_mk, mul_one] at hh
  change (coinvSub k p).mkQ (rename (Fin.castLE h) q) = 0 at hh
  simp only [q, map_sum, map_smul] at hh
  exact hh

end Polynomials

section Category
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]

private def post (k : Type*) [Field k] [Linear k C] (Z Y : C) :
    End Y →ₐ[k] Module.End k (Z ⟶ Y) :=
  AlgHom.ofLinearMap
    { toFun := fun f => Linear.rightComp k Z f
      map_add' := fun f g => LinearMap.ext fun x => Preadditive.comp_add _ _ _ x f g
      map_smul' := fun c f => LinearMap.ext fun x => Linear.comp_smul _ _ _ x c f }
    (LinearMap.ext fun x => Category.comp_id x)
    (fun f g => LinearMap.ext fun x => (Category.assoc x g f).symm)

variable {T : C ⥤ C} [T.Additive] (D : NilHeckeData T) (M : C)

private def act (k : Type*) [Field k] [Linear k C] (m : ℕ) :
    Categorification.NilHecke.nilHecke k m →ₐ[k] End ((Epow T m).obj M) :=
  (AlgHom.ofLinearMap (NatTrans.appLinearMap (R := k) (F := Epow T m) (G := Epow T m) M)
    rfl (fun _ _ => rfl) : End (Epow T m) →ₐ[k] End ((Epow T m).obj M)).comp
    (D.γ (k := k) m)

private def dots (k : Type*) [Field k] [Linear k C] (m : ℕ) :
    MvPolynomial (Fin m) k →ₐ[k] End ((Epow T m).obj M) :=
  (act D M k m).comp (polyNH k m)

private lemma dots_X (m : ℕ) (a : Fin m) :
    dots D M k m (X a) = (D.xE m a).app M :=
  congrArg (fun t : End (Epow T m) => t.app M) (D.γ_mulX (k := k) m a)

variable [T.Linear k]

private lemma dots_succ (m : ℕ) (q : MvPolynomial (Fin m) k) :
    dots D M k (m+1) (rename Fin.castSucc q) = T.map (dots D M k m q) := by
  let g : End ((Epow T m).obj M) →ₐ[k] End ((Epow T (m+1)).obj M) :=
    AlgHom.ofLinearMap (T.mapLinearMap k) (T.map_id _) (fun a b => T.map_comp b a)
  have he : (dots D M k (m+1)).comp (rename Fin.castSucc) = g.comp (dots D M k m) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, dots_X, dots_X,
      Fin.val_castSucc, D.xE_succ_of_lt i.isLt]
    rfl
  exact DFunLike.congr_fun he q

private lemma dots_detect (m p : ℕ) (h : m ≤ p) (q : MvPolynomial (Fin m) k)
    (hq : dots D M k m q = 0) : dots D M k p (rename (Fin.castLE h) q) = 0 := by
  induction p, h using Nat.le_induction with
  | base => simpa using hq
  | succ p hp ih =>
    have he : rename (Fin.castLE (Nat.le.step hp)) q =
        rename Fin.castSucc (rename (Fin.castLE hp) q) := by rw [rename_rename]; rfl
    rw [he, dots_succ, ih, T.map_zero]
    rfl

private lemma dots_esymm (z : ℕ → ∀ N : C, End N) (h0 : ∀ N, z 0 N = 1)
    (hs : ∀ N d, z (d+1) (T.obj N) = T.map (z (d+1) N) +
      (D.X.app N ≫ T.map (z d N))) (hm : ∀ d, z (d+1) M = 0) (m d : ℕ) :
    dots D M k m (esymm (Fin m) k d) = z d ((Epow T m).obj M) := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => rw [esymm_zero, map_one, h0]
    | succ d =>
      rw [esymm_eq_multiset_esymm, Multiset.esymm_of_card_lt (by simp), map_zero]
      exact (hm d).symm
  | succ m ih =>
    cases d with
    | zero => rw [esymm_zero, map_one, h0]
    | succ d =>
      rw [esymm_succ_castSucc, mul_comm, map_add, map_mul, dots_succ, dots_succ,
        ih, ih, dots_X, Fin.val_last, D.xE_succ_self]
      exact (hs _ d).symm

end Category

section Copies
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  {J : Type} [Fintype J] {P Y : C}

private lemma zero_on_sum (e : (⨁ fun _ : J => P) ≅ Y) {f : End Y}
    (h : ∀ u : P ⟶ Y, u ≫ f = 0) : f = 0 := by
  apply (cancel_epi e.hom).mp
  apply biproduct.hom_ext'
  intro j
  rw [← Category.assoc, h, comp_zero, comp_zero]

private def centralAction (k : Type*) [Field k] [Linear k C]
    (z : ℕ → ∀ N : C, End N) (Y : C) :=
  Algebra.adjoin k (Set.range fun d => z d Y)

private lemma transfer (z : ℕ → ∀ N : C, End N)
    (hz : ∀ d (u : P ⟶ Y), u ≫ z d Y = z d P ≫ u)
    {f : End Y} (hf : f ∈ centralAction k z Y) :
    ∃ g ∈ centralAction k z P, ∀ u : P ⟶ Y, u ≫ f = g ≫ u := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨d, rfl⟩ := hy
    exact ⟨z d P, Algebra.subset_adjoin ⟨d, rfl⟩, hz d⟩
  | algebraMap r =>
    refine ⟨_, (centralAction k z P).algebraMap_mem r, fun u => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change u ≫ (r • 𝟙 Y) = (r • 𝟙 P) ≫ u
    simp
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, eg⟩ := hx
    obtain ⟨l, hl, el⟩ := hy
    refine ⟨g+l, add_mem hg hl, fun u => ?_⟩
    rw [Preadditive.comp_add, Preadditive.add_comp, eg, el]
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, eg⟩ := hx
    obtain ⟨l, hl, el⟩ := hy
    refine ⟨g*l, mul_mem hg hl, fun u => ?_⟩
    change u ≫ y ≫ x = (l ≫ g) ≫ u
    rw [← Category.assoc, el, Category.assoc, eg, Category.assoc]

private lemma central_embedding [Nonempty J] (e : (⨁ fun _ : J => P) ≅ Y)
    (z : ℕ → ∀ N : C, End N) (hz : ∀ d (u : P ⟶ Y), u ≫ z d Y = z d P ≫ u) :
    ∃ L : centralAction k z Y →ₗ[k] centralAction k z P, Function.Injective L := by
  let j := Classical.arbitrary J
  let i : P ⟶ Y := biproduct.ι (fun _ : J => P) j ≫ e.hom
  let π : Y ⟶ P := e.inv ≫ biproduct.π (fun _ : J => P) j
  have hip : i ≫ π = 𝟙 P := by simp [i, π]
  let F : centralAction k z Y →ₗ[k] End P := (Linear.rightComp k P π).comp
    ((Linear.leftComp k Y i).comp (centralAction k z Y).val.toLinearMap)
  have h (f : centralAction k z Y) :
      F f ∈ centralAction k z P ∧ ∀ u : P ⟶ Y, u ≫ f.val = F f ≫ u := by
    obtain ⟨g, hg, he⟩ := transfer z hz f.property
    have efg : F f = g := by
      change (i ≫ f.val) ≫ π = g
      rw [he, Category.assoc, hip, Category.comp_id]
    rw [efg]
    exact ⟨hg, he⟩
  refine ⟨F.codRestrict (centralAction k z P).toSubmodule (fun f => (h f).1), ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hf' : F f = 0 := congrArg Subtype.val hf
  exact Subtype.ext (zero_on_sum e fun u => by rw [(h f).2, hf', zero_comp])

private lemma hom_copies (e : (⨁ fun _ : J => P) ≅ Y)
    {d : ℕ} (hd : finrank k (End P) = d) [Module.Finite k (End P)] :
    finrank k (P ⟶ Y) = Fintype.card J * d := by
  have he := ((Linear.homCongr k (Iso.refl P) e.symm).trans
    (homBiproductLinearEquiv (J := J) k P P)).finrank_eq
  change _ = finrank k (J → End P) at he
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd] at he
  exact he

end Copies

section String
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    {T : C ⥤ C} [T.Additive] [T.Linear k] (D : NilHeckeData T) (M : C)
    (z : ℕ → ∀ N : C, End N)
    (hn : ∀ d {A B : C} (u : A ⟶ B), u ≫ z d B = z d A ≫ u)
    (h0 : ∀ N, z 0 N = 1)
    (hs : ∀ N d, z (d+1) (T.obj N) = T.map (z (d+1) N) +
      (D.X.app N ≫ T.map (z d N)))
    (hm : ∀ d, z (d+1) M = 0)

include hn h0 hs hm in
private lemma independent {p : ℕ} {K : C} {J : Type} [Fintype J]
    (e : (⨁ fun _ : J => K) ≅ (Epow T p).obj M) (hc : Fintype.card J = p.factorial)
    (hd : finrank k (End K) = 1) (hk : ∀ d, z (d+1) K = 0) {m : ℕ} (h : m ≤ p) :
    LinearIndependent k (fun u : Box m p => dots D M k m (mon k u)) := by
  have := Module.finite_of_finrank_eq_succ hd
  have dim := hom_copies e hd
  rw [hc, mul_one] at dim
  let ρ := (post k K _).comp (act D M k p)
  apply detect h _ ρ dim
  · intro d
    change post k K _ (dots D M k p (esymm (Fin p) k (d+1))) = 0
    rw [dots_esymm D M z h0 hs hm]
    have he : z (d+1) ((Epow T p).obj M) = 0 :=
      zero_on_sum e fun u => by rw [hn, hk, zero_comp]
    rw [he, map_zero]
  · intro q hq
    change post k K _ (dots D M k p (rename (Fin.castLE h) q)) = 0
    rw [dots_detect D M m p h q hq, map_zero]

include hn h0 hs hm in
private lemma generate {p m : ℕ} (h : m ≤ p)
    (hi : LinearIndependent k (fun u : Box m p => dots D M k m (mon k u)))
    {P : C} {J : Type} [Fintype J] [Nonempty J]
    (e : (⨁ fun _ : J => P) ≅ (Epow T m).obj M)
    (hd : finrank k (End P) = p.choose m) (f : End P) :
    f ∈ centralAction k z P := by
  have := Module.finite_of_finrank_pos (show 0 < finrank k (End P) by
    rw [hd]; exact Nat.choose_pos h)
  obtain ⟨L, hl⟩ := central_embedding (k := k) e z (fun d u => hn d u)
  have := Module.Finite.of_injective L hl
  have le := symm_bound (dots D M k m) (centralAction k z _) (fun d => by
    rw [dots_esymm D M z h0 hs hm]
    exact Algebra.subset_adjoin ⟨d, rfl⟩) hi
  have eq : (centralAction k z P).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (hd.le.trans (le.trans (LinearMap.finrank_le_finrank_of_injective hl))))
  change f ∈ (centralAction k z P).toSubmodule
  rw [eq]
  trivial

end String

private lemma cancel_rank {k : Type*} [Field k] {J L X Y : Type*} [Fintype J] [Fintype L]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : (J → X) ≃ₗ[k] (L → Y)) (h : Fintype.card J = Fintype.card L)
    (hp : 0 < Fintype.card J) [Module.Finite k Y] : finrank k X = finrank k Y := by
  have := Fintype.card_pos_iff.mp hp
  have := LinearEquiv.finiteDimensional e.symm
  have : Module.Finite k X := Module.Finite.of_surjective
    (LinearMap.proj (R := k) (φ := fun _ : J => X) (Classical.arbitrary J)) fun x => ⟨fun _ => x, rfl⟩
  have he := e.finrank_eq
  simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← h] at he
  exact Nat.eq_of_mul_eq_mul_left hp he

open AffineA (RD wt cyc)
open CyclotomicAction
universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable (Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k)
local notation "B" => CycKLR k Q (cyc k κ)
private abbrev Families := Modules.{0,v,0,0} Q (cyc k κ) RD (wt κ)
local notation "Fam" => Families (κ := κ) Q
local notation "DF" => dividedF Q (cyc k κ) RD (wt κ)
local notation "DE" => dividedE Q (cyc k κ) RD (wt κ)

variable (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat)
variable (i : Fin (n + 3)) {β : Multiset (Fin (n + 3))} (U : ModuleCat.{v} (CycKLR k Q (cyc k κ) β))
    (hu : IsSimpleModule (CycKLR k Q (cyc k κ) β) U) (he : eps RD (wt κ) i U = 0)
local notation "M₀" => restrictPow RD (wt κ) i U 0

-- Power zero of the branching computation is Schur's lemma over the given field.
include hQ hlead hQlin hu in
private lemma schur_zero (γ : Multiset I) (eq : γ = β + Multiset.replicate 0 i)
    (S : ModuleCat.{v} (B γ)) [IsSimpleModule (B γ) S]
    (hn : Nontrivial (HHeads.power i 0 U ⟶ restrictPow RD (wt κ) 0 S 0)) :
    finrank k (HHeads.power i 0 U ⟶ restrictPow RD (wt κ) 0 S 0) = 1 := by
  subst γ
  exact (HHeads.dividedHom hQ hlead hQlin (fun _ h => Multiset.eq_of_mem_replicate h)
    S U 0 rfl).2 hn

private lemma rank_one {J X Y : Type*} [Fintype J] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : (J → X) ≃ₗ[k] Y) (hc : Fintype.card J = 1)
    (hn : Nontrivial Y) (h : Nontrivial X → finrank k X = 1) : finrank k Y = 1 := by
  have ht : Nontrivial (J → X) := e.toEquiv.nontrivial_congr.mpr hn
  have hd : finrank k X = 1 := h (by
    by_contra! hs
    exact not_subsingleton (J → X) inferInstance)
  have := Module.finite_of_finrank_eq_succ hd
  rw [← e.finrank_eq, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hc,
    smul_eq_mul, hd, mul_one]

private lemma rank_zero (N : Fam) (hn : Nontrivial (N ⟶ N))
    (hz : Nontrivial ((DF i 0).obj N ⟶ N) → finrank k ((DF i 0).obj N ⟶ N) = 1) :
    finrank k (End N) = 1 := by
  obtain ⟨J, fj, hc, ⟨e⟩⟩ := HHeads.factorialHom i 0 N N
  exact rank_one e hc hn hz

include hQ hlead hQlin hu in
private lemma schur : finrank k (End M₀) = 1 := by
  let N := restrictPow RD (wt κ) 0 U 0
  have hn : Nontrivial (N ⟶ N) := ⟨𝟙 _, 0, placed_id_ne_zero (U := U)⟩
  exact rank_zero Q i N hn (schur_zero Q hQ hlead hQlin i U hu β (by simp) U)

private lemma rank_copies_one {C : Type*} [Category* C] [Abelian C] [Linear k C]
    {X Y : C} {d : ℕ} (e : Y ≅ EFCounting.copies d X) (h : finrank k (End X) = 1) :
    finrank k (X ⟶ Y) = d := by
  have := Module.finite_of_finrank_eq_succ h
  exact (hom_copies e.symm h).trans (by rw [Fintype.card_fin, mul_one])

private lemma cancel_positive {J L X Y : Type*} [Fintype J] [Fintype L]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (e : (J → X) ≃ₗ[k] (L → Y)) (h : Fintype.card J = Fintype.card L)
    (hp : 0 < Fintype.card J) {d : ℕ} (hd : finrank k Y = d) (hd' : 0 < d) :
    finrank k X = d := by
  have := Module.finite_of_finrank_pos (hd.symm ▸ hd' : 0 < finrank k Y)
  exact (cancel_rank e h hp).trans hd

private lemma iter {C : Type*} [Category* C] (T : C ⥤ C) (m : ℕ) (N : C) :
    T.obj^[m] N = (Epow T m).obj N := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

include hQ hlead hdeg hQlin hu he in
/-- The endomorphism dimension for prop:splitting. Apply ordinary adjunction
and cancel the two equal factorial multiplicities (Chuang–Rouquier,
arXiv:math/0407205v2, Lemma 5.13), then use the divided EF formula. -/
private lemma end_rank (m : ℕ) (hm : (m : ℤ) ≤ phi RD (wt κ) i U) :
    finrank k (End ((DF i m).obj M₀)) = (phi RD (wt κ) i U).toNat.choose m := by
  let P := (DF i m).obj M₀
  have hd := schur Q hQ hlead hQlin i U hu
  obtain ⟨w⟩ := efSemisimple Q hQ hlead hdeg hQlin i β U hu he m hm
  have hd' := rank_copies_one w hd
  obtain ⟨J, fj, hj, ⟨e⟩⟩ := HHeads.factorialHom i m M₀ P
  obtain ⟨L, fl, dl, hl, ⟨r⟩⟩ := exists_iso_biproduct_dividedE Q (cyc k κ) RD (wt κ) i m P
  rw [iter] at e
  exact cancel_positive ((e.trans (Linear.homCongr k (Iso.refl M₀) r.symm)).trans
    (homBiproductLinearEquiv (J := L) k _ _)) (hj.trans hl.symm)
      (by rw [hj]; exact Nat.factorial_pos _) hd' (Nat.choose_pos (by omega))

include hu in
private lemma colour_simple (d : ℕ) : colourMap hQ hQlin i (d+1) U = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change dotCoeff k Q (cyc k κ) β (singleColour i) (d+1) • x = 0
  rw [singleDot, Algebra.smul_def, mul_smul]
  rw [z_smul_eq_zero κ (AffineA.cyc_eq k κ) (fun j l h => by
    obtain ⟨c, hc, eq⟩ := hQlin j l h
    exact ⟨c, _, hc, eq⟩) hQ β i (Nat.succ_pos _), smul_zero]

include hu in
private lemma colour_placed (d : ℕ) : colour hQ hQlin i (d+1) M₀ = 0 := by
  funext x b
  by_cases h : b.val = β
  · subst β
    change colourMap hQ hQlin i (d+1) (restrictPow RD (wt κ) 0 U 0 x b) = 0
    erw [restrictPow_zero_self b U]
    exact colour_simple Q hQ hQlin i U hu d
  exact (placed_support i U x b h).eq_of_src _ _

include hQ hlead hdeg hQlin hu he in
private lemma colour_top (d : ℕ) :
    colour hQ hQlin i (d+1) ((DF i (phi RD (wt κ) i U).toNat).obj M₀) = 0 := by
  obtain ⟨γ, V, ⟨e⟩, hv, -⟩ := represented_dividedF_top Q hQ hlead hdeg i U hu he
  apply (cancel_mono e.hom).mp
  exact (colourNat hQ hQlin i (d+1) e.hom).symm.trans (by
    rw [show colour hQ hQlin i (d+1) (restrictPow RD (wt κ) 0 V 0) = 0 from
      colour_placed Q hQ hQlin i V hv d, comp_zero]
    exact zero_comp.symm)

private lemma component (P : Fam) (x : I → ℤ) (b : WeightBlocks RD (wt κ) x)
    (f : End P) (hf : f ∈ centralAction k (colour hQ hQlin i) P) :
    ∃ c ∈ Algebra.adjoin k (Set.range (z k Q (cyc k κ) b.val i)),
      ∀ v : P x b, (f x b) v = c • v := by
  let A := Algebra.adjoin k (Set.range (z k Q (cyc k κ) b.val i))
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨d, rfl⟩ := hy
    refine ⟨dotCoeff k Q (cyc k κ) b.val (singleColour i) d, ?_, fun _ => rfl⟩
    rw [singleDot]
    exact A.smul_mem (Algebra.subset_adjoin ⟨d, rfl⟩) _
  | algebraMap r =>
    refine ⟨_, A.algebraMap_mem r, fun v => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  | add y w _ _ hy hw =>
    obtain ⟨s, hs, es⟩ := hy
    obtain ⟨t, ht, et⟩ := hw
    refine ⟨s+t, A.add_mem hs ht, fun v => ?_⟩
    change (y x b) v + (w x b) v = _
    rw [es, et, add_smul]
  | mul y w _ _ hy hw =>
    obtain ⟨s, hs, es⟩ := hy
    obtain ⟨t, ht, et⟩ := hw
    refine ⟨s*t, A.mul_mem hs ht, fun v => ?_⟩
    change (y x b) ((w x b) v) = _
    rw [es, et, mul_smul]

private lemma blocks (P : Fam) (h : ∀ f : End P, f ∈ centralAction k (colour hQ hQlin i) P)
    (x : I → ℤ) (b : WeightBlocks RD (wt κ) x) : polynomialAction i (P x b) := by
  classical
  intro f
  let g : ∀ c : WeightBlocks RD (wt κ) x, End (P x c) := Pi.single b f
  let u : ∀ y, ∀ c : WeightBlocks RD (wt κ) y, End (P y c) := Pi.single x g
  have e : u x b = f := by simp [u, g]
  obtain ⟨s, hs, hsf⟩ := component Q hQ hQlin i P x b u (h u)
  exact ⟨s, hs, fun v => (congrArg (fun t : P x b ⟶ P x b => t v) e.symm).trans (hsf v)⟩

private lemma nonzero_of_rank {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {P : C} (h : 0 < finrank k (End P)) : ¬ IsZero P := by
  intro hz
  have : Subsingleton (End P) := ⟨fun f g => hz.eq_of_src f g⟩
  exact h.ne' (Module.finrank_zero_of_subsingleton)

include hQ hlead hdeg hQlin hu he in
private lemma nonvanishing (m : ℕ) (hm : (m : ℤ) ≤ phi RD (wt κ) i U) :
    ¬ IsZero ((DF i m).obj M₀) := by
  apply nonzero_of_rank (k := k)
  rw [end_rank Q hQ hlead hdeg hQlin i U hu he m hm]
  exact Nat.choose_pos (by omega)

include hQ hlead hdeg hQlin hu he in
private lemma first_dots (m : ℕ) (hm : (m : ℤ) ≤ phi RD (wt κ) i U) :
    LinearIndependent k (fun u : Box m (phi RD (wt κ) i U).toNat =>
      dots (inductionData Q (cyc k κ) RD (wt κ) i) M₀ k m (mon k u)) := by
  let p := (phi RD (wt κ) i U).toNat
  have hp : (p : ℤ) ≤ phi RD (wt κ) i U := by unfold p; omega
  have hd := end_rank Q hQ hlead hdeg hQlin i U hu he p hp
  rw [Nat.choose_self] at hd
  obtain ⟨J, _, _, hc, ⟨e⟩⟩ := exists_iso_biproduct_dividedF Q (cyc k κ) RD (wt κ) i p M₀
  have := HHeads.indLinear (κ := κ) (Q := Q) i
  exact independent (inductionData Q (cyc k κ) RD (wt κ) i) M₀ (colour hQ hQlin i)
    (colourNat hQ hQlin i) (colourZero hQ hQlin i) (colourStep hQ hQlin i)
    (colour_placed Q hQ hQlin i U hu) e hc hd (colour_top Q hQ hlead hdeg hQlin i U hu he)
    (show m ≤ p by unfold p; omega)

include hQ hlead hdeg hQlin hu he in
/-- Endomorphism assertion of prop:splitting (Brundan–Davidson,
arXiv:1603.08938v2, Theorem 4.31(5), F-version). The recursion `colourStep`
uses the negative dot of `DividedPowers.inductionData`. -/
theorem polynomialAction_dividedF (m : ℕ) (hm : (m : ℤ) ≤ phi RD (wt κ) i U) :
    ∀ x b, polynomialAction i (((DF i m).obj M₀) x b) := by
  apply blocks Q hQ hQlin i
  obtain ⟨J, fj, dj, hc, ⟨e⟩⟩ := exists_iso_biproduct_dividedF Q (cyc k κ) RD (wt κ) i m M₀
  have : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ Nat.factorial_pos m)
  have := HHeads.indLinear (κ := κ) (Q := Q) i
  exact generate (inductionData Q (cyc k κ) RD (wt κ) i) M₀ (colour hQ hQlin i)
    (colourNat hQ hQlin i) (colourZero hQ hQlin i) (colourStep hQ hQlin i)
    (colour_placed Q hQ hQlin i U hu) (show m ≤ (phi RD (wt κ) i U).toNat by omega)
    (first_dots Q hQ hlead hdeg hQlin i U hu he m hm) e
    (end_rank Q hQ hlead hdeg hQlin i U hu he m hm)

end H2End

open AffineA (RD wt cyc)
universe v
variable {n : ℕ} {k : Type v} [Field k] {κ : Fin (n + 3) → ℕ}
local notation "I" => Fin (n + 3)
variable {Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k}
local notation "B" => CycKLR k Q (cyc k κ)

/-- H2, used in paper prop:splitting (Brundan–Davidson,
arXiv:1603.08938v2, Theorem 4.31(3),(5), F-versions). -/
theorem h2_of (hQ : KLRSymm Q)
    (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
    (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))
    (hQlin : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧
      Q j l = MvPolynomial.C c *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (-RD.pair (RD.iY j) (RD.iX l)).toNat) :
    ∀ (i : I) (β : Multiset I) (U : ModuleCat.{v} (B β)), IsSimpleModule (B β) U →
    eps RD (wt κ) i U = 0 → ∀ m : ℕ, (m : ℤ) ≤ phi RD (wt κ) i U →
    let P := (dividedF Q (cyc k κ) RD (wt κ) i m).obj (restrictPow RD (wt κ) i U 0)
    represented (familyHead P) (fun γ V => IsSimpleModule (B γ) V) ∧
      ∀ x b, polynomialAction i (P x b) := by
  intro i β U hu he m hm
  exact ⟨HHeads.h2_head_of hQ hlead hQlin
    (fun j _ V => H2End.nonvanishing Q hQ hlead hdeg hQlin j V) i β U hu he m hm,
    H2End.polynomialAction_dividedF Q hQ hlead hdeg hQlin i U hu he m hm⟩

end
end KleshchevMartin
