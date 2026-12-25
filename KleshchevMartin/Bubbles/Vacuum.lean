/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Imports

/-!
# Bubbles on an object where one orientation is trivial

For Rouquier's local data `L` at a weight `h ≤ 0` in `TwoRep.LinearCat` (Brundan,
arXiv:1501.00350v1, §3), the infinite Grassmannian relation (`TwoRep.RouqLoc.infGrass`,
Brundan Thm. 3.2) determines the bubbles `L.ccw` on an object `V` from the bubbles `L.cw`.  If
every `L.cw m` with `m ≠ -h - 1` vanishes on `V` (the bubble `L.cw (-h - 1)` is the identity),
then every `L.ccw (h - 1 + N)` with `N ≥ 1` vanishes on `V`.

This is the step "on `R^Λ(0) = 𝕜` the bubble series is `u^{⟨h_j, Λ⟩}`" in the proof of
`lem:bubble` of the paper, in the conventions of categorification-lean (`L.cw` is the
diagrammatic counterclockwise bubble, `L.ccw` the clockwise one).
-/

namespace KleshchevMartin

open CategoryTheory CategoryTheory.Bicategory Categorification Categorification.TwoRep

universe w v u

variable {K : Type w} [CommRing K] {a b c : LinearCat.{w, v, u} K}
  {E₁ : a ⟶ b} {R₁ : b ⟶ a} {E₂ : b ⟶ c} {R₂ : c ⟶ b}
  {adj₁ : E₁ ⊣ R₁} {adj₂ : E₂ ⊣ R₂} {x₁ : E₁ ⟶ E₁} {x₂ : E₂ ⟶ E₂}
  {τ : E₁ ≫ E₂ ⟶ E₁ ≫ E₂} {h : ℤ}

/-- Evaluation of an endomorphism of `1_b` at an object `V` of `b`, as an additive map. -/
def evalAt (V : b) : (𝟙 b ⟶ 𝟙 b) →+ (V ⟶ V) where
  toFun f := f.hom.app V
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalAt_comp (V : b) (f g : 𝟙 b ⟶ 𝟙 b) :
    evalAt V (f ≫ g) = evalAt V f ≫ evalAt V g := rfl

theorem evalAt_id (V : b) : evalAt V (𝟙 (𝟙 b)) = 𝟙 V := rfl

/-- At a weight `h ≤ 0`, the bubble `L.cw (-h - 1)` is the identity. -/
theorem cw_boundary (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (hh : h ≤ 0) : L.cw (-h - 1) = 𝟙 _ := by
  rcases hh.lt_or_eq with hlt | rfl
  · exact L.cw_self hlt
  · exact L.cw_of_neg_of_eq (by omega) rfl

/-- If the bubbles `L.cw m`, `m ≠ -h - 1`, vanish on `V` (at a weight `h ≤ 0`), then so do the
bubbles `L.ccw (h - 1 + N)` for `N ≥ 1`: the infinite Grassmannian relation. -/
theorem ccw_app_eq_zero (L : RouqLoc adj₁ adj₂ x₁ x₂ τ h) (hh : h ≤ 0) (V : b)
    (hcw : ∀ m : ℤ, m ≠ -h - 1 → (L.cw m).hom.app V = 0) {N : ℕ} (hN : 1 ≤ N) :
    (L.ccw (h - 1 + N)).hom.app V = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hg := congrArg (evalAt V) (L.infGrass n (h - 1) (n + 2 + h.natAbs) (by omega) (by omega))
  rw [map_sum, map_zero] at hg
  rw [Finset.sum_eq_single (n + 1)] at hg
  · have e : (n : ℤ) - 1 - (h - 1 + (n + 1 : ℕ)) = -h - 1 := by push_cast; ring
    rw [evalAt_comp, e, cw_boundary L hh, evalAt_id, Category.comp_id] at hg
    exact hg
  · intro j _ hj
    rw [evalAt_comp]
    have : (L.cw ((n : ℤ) - 1 - (h - 1 + j))).hom.app V = 0 :=
      hcw _ (fun e => hj (by omega))
    change _ ≫ (L.cw ((n : ℤ) - 1 - (h - 1 + j))).hom.app V = 0
    rw [this]
    exact Limits.comp_zero
  · intro hn
    exact absurd (Finset.mem_range.2 (by omega)) hn

section Cyclotomic

open Categorification.KLR Categorification.KLR.CyclotomicAction QuantumGroup CategoryTheory.Limits
open Polynomial

universe u₀ v₀ w₀ u₁

variable {I : Type u₀} [DecidableEq I] {k : Type v₀} [CommRing k] [Nontrivial k]
  {Q : I → I → MvPolynomial (Fin 2) k} {a : I → k[X]}
  {C : CartanDatum I} {Xw Yw : Type u₁} [AddCommGroup Xw] [AddCommGroup Yw]
  (RD : UDot.WeightDatum C Xw Yw) (Λ : Xw) (hQ : KLRSymm Q)
  (hlead : ∀ j l, j ≠ l → ∃ c : k, IsUnit c ∧ (polyInY (Q j l)).leadingCoeff = Polynomial.C c)
  (ha : ∀ j, (a j).Monic)
  (hΛ : ∀ i, ((a i).natDegree : ℤ) = RD.pair (RD.iY i) Λ)
  (hdeg : ∀ i j, j ≠ i → ((polyInY (Q j i)).natDegree : ℤ) = -RD.pair (RD.iY i) (RD.iX j))

/-- **Bubbles at the empty block, undeformed cyclotomic quotient** (the case `β = 0` of
`lem:bubble`; Brundan–Savage–Webster, arXiv:1907.11988v2, §3.4 for the bubbles).  Let
`a_i = y^n`.  At the weight `-Λ` of the empty block, on an object `V` concentrated in the empty
block, the bubbles `(globalLoc …).ccw (-n - 1 + N)` vanish for `N ≥ 1`; the one with `N = 0` is
the identity (`TwoRep.RouqLoc.ccw_of_neg_of_eq`).  In the conventions of categorification-lean
these are the diagrammatic *clockwise* bubbles `cwL` (`KleshchevMartin.cycBubble_cwL`), which are
the anticlockwise bubbles of the paper. -/
theorem globalLoc_ccw_app_of_vacuum (i : I) {n : ℕ} (hai : a i = X ^ n) {x z : Xw}
    (h₁ : x + RD.iX i = blockWeight RD Λ 0) (h₂ : blockWeight RD Λ 0 + RD.iX i = z)
    (V : weightSpace.{u₀, v₀, w₀} Q a RD Λ (blockWeight RD Λ 0))
    (hV : ∀ β : WeightBlocks RD Λ (blockWeight RD Λ 0), β.1 ≠ 0 → IsZero (V β))
    {N : ℕ} (hN : 1 ≤ N) :
    ((globalLoc.{u₀, v₀, w₀} RD Λ hQ hlead ha hΛ hdeg i h₁ h₂).ccw (-(n : ℤ) - 1 + N)).hom.app V =
      0 := by
  have hn : (a i).natDegree = n := by rw [hai, natDegree_X_pow]
  have hh : RD.pair (RD.iY i) (blockWeight RD Λ 0) = -(n : ℤ) := by
    rw [pair_blockWeight_zero RD Λ hΛ i, hn]
  have key := ccw_app_eq_zero (globalLoc.{u₀, v₀, w₀} RD Λ hQ hlead ha hΛ hdeg i h₁ h₂)
    (by omega) V ?_ hN
  · rw [show (-(n : ℤ) - 1 + N) = RD.pair (RD.iY i) (blockWeight RD Λ 0) - 1 + N by rw [hh]]
    exact key
  · intro m hm
    rcases lt_or_ge m 0 with hneg | hpos
    · rw [RouqLoc.cw_of_neg_of_lt (L := globalLoc.{u₀, v₀, w₀} RD Λ hQ hlead ha hΛ hdeg i h₁ h₂)
        hneg (by omega)]
      rfl
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [globalLoc_cw_app_of_vacuum RD Λ hQ hlead ha hΛ hdeg i h₁ h₂ V hV m, hai, natDegree_X_pow]
      have : (X ^ m %ₘ (X ^ n : k[X])).coeff (n - 1) = 0 := by
        rcases lt_or_ge m n with hlt | hge
        · rw [(modByMonic_eq_self_iff (monic_X_pow n)).2
            (by rw [degree_X_pow, degree_X_pow]; exact_mod_cast hlt), coeff_X_pow]
          exact ite_eq_right_iff.2 (fun h => absurd h (by omega))
        · rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow n)).2 (pow_dvd_pow X hge), coeff_zero]
      rw [this, zero_smul]
      rfl

/-- The object of a weight space that agrees with `V` at the block `b₀` and is zero elsewhere. -/
noncomputable def blockPart {x : Xw} (V : weightSpace.{u₀, v₀, w₀} Q a RD Λ x)
    (b₀ : WeightBlocks RD Λ x) : weightSpace.{u₀, v₀, w₀} Q a RD Λ x :=
  Function.update (fun b => ModuleCat.of (CycKLR k Q a b.1) PUnit.{max (max u₀ v₀) w₀ + 1}) b₀
    (V b₀)

/-- The projection of `V` onto its part at the block `b₀`. -/
noncomputable def blockProj {x : Xw} (V : weightSpace.{u₀, v₀, w₀} Q a RD Λ x)
    (b₀ : WeightBlocks RD Λ x) : V ⟶ blockPart RD Λ V b₀ :=
  fun b => if h : b = b₀ then eqToHom (by subst h; simp [blockPart]) else 0

instance {x : Xw} (V : weightSpace.{u₀, v₀, w₀} Q a RD Λ x) (b₀ : WeightBlocks RD Λ x) :
    IsIso (blockProj RD Λ V b₀ b₀) := by
  unfold blockProj
  simp only [↓reduceDIte]
  infer_instance

omit [Nontrivial k] in
/-- **Locality.**  If an endomorphism of the identity functor of a weight space vanishes on the
part of `V` at the block `b₀`, then its component at `b₀` on `V` vanishes. -/
theorem app_block_eq_zero {x : Xw} (η : 𝟙 (weightSpace.{u₀, v₀, w₀} Q a RD Λ x) ⟶ 𝟙 _)
    (V : weightSpace.{u₀, v₀, w₀} Q a RD Λ x) (b₀ : WeightBlocks RD Λ x)
    (h : η.hom.app (blockPart RD Λ V b₀) = 0) : η.hom.app V b₀ = 0 := by
  have nat : η.hom.app V ≫ blockProj RD Λ V b₀ =
      blockProj RD Λ V b₀ ≫ η.hom.app (blockPart RD Λ V b₀) :=
    (η.hom.naturality (blockProj RD Λ V b₀)).symm
  rw [h] at nat
  have nat0 : η.hom.app V b₀ ≫ blockProj RD Λ V b₀ b₀ = 0 :=
    (congrFun nat b₀).trans (congrFun (Limits.comp_zero (f := blockProj RD Λ V b₀)) b₀)
  exact (cancel_mono (blockProj RD Λ V b₀ b₀)).1 (nat0.trans Limits.zero_comp.symm)

end Cyclotomic

end KleshchevMartin
