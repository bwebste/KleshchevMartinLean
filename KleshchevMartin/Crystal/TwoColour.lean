/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Crystal.CrystalOps

/-!
# The two-colour bound for non-cyclotomic crystal operators

For the paper's `eq:stembridge`, we use the right-hand word convention of
Khovanov–Lauda I (arXiv:0803.4121v2), §3.2. The lower bound follows by repeatedly
moving from a supported word containing `i i j` to one containing `i j i`.
The local nilHecke relation supplies the nonvanishing at each step.
-/

open Categorification KLR KLRAlgebra TypeA MvPolynomial

namespace KleshchevMartin.H4Rank2

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k]
  {Q P : I → I → MvPolynomial (Fin 2) k} {i j : I}
  {μ ν : Multiset I}

section Shuffle

/-- Every position of the final run of `i` comes from the final run in the left block
when the right block consists entirely of a different letter. -/
private theorem tailLen_le_of_shuffle_const (hν : ∀ a ∈ ν, a = j) (hij : i ≠ j)
    (u : Shuffle (Seq.card_add' μ ν)) {s : KLR.Seq (μ + ν)} {t : KLR.Seq μ} {r : KLR.Seq ν}
    (hu : u.1 • s = t.append r) : Seq.tailLen i s ≤ Seq.tailLen i t := by
  have hs := Seq.tailLen_le_card (i := i) s
  let pos (a : Fin (Seq.tailLen i s)) : Fin (μ + ν).card :=
    ⟨(μ + ν).card - 1 - a.val, by omega⟩
  have hpos (a : Fin (Seq.tailLen i s)) : (μ + ν).card ≤ (pos a).val + Seq.tailLen i s := by
    simp only [pos]
    omega
  have left (a : Fin (Seq.tailLen i s)) : (u.1 (pos a)).val < μ.card := by
    by_contra! h
    have ha : (t.append r).1 (u.1 (pos a)) = i := by
      rw [← hu, Seq.smul_apply, Equiv.symm_apply_apply]
      exact Seq.apply_eq_of_le_tailLen (hpos a)
    rw [Seq.append_apply_ge _ _ _ h] at ha
    exact hij (ha.symm.trans (hν _ (r.mem _)))
  have last (a : Fin (Seq.tailLen i s)) :
      μ.card ≤ (u.1 (pos a)).val + Seq.tailLen i t := by
    by_contra! h
    have ht : Seq.tailLen i t < μ.card := by omega
    let b : Fin μ.card := ⟨μ.card - 1 - Seq.tailLen i t, by omega⟩
    have hb : s.1 (u.1⁻¹ (Seq.posL ν b)) ≠ i := by
      rw [smul_seq_apply_inv, hu, Seq.append_posL]
      exact Seq.apply_ne_of_tailLen_lt ht
    have hle := (shuffle_inv_posL_mono u).monotone
      (show (⟨_, left a⟩ : Fin μ.card) ≤ b from Fin.mk_le_mk.mpr (by omega))
    have heq : Seq.posL ν (⟨_, left a⟩ : Fin μ.card) = u.1 (pos a) := Fin.ext rfl
    have hinv : u.1⁻¹ (u.1 (pos a)) = pos a := u.1.symm_apply_apply _
    simp only [heq, hinv, Fin.le_def] at hle
    exact hb (Seq.apply_eq_of_le_tailLen (by have := hpos a; omega))
  let f (a : Fin (Seq.tailLen i s)) : Fin (Seq.tailLen i t) :=
    ⟨μ.card - 1 - (u.1 (pos a)).val, by have := last a; have := left a; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := congrArg Fin.val hab
    simp only [f] at he
    have hp := u.1.injective (show u.1 (pos a) = u.1 (pos b) from
      Fin.ext (by have := left a; have := left b; omega))
    have := congrArg Fin.val hp
    simp only [pos] at this
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

end Shuffle

variable (hν : ∀ a ∈ ν, a = j)
  (hPQ : ∀ a b, a ≠ b → Q a b = P b a * rename ![1, 0] (P a b))
  (hP : ∀ a b, a ≠ b → P a b ≠ 0)
  {M : Type*} [AddCommGroup M] [Module k M] [Module (KLRAlgebra k Q μ) M]
  [IsScalarTower k (KLRAlgebra k Q μ) M]

include hPQ hP in
/-- Upper bound for `eq:stembridge`. The shuffle argument of KL I
(arXiv:0803.4121v2), §3.2, works even for a whole block of letters `j ≠ i`. -/
theorem epsI_crystalF_le (hij : i ≠ j) :
    epsI Q (μ + ν) i (CrystalF Q μ hν M) ≤ epsI Q μ i M := by
  refine (epsI_le_of_surjective (crystalFRad Q μ hν M).mkQ_surjective).trans ?_
  rw [epsI_le_iff]
  intro s hs
  obtain ⟨u, t, r, hu, hne⟩ :=
    exists_shuffle_of_fixSub_ind_ne_bot (KLRSymm.of_factorization hPQ hP) _ hs
  exact (tailLen_le_of_shuffle_const hν hij u hu).trans
    (tailLen_le_epsI (fixSub_ne_bot_of_extTensor hν hne))

variable (hij : i ≠ j) (hlin : ∃ c : k, IsUnit c ∧ Q i j = C c * (X 0 - X 1))

section Local

variable {γ : Multiset I} {N : Type*} [AddCommGroup N] [Module k N]
  [Module (KLRAlgebra k Q γ) N] [IsScalarTower k (KLRAlgebra k Q γ) N]
  {s : KLR.Seq γ}

local notation "R" => KLRAlgebra k Q γ

omit [Module k N] [IsScalarTower k R N] in
include hij hlin in
/-- If an `i j` crossing kills a vector, the two dots agree on it. -/
private theorem dots_eq_of_crossing_zero {p : ℕ} (hp : p + 1 < γ.card)
    (hi : s.lbl ⟨p, by omega⟩ = i) (hj : s.lbl ⟨p + 1, hp⟩ = j)
    {v : N} (he : (e s : R) • v = v) (hz : (ψ p : R) • v = 0) :
    (x ⟨p, by omega⟩ : R) • v = (x ⟨p + 1, hp⟩ : R) • v := by
  obtain ⟨c, hc, hq⟩ := hlin
  have h := ψ_sq (Q := Q) p hp s
  rw [hi, hj, ite_eq_right hij, hq, ncEval_x₂, map_mul, rename_C, map_sub, rename_X, rename_X,
    map_mul, map_sub, pol_X, pol_X] at h
  have hv := congrArg (fun z : R => z • v) h
  have hu : IsUnit (pol (C c) : R) := (hc.map C).map pol
  simp only [mul_smul, he, hz, smul_zero, eq_comm (a := (0 : N)), hu.smul_eq_zero,
    sub_smul, sub_eq_zero] at hv
  exact hv

include hij hlin in
/-- On a supported `i i j` word, choose a nonzero vector in the kernel of the first
crossing (its square is zero). If the second crossing killed it too, we could replace
the middle dot by the last dot, contradicting the nilHecke relation. -/
private theorem support_iij {p : ℕ} (hp : p + 2 < γ.card)
    (h₀ : s.lbl ⟨p, by omega⟩ = i) (h₁ : s.lbl ⟨p + 1, by omega⟩ = i)
    (h₂ : s.lbl ⟨p + 2, hp⟩ = j) (hs : fixSub k N (e s : R) ≠ ⊥) :
    fixSub k N (e (sadj γ.card (p + 1) • s) : R) ≠ ⊥ := by
  have heq := h₀.trans h₁.symm
  have hp' : p + 1 < γ.card := by omega
  obtain ⟨v, hv, hv0, hψ⟩ : ∃ v : N, (e s : R) • v = v ∧ v ≠ 0 ∧ (ψ p : R) • v = 0 := by
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hs
    have he := mem_fixSub.mp hw
    by_cases hz : (ψ p : R) • w = 0
    · exact ⟨w, he, hw0, hz⟩
    refine ⟨(ψ p : R) • w, ?_, hz, ?_⟩
    · have h := ψ_mul_e (Q := Q) p s
      rw [sadj_smul_eq_self hp' (i := s) heq] at h
      rw [← mul_smul, ← h, mul_smul, he]
    · have h := ψ_sq (Q := Q) p hp' s
      rw [ite_eq_left heq] at h
      simpa only [mul_smul, he, zero_smul] using congrArg (fun z : R => z • w) h
  have hn : (ψ (p + 1) : R) • v ≠ 0 := by
    intro hz
    have hd := dots_eq_of_crossing_zero hij hlin hp h₁ h₂ hv hz
    have h := dot_cross_left (Q := Q) p hp' s
    rw [ite_eq_left heq] at h
    have h' := congrArg (fun z : R => z • v) h
    simp only [mul_smul, hv, sub_smul, hψ, smul_zero, hd] at h'
    rw [← mul_smul, ← x_mul_ψ _ _ (by simp only; omega) (by simp), mul_smul, hψ, smul_zero,
      sub_zero] at h'
    exact hv0 h'.symm
  apply fixSub_ne_bot_of_smul_ne_zero (v := (ψ (p + 1) : R) • v)
  rwa [← mul_smul, ← ψ_mul_e, mul_smul, hv]

include hij hlin in
/-- In a suffix starting at position `b` with just one exceptional letter `j`,
move it left until at most one `i` precedes it in the suffix. -/
private theorem tail_bound_of_one_exception (b d : ℕ) (hd : b + d < γ.card)
    (hj : s.1 ⟨b + d, hd⟩ = j)
    (hi : ∀ a : Fin γ.card, b ≤ a.val → a.val ≠ b + d → s.1 a = i)
    (hs : fixSub k N (e s : R) ≠ ⊥) :
    γ.card - (b + 2) ≤ epsI Q γ i N := by
  induction d generalizing s with
  | zero =>
    refine (Seq.le_tailLen ?_).trans (tailLen_le_epsI hs)
    exact ⟨by omega, fun a ha => hi a (by omega) (by omega)⟩
  | succ d ih =>
    cases d with
    | zero =>
      refine (Seq.le_tailLen ?_).trans (tailLen_le_epsI hs)
      exact ⟨by omega, fun a ha => hi a (by omega) (by omega)⟩
    | succ d =>
      have h : b + d + 2 < γ.card := hd
      have hs' := support_iij hij hlin (p := b + d) h
        (hi _ (by simp) (by simp only; omega))
        (hi _ (by simp only; omega) (by simp only; omega)) hj hs
      refine ih (by omega) ?_ ?_ hs'
      · exact (sadj_smul_apply_of (l := b + d + 1) h s _ ⟨b + d + 2, h⟩).trans hj
      · intro a ha hne
        rw [sadj_smul_apply]
        have hv := sadj_apply_val (j := b + d + 1) h a
        apply hi <;> rw [hv] <;> split_ifs <;> omega

end Local

section Restriction

variable {N : Type*} [AddCommGroup N] [Module k N]
  [Module (KLRAlgebra k Q (μ + ν)) N] [IsScalarTower k (KLRAlgebra k Q (μ + ν)) N]

include hν hij hlin in
/-- A supported word of a submodule of the restriction gives a supported word
of the original module by appending the last letter. -/
private theorem epsI_sub_one_le_of_resLeft (hν₁ : ν.card = 1)
    (S : Submodule (KLRAlgebra k Q μ) (ResLeft Q μ ν N)) [Nontrivial S] :
    epsI Q μ i S - 1 ≤ epsI Q (μ + ν) i N := by
  obtain ⟨t, ht, he⟩ := exists_tailLen_eq_epsI (Q := Q) (ν := μ) (i := i) (M := S)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp ht
  let v := ResLeft.toRes (w : ResLeft Q μ ν N)
  have hv : (e (t.append (Seq.constSeq hν)) : KLRAlgebra k Q (μ + ν)) • (v : N) = (v : N) := by
    unfold v
    rw [← concat_e_tmul_one_const hν, ← coe_resSub_smul, ← resLeft_toRes_smul,
      ← Submodule.coe_smul, mem_fixSub.mp hw]
  have hne : (v : N) ≠ 0 := fun h => hw0 (Subtype.ext (Subtype.ext h))
  have hs : fixSub k N (e (t.append (Seq.constSeq hν)) : KLRAlgebra k Q (μ + ν)) ≠ ⊥ :=
    fixSub_ne_bot_of_smul_ne_zero (v := (v : N)) (by rwa [hv])
  have ht' := Seq.tailLen_le_card (i := i) t
  have hc := Multiset.card_add μ ν
  let b := μ.card - Seq.tailLen i t
  have hb : b + Seq.tailLen i t = μ.card := Nat.sub_add_cancel ht'
  rw [← he, show Seq.tailLen i t - 1 = (μ + ν).card - (b + 2) by omega]
  refine tail_bound_of_one_exception hij hlin b (Seq.tailLen i t) (by omega) ?_ ?_ hs
  · rw [Seq.append_apply_ge _ _ _ (by exact hb.ge)]
    rfl
  · intro a ha hne'
    rw [Seq.append_apply_lt _ _ _ (by omega)]
    exact Seq.apply_eq_of_le_tailLen (by simp only; omega)

end Restriction

variable [FiniteDimensional k M] [IsSimpleModule (KLRAlgebra k Q μ) M]
  (hnil : ∀ a, SmulNilpotent (x a : KLRAlgebra k Q μ) M)

include hPQ hP hij hlin hnil in
/-- Lower bound for the paper's `eq:stembridge`. KL I (arXiv:0803.4121v2),
Lemma 3.15 identifies `M` with the socle of the restriction at the appended `j`.
The local argument uses exactly `Q i j = c (u - v)` with `c` a unit. -/
theorem epsI_sub_one_le_crystalF (hν₁ : ν.card = 1) :
    epsI Q μ i M - 1 ≤ epsI Q (μ + ν) i (CrystalF Q μ hν M) := by
  have := isSimpleModule_crystalF hν hPQ hP hnil
  have := instFiniteDimensionalCrystalF hν hPQ hP (μ := μ) (N := M)
  obtain ⟨f⟩ := crystalE_equiv_of_crystalF_equiv hν hν₁ hPQ hP
    (smulNilpotent_crystalF hν hPQ hP hnil)
    (LinearEquiv.refl _ (CrystalF Q μ hν M))
  have := IsSimpleModule.nontrivial (KLRAlgebra k Q μ) M
  have := f.symm.injective.nontrivial
  rw [← epsI_congr (i := i) f]
  exact epsI_sub_one_le_of_resLeft hν hij hlin hν₁ (crystalESub Q μ ν (CrystalF Q μ hν M))

include hPQ hP hij hlin hnil in
/-- The non-cyclotomic two-colour assertion of `eq:stembridge` for the operators
of KL I (arXiv:0803.4121v2), §3.2. For adjacent colours, appending `j` and taking
the simple head decreases `εᵢ` by at most one and never increases it. -/
theorem epsI_crystalF_mem (hν₁ : ν.card = 1) :
    epsI Q (μ + ν) i (CrystalF Q μ hν M) ∈ ({epsI Q μ i M - 1, epsI Q μ i M} : Set ℕ) := by
  have hl := epsI_sub_one_le_crystalF hν hPQ hP hij hlin hnil hν₁
  have hu := epsI_crystalF_le hν hPQ hP hij (μ := μ) (M := M)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end KleshchevMartin.H4Rank2
