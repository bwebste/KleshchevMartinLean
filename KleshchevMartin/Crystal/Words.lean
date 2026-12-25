/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.KLR.Crystal.CrystalOps
import KleshchevMartin.Crystal.Serre

/-!
# Dimensions of weight spaces as a function of words

Words are read left to right, and restriction removes the last letter (Khovanov–Lauda I,
arXiv:0803.4121v2, §3.2).  `wordDim Q ν M l` is the dimension of `e(l) M`.  These lemmas replace
`lem:picanha` in the choice of `j` in the proof of `thm:main`.
-/

open Categorification KLR KLRAlgebra TypeA MvPolynomial Module

namespace KleshchevMartin.Serre

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν : Multiset I}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (KLRAlgebra k Q ν) M]
  [IsScalarTower k (KLRAlgebra k Q ν) M]

local notation "A" => KLRAlgebra k Q ν

/-! ### Words -/

section Words

variable (Q ν M) in
/-- The dimension of `e(l) M`, for a word `l`; zero if `l` has the wrong weight. -/
noncomputable def wordDim (l : List I) : ℕ :=
  if h : (l : Multiset I) = ν then finrank k (fixSub k M (e (Seq.ofList l h) : A)) else 0

private lemma wordDim_eq {l : List I} (h : (l : Multiset I) = ν) :
    wordDim Q ν M l = finrank k (fixSub k M (e (Seq.ofList l h) : A)) :=
  dite_eq_left h

open KL2 (serreSeq lbl_serreSeq) in
/-- The Serre relation for `wordDim`. -/
theorem wordDim_serre [FiniteDimensional k M] {C : QuantumGroup.CartanDatum I}
    (hQ : IsRouquierQ C Q) {i j : I} (hij : i ≠ j) (hd : C.dij i j = 1) (a b : List I) :
    wordDim Q ν M (a ++ j :: i :: i :: b) + wordDim Q ν M (a ++ i :: i :: j :: b) =
      2 * wordDim Q ν M (a ++ i :: j :: i :: b) := by
  have p₁ : ((a ++ i :: j :: i :: b : List I) : Multiset I) = (a ++ j :: i :: i :: b : List I) :=
    Multiset.coe_eq_coe.mpr ((List.Perm.swap _ _ _).append_left a)
  have p₂ : ((a ++ i :: i :: j :: b : List I) : Multiset I) = (a ++ i :: j :: i :: b : List I) :=
    Multiset.coe_eq_coe.mpr (((List.Perm.swap _ _ _).cons i).append_left a)
  by_cases h : ((a ++ j :: i :: i :: b : List I) : Multiset I) = ν
  · have hc : ν.card = a.length + (b.length + 3) := by
      rw [← h, Multiset.coe_card]; simp
    have ht₀ (r : Fin ν.card) (hr : (r : ℕ) = a.length) :
        (Seq.ofList (a ++ j :: i :: i :: b) h).lbl r = j := by
      rw [Seq.ofList_lbl]; simp [hr]
    have ht (r : Fin ν.card) (h₁ : a.length < r) (h₂ : (r : ℕ) ≤ a.length + 2) :
        (Seq.ofList (a ++ j :: i :: i :: b) h).lbl r = i := by
      rw [Seq.ofList_lbl]
      obtain hr | hr : (r : ℕ) = a.length + 1 ∨ (r : ℕ) = a.length + 2 := by omega
      · simp [hr]
      · simp [hr]
    have key := finrank_serreSeq (M := M) hQ hij hd (by omega) ht₀ ht
    have same (n : ℕ) (hn : n ≤ 2) (l : List I) (hl : (l : Multiset I) = ν)
        (e₁ : ∀ r (hr : r < l.length) (hr' : r < (a ++ j :: i :: i :: b).length),
          l[r] = if r = a.length + n then j else if a.length ≤ r ∧ r ≤ a.length + 2 then i
            else (a ++ j :: i :: i :: b)[r]) :
        serreSeq (Seq.ofList (a ++ j :: i :: i :: b) h) a.length n = Seq.ofList l hl := by
      refine Subtype.ext (funext fun r => ?_)
      refine (lbl_serreSeq (by omega) ht₀ ht hn r).trans ?_
      refine .trans ?_ (Seq.ofList_lbl l hl r).symm
      rw [e₁ _ _ (by rw [← Multiset.coe_card, h]; exact r.2), Seq.ofList_lbl]
    rw [wordDim_eq h, wordDim_eq (p₁.trans h), wordDim_eq ((p₂.trans p₁).trans h),
      ← same 0 (by omega) _ h, ← same 1 (by omega) _ (p₁.trans h),
      ← same 2 le_rfl _ ((p₂.trans p₁).trans h)]
    · exact key
    all_goals
      intro r hr hr'
      rcases lt_or_ge r a.length with hl | hl
      · simp only [List.getElem_append_left hl]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hl
        rcases s with _ | _ | _ | s <;> simp
  · rw [wordDim, wordDim, wordDim, dite_eq_right h, dite_eq_right (fun h' => h (p₁.symm.trans h')),
      dite_eq_right (fun h' => h ((p₂.trans p₁).symm.trans h'))]

/-- A supported word ending in `n` letters `c` bounds `epsI` below. -/
theorem wordDim_eq_zero {c : I} (m : List I) {n : ℕ} (hn : epsI Q ν c M < n) :
    wordDim Q ν M (m ++ List.replicate n c) = 0 := by
  by_cases h : ((m ++ List.replicate n c : List I) : Multiset I) = ν
  · rw [wordDim_eq h]
    by_contra ne
    have hs : fixSub k M (e (Seq.ofList _ h) : A) ≠ ⊥ := fun hb => ne (by rw [hb, finrank_bot])
    have hc : ν.card = m.length + n := by rw [← h, Multiset.coe_card]; simp
    have ht : n ≤ Seq.tailLen c (Seq.ofList _ h) := by
      refine Seq.le_tailLen ⟨by omega, fun a ha => (Seq.ofList_lbl _ h a).trans ?_⟩
      rw [List.getElem_append_right (by omega), List.getElem_replicate]
    exact absurd (ht.trans (tailLen_le_epsI hs)) (by omega)
  · exact dite_eq_right h

/-- Functions on words satisfying both Serre relations in every window. -/
private def serreSub (i j : I) : Submodule ℚ (List I → ℚ) where
  carrier := {f | ∀ a b, f (a ++ i :: i :: j :: b) - 2 * f (a ++ i :: j :: i :: b) +
      f (a ++ j :: i :: i :: b) = 0 ∧
    f (a ++ j :: j :: i :: b) - 2 * f (a ++ j :: i :: j :: b) + f (a ++ i :: j :: j :: b) = 0}
  zero_mem' a b := by simp
  add_mem' {f g} hf hg a b := by
    have h₁ := hf a b
    have h₂ := hg a b
    simp only [Pi.add_apply]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  smul_mem' c f hf a b := by
    have h := hf a b
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination c * h.1, by linear_combination c * h.2⟩

/-- Appending a letter. -/
private def shift (i j c : I) : Module.End ℚ (serreSub i j) :=
  (LinearMap.funLeft ℚ ℚ (fun m : List I => m ++ [c])).restrict fun f hf a b => by
    have h := hf a (b ++ [c])
    simpa [LinearMap.funLeft_apply] using h

omit [DecidableEq I] in
private lemma shift_apply (i j c : I) (f : serreSub i j) (m : List I) :
    (shift i j c f).1 m = f.1 (m ++ [c]) := rfl

omit [DecidableEq I] in
private lemma shift_pow (i j c : I) (n : ℕ) (f : serreSub i j) (m : List I) :
    ((shift i j c ^ n) f).1 m = f.1 (m ++ List.replicate n c) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, shift_apply, ih, List.append_assoc]
    rfl

/-- If no supported word of `M` ends in `i` or in `jᵗ⁺¹`, then none ends in `j iʳ jᵗ`. -/
theorem wordDim_eq_zero_of_epsI [FiniteDimensional k M] {C : QuantumGroup.CartanDatum I}
    (hQ : IsRouquierQ C Q) {i j : I} (hij : i ≠ j) (hd : C.dij i j = 1) (hd' : C.dij j i = 1)
    {t : ℕ} (hi : epsI Q ν i M = 0) (hj : epsI Q ν j M ≤ t) (m : List I) (r : ℕ) :
    wordDim Q ν M (m ++ j :: (List.replicate r i ++ List.replicate t j)) = 0 := by
  let f : serreSub i j := ⟨fun l => (wordDim Q ν M l : ℚ), fun a b => by
    have h₁ := congrArg (Nat.cast (R := ℚ)) (wordDim_serre (Q := Q) (ν := ν) (M := M) hQ hij hd a b)
    have h₂ := congrArg (Nat.cast (R := ℚ)) (wordDim_serre (Q := Q) (ν := ν) (M := M) hQ hij.symm hd' a b)
    push_cast at h₁ h₂
    exact ⟨by linear_combination h₁, by linear_combination h₂⟩⟩
  have h₁ : shift i j i * shift i j i * shift i j j - 2 * (shift i j i * shift i j j * shift i j i) +
      shift i j j * shift i j i * shift i j i = 0 := by
    ext g l
    have h := (g.2 l []).1
    simpa [two_mul, shift_apply] using h
  have h₂ : shift i j j * shift i j j * shift i j i - 2 * (shift i j j * shift i j i * shift i j j) +
      shift i j i * shift i j j * shift i j j = 0 := by
    ext g l
    have h := (g.2 l []).2
    simpa [two_mul, shift_apply] using h
  have hX : shift i j i f = 0 := Subtype.ext (funext fun l => by
    change (wordDim Q ν M (l ++ List.replicate 1 i) : ℚ) = 0
    rw [wordDim_eq_zero (Q := Q) (ν := ν) (M := M) l (by omega), Nat.cast_zero])
  have hY : (shift i j j ^ (t + 1)) f = 0 := Subtype.ext (funext fun l => by
    rw [shift_pow]
    change (wordDim Q ν M _ : ℚ) = 0
    rw [wordDim_eq_zero (Q := Q) (ν := ν) (M := M) l (by omega), Nat.cast_zero])
  have h := congrFun (congrArg Subtype.val (apply_eq_zero h₁ h₂ hX r t hY)) m
  rw [shift_apply, shift_pow, shift_pow] at h
  change (wordDim Q ν M _ : ℚ) = 0 at h
  rw [Nat.cast_eq_zero] at h
  simpa using h

end Words

/-! ### Supported words -/

section Support

lemma wordDim_ne_zero_iff [FiniteDimensional k M] {l : List I} (h : (l : Multiset I) = ν) :
    wordDim Q ν M l ≠ 0 ↔ fixSub k M (e (Seq.ofList l h) : A) ≠ ⊥ := by
  rw [wordDim_eq h, Ne, Submodule.finrank_eq_zero]

lemma weight_of_wordDim_ne_zero {l : List I} (h : wordDim Q ν M l ≠ 0) : (l : Multiset I) = ν := by
  by_contra hl
  exact h (dite_eq_right hl)

omit [DecidableEq I] in
/-- Every sequence comes from a word. -/
lemma exists_ofList (s : KLR.Seq ν) :
    ∃ (l : List I) (h : (l : Multiset I) = ν), Seq.ofList l h = s := by
  have h : ((List.ofFn s.1 : List I) : Multiset I) = ν :=
    (Fin.univ_val_map s.1).symm.trans s.2
  refine ⟨_, h, Subtype.ext (funext fun a => ?_)⟩
  exact (Seq.ofList_lbl _ h a).trans (List.getElem_ofFn _)

lemma wordDim_congr {N : Type*} [AddCommGroup N] [Module k N] [Module (KLRAlgebra k Q ν) N]
    [IsScalarTower k (KLRAlgebra k Q ν) N] (f : M ≃ₗ[KLRAlgebra k Q ν] N) (l : List I) :
    wordDim Q ν M l = wordDim Q ν N l := by
  rw [wordDim, wordDim]
  split_ifs with h
  · refine LinearEquiv.finrank_eq
      { toFun := fun v => ⟨f v, by rw [mem_fixSub, ← map_smul, mem_fixSub.mp v.2]⟩
        invFun := fun w => ⟨f.symm w, by rw [mem_fixSub, ← map_smul, mem_fixSub.mp w.2]⟩
        map_add' := fun v w => Subtype.ext (map_add f _ _)
        map_smul' := fun c v => Subtype.ext ?_
        left_inv := fun v => Subtype.ext (f.symm_apply_apply _)
        right_inv := fun w => Subtype.ext (f.apply_symm_apply _) }
    change f (c • (v : M)) = c • f v
    rw [← algebraMap_smul (KLRAlgebra k Q ν) c (v : M), map_smul, algebraMap_smul]
  · rfl

/-- Crossing two letters is invertible when `Q` is a unit constant on them. -/
theorem wordDim_swap [FiniteDimensional k M] {i j : I} (hij : j ≠ i) {c : k} (hc : IsUnit c)
    (hq : Q j i = C c) {a b : List I} (h : wordDim Q ν M (a ++ j :: i :: b) ≠ 0) :
    wordDim Q ν M (a ++ i :: j :: b) ≠ 0 := by
  have hl := weight_of_wordDim_ne_zero h
  have hl' : ((a ++ i :: j :: b : List I) : Multiset I) = ν :=
    (Multiset.coe_eq_coe.mpr ((List.Perm.swap _ _ _).append_left a)).trans hl
  have hp : a.length + 1 < ν.card := by rw [← hl, Multiset.coe_card]; simp
  have l₀ : (Seq.ofList _ hl).lbl ⟨a.length, by omega⟩ = j := by rw [Seq.ofList_lbl]; simp
  have l₁ : (Seq.ofList _ hl).lbl ⟨a.length + 1, hp⟩ = i := by rw [Seq.ofList_lbl]; simp
  have hs : sadj ν.card a.length • Seq.ofList _ hl = Seq.ofList _ hl' := by
    refine Subtype.ext (funext fun r => ?_)
    rw [sadj_smul_apply]
    refine (Seq.ofList_lbl _ hl _).trans (.trans ?_ (Seq.ofList_lbl _ hl' r).symm)
    have hr : (r : ℕ) < (a ++ i :: j :: b).length := by rw [← Multiset.coe_card, hl']; exact r.2
    have hv := sadj_apply_val (j := a.length) hp r
    simp only [hv]
    rcases lt_or_ge (r : ℕ) a.length with hr' | hr'
    · simp only [show (r : ℕ) ≠ a.length by omega, show (r : ℕ) ≠ a.length + 1 by omega, ite_false,
        List.getElem_append_left hr']
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hr'
      rcases s with _ | _ | s <;> simp [hs]
  rw [wordDim_ne_zero_iff hl] at h
  rw [wordDim_ne_zero_iff hl', ← hs]
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
  have hψ : (ψ a.length : A) • v ≠ 0 := by
    intro hz
    have e := congrArg (fun z : A => z • v) (ψ_sq (Q := Q) a.length hp (Seq.ofList _ hl))
    rw [l₀, l₁, ite_eq_right hij, hq, ncEval_x₂, rename_C] at e
    have hu : IsUnit (pol (C c) : A) := (hc.map C).map pol
    simp only [mul_smul, mem_fixSub.mp hv, hz, smul_zero, eq_comm (a := (0 : M)), hu.smul_eq_zero] at e
    exact hv0 e
  apply fixSub_ne_bot_of_smul_ne_zero (v := (ψ a.length : A) • v)
  rwa [← mul_smul, ← ψ_mul_e, mul_smul, mem_fixSub.mp hv]

/-- A word of a submodule of the restriction gives a word of the module. -/
theorem wordDim_append {μ ν : Multiset I} {j : I} (hν : ∀ a ∈ ν, a = j) {N : Type*}
    [AddCommGroup N] [Module k N] [Module (KLRAlgebra k Q (μ + ν)) N]
    [IsScalarTower k (KLRAlgebra k Q (μ + ν)) N] [FiniteDimensional k N]
    (S : Submodule (KLRAlgebra k Q μ) (ResLeft Q μ ν N)) [FiniteDimensional k S] {l : List I}
    (h : wordDim Q μ S l ≠ 0) : wordDim Q (μ + ν) N (l ++ List.replicate ν.card j) ≠ 0 := by
  have hl := weight_of_wordDim_ne_zero h
  have hr : ν = Multiset.replicate ν.card j := Multiset.eq_replicate_card.mpr hν
  have hl' : ((l ++ List.replicate ν.card j : List I) : Multiset I) = μ + ν := by
    rw [← Multiset.coe_add, hl, Multiset.coe_replicate, ← hr]
  rw [wordDim_ne_zero_iff hl] at h
  rw [wordDim_ne_zero_iff hl']
  have hs : (Seq.ofList l hl).append (Seq.constSeq hν) = Seq.ofList _ hl' := by
    refine Subtype.ext (funext fun a => .trans ?_ (Seq.ofList_lbl _ hl' a).symm)
    have hc : l.length = μ.card := by rw [← hl, Multiset.coe_card]
    by_cases ha : (a : ℕ) < μ.card
    · rw [Seq.append_apply_lt _ _ _ ha, List.getElem_append_left (by omega)]
      exact Seq.ofList_lbl l hl _
    · rw [Seq.append_apply_ge _ _ _ (by omega), List.getElem_append_right (by omega),
        List.getElem_replicate]
      rfl
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp h
  let v := ResLeft.toRes (w : ResLeft Q μ ν N)
  have hv : (e ((Seq.ofList l hl).append (Seq.constSeq hν)) : KLRAlgebra k Q (μ + ν)) • (v : N) =
      (v : N) := by
    unfold v
    rw [← concat_e_tmul_one_const hν, ← coe_resSub_smul, ← resLeft_toRes_smul,
      ← Submodule.coe_smul, mem_fixSub.mp hw]
  have hne : (v : N) ≠ 0 := fun h => hw0 (Subtype.ext (Subtype.ext h))
  rw [← hs]
  exact fixSub_ne_bot_of_smul_ne_zero (v := (v : N)) (by rwa [hv])

/-- Appending `j` and taking the simple head: every word `l` of `M` gives the word `l j`. -/
theorem wordDim_crystalF {P : I → I → MvPolynomial (Fin 2) k} {μ ν : Multiset I} {j : I}
    (hν : ∀ a ∈ ν, a = j) (hν₁ : ν.card = 1)
    (hPQ : ∀ a b, a ≠ b → Q a b = P b a * rename ![1, 0] (P a b)) (hP : ∀ a b, a ≠ b → P a b ≠ 0)
    {M : Type*} [AddCommGroup M] [Module k M] [Module (KLRAlgebra k Q μ) M]
    [IsScalarTower k (KLRAlgebra k Q μ) M] [FiniteDimensional k M]
    [IsSimpleModule (KLRAlgebra k Q μ) M]
    (hnil : ∀ a, SmulNilpotent (x a : KLRAlgebra k Q μ) M) {l : List I} (h : wordDim Q μ M l ≠ 0) :
    wordDim Q (μ + ν) (CrystalF Q μ hν M) (l ++ [j]) ≠ 0 := by
  have := isSimpleModule_crystalF hν hPQ hP hnil
  have := instFiniteDimensionalCrystalF hν hPQ hP (μ := μ) (N := M)
  obtain ⟨f⟩ := crystalE_equiv_of_crystalF_equiv hν hν₁ hPQ hP
    (smulNilpotent_crystalF hν hPQ hP hnil)
    (LinearEquiv.refl _ (CrystalF Q μ hν M))
  have : FiniteDimensional k (crystalESub Q μ ν (CrystalF Q μ hν M)) :=
    Module.Finite.equiv (f.symm.restrictScalars k)
  rw [← wordDim_congr f] at h
  have h' := wordDim_append hν (crystalESub Q μ ν (CrystalF Q μ hν M)) h
  rwa [hν₁] at h'

end Support

end KleshchevMartin.Serre
