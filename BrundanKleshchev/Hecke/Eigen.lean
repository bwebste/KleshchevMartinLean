/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Data

/-!
# Eigenvalues of `X_{r+1}` from those of `X_r` (the intertwiner argument)

This is the linear-algebra core of the proof that the eigenvalues of the multiplicative
Jucys–Murphy elements are powers of `q` (BK09 §4.1, citing Grojnowski [G, Lemma 4.7]).  On a finite
dimensional vector space `V` over an algebraically closed field `K`, let `X, Y` be commuting
invertible operators and `Θ` an operator with `Θ Y = X Θ` and
`Θ² = (1 - q Y X⁻¹)(1 - q X Y⁻¹)` (BK09 (4.11)–(4.12)). For each eigenvalue `b` of `Y`,
take a joint eigenvector `w` of `(X, Y)` with eigenvalues `(a, b)`. Then `Θ² w` is a scalar
multiple of `w`. If the scalar vanishes, `b = q^{±1} a`. Otherwise `Θ w` is a nonzero
`b`-eigenvector of `X`.
-/

namespace BrundanKleshchev.Hecke

open Module End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Commuting operators, one of which has eigenvalue `b`, have a joint eigenvector. -/
theorem exists_joint_eigenvector [IsAlgClosed K] [FiniteDimensional K V] {X Y : End K V}
    (hXY : Commute X Y) {b : K} (hb : Y.HasEigenvalue b) :
    ∃ (a : K) (w : V), w ≠ 0 ∧ Y w = b • w ∧ X w = a • w := by
  obtain ⟨v, hv⟩ := hb.exists_hasEigenvector
  have hmap : ∀ x ∈ Y.eigenspace b, X x ∈ Y.eigenspace b := fun x hx => by
    rw [mem_eigenspace_iff] at hx ⊢
    have h := congrArg (fun f : End K V => f x) hXY.eq
    simp only [Module.End.mul_apply] at h
    rw [← h, hx, map_smul]
  have : Nontrivial (Y.eigenspace b) :=
    ⟨⟨⟨v, hv.1⟩, 0, fun h => hv.2 (congrArg Subtype.val h)⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (X.restrict hmap)
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  refine ⟨a, w.1, fun h => hw.2 (Subtype.ext h), mem_eigenspace_iff.1 w.2, ?_⟩
  have := congrArg Subtype.val hw.apply_eq_smul
  simpa using this

/-- An eigenvalue of an invertible operator is nonzero, and the inverse has the inverse
eigenvalue. -/
theorem inv_apply_of_eigen {Z Zi : End K V} {c : K} {w : V} (hw : w ≠ 0) (h : Zi * Z = 1)
    (hZ : Z w = c • w) : c ≠ 0 ∧ Zi w = c⁻¹ • w := by
  have h1 := congrArg (fun f : End K V => f w) h
  simp only [Module.End.mul_apply, hZ, map_smul, Module.End.one_apply] at h1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hw (by simpa using h1.symm)
  exact ⟨hc, by rw [eq_inv_smul_iff₀ hc]; exact h1⟩

/-- The intertwiner argument for [G, Lemma 4.7] using BK09 (4.10)–(4.12).
If `S` contains the eigenvalues of `X` and is stable under multiplication by `q` and `q⁻¹`,
then it contains the eigenvalues of `Y`. -/
theorem eigenvalue_mem_of_intertwiner [IsAlgClosed K] [FiniteDimensional K V] {q : K}
    (hq : q ≠ 0) (S : Set K) (hS1 : ∀ a ∈ S, q * a ∈ S) (hS2 : ∀ a ∈ S, q⁻¹ * a ∈ S)
    {X Y Xi Yi Θ : End K V} (hXY : X * Y = Y * X) (hXiX : Xi * X = 1)
    (hYiY : Yi * Y = 1) (hΘ : Θ * Y = X * Θ)
    (hΘ2 : Θ * Θ = (1 - q • (Y * Xi)) * (1 - q • (X * Yi)))
    (hX : ∀ a, X.HasEigenvalue a → a ∈ S) : ∀ b, Y.HasEigenvalue b → b ∈ S := by
  intro b hb
  obtain ⟨a, w, hw0, hYw, hXw⟩ := exists_joint_eigenvector (X := X) (Y := Y) hXY hb
  have haS : a ∈ S := hX a (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hXw, hw0⟩)
  obtain ⟨ha0, hXiw⟩ := inv_apply_of_eigen hw0 hXiX hXw
  obtain ⟨hb0, hYiw⟩ := inv_apply_of_eigen hw0 hYiY hYw
  have hΘ2w : (Θ * Θ) w = ((1 - q * (b * a⁻¹)) * (1 - q * (a * b⁻¹))) • w := by
    rw [hΘ2]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, hYiw, hXiw, hXw, hYw, map_smul, map_sub, smul_smul]
    match_scalars
    ring
  by_cases hc : (1 - q * (b * a⁻¹)) * (1 - q * (a * b⁻¹)) = 0
  · rcases mul_eq_zero.1 hc with h | h
    · have h1 : q * b = a := by
        have := sub_eq_zero.1 h
        field_simp at this
        linear_combination -this
      have : b = q⁻¹ * a := by rw [← h1]; field_simp
      rw [this]
      exact hS2 a haS
    · have h1 : q * a = b := by
        have := sub_eq_zero.1 h
        field_simp at this
        linear_combination -this
      rw [← h1]
      exact hS1 a haS
  · have hΘw : Θ w ≠ 0 := by
      intro h0
      have h1 : (Θ * Θ) w = 0 := by rw [Module.End.mul_apply, h0, map_zero]
      rw [hΘ2w] at h1
      rcases smul_eq_zero.1 h1 with h | h
      · exact hc h
      · exact hw0 h
    have hXΘ : X (Θ w) = b • Θ w := by
      have := congrArg (fun f : End K V => f w) hΘ
      simp only [Module.End.mul_apply, hYw, map_smul] at this
      exact this.symm
    exact hX b (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 hXΘ, hΘw⟩)

/-- A power of `f - c` applied to an eigenvector of `f`. -/
theorem pow_sub_smul_one_apply {f : End K V} {a : K} {v : V} (hv : f.HasEigenvector a v) (c : K)
    (N : ℕ) : ((f - c • 1) ^ N) v = (a - c) ^ N • v := by
  have hv' : (f - c • 1).HasEigenvector (a - c) v :=
    ⟨mem_eigenspace_iff.2 (by simp [sub_smul, hv.apply_eq_smul]), hv.2⟩
  exact hv'.pow_apply N

/-- If a product of powers of `f - c i` vanishes, every eigenvalue of `f` is one of the `c i`. -/
theorem eigenvalue_of_prod_eq_zero {ι : Type*} {f : End K V} {c : ι → K} {N : ℕ} {l : List ι}
    (h : (l.map fun i => (f - c i • 1) ^ N).prod = 0) {a : K} (ha : f.HasEigenvalue a) :
    ∃ i, a = c i := by
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have key : ∀ l : List ι, (l.map fun i => (f - c i • 1) ^ N).prod v
      = (l.map fun i => (a - c i) ^ N).prod • v := by
    intro l
    induction l with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul,
        pow_sub_smul_one_apply hv, smul_smul, mul_comm]
  have h0 := key l
  rw [h] at h0
  have h1 : (l.map fun i => (a - c i) ^ N).prod • v = 0 := by rw [← h0]; rfl
  rcases smul_eq_zero.1 h1 with h2 | h2
  · obtain ⟨i, -, hi⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h2)
    exact ⟨i, sub_eq_zero.1 (pow_eq_zero_iff'.1 hi).1⟩
  · exact absurd h2 hv.2

/-- Over an algebraically closed field, if every eigenvalue of `f` is among the `c i`
(`i < e`), a product of powers of the `f - c i` vanishes. -/
theorem prod_eq_zero_of_eigenvalues [IsAlgClosed K] [FiniteDimensional K V] (f : End K V)
    {e : ℕ} (c : Fin e → K) (hf : ∀ b, f.HasEigenvalue b → ∃ i, b = c i) :
    ∃ N : ℕ, ((List.finRange e).map fun i => (f - c i • 1) ^ N).prod = 0 := by
  refine ⟨finrank K V, ?_⟩
  set N := finrank K V with hN
  have hcomm : ∀ a b : K, Commute ((f - a • 1) ^ N) ((f - b • 1) ^ N) := by
    intro a b
    have h : Commute (f - a • 1) (f - b • 1) := by
      have := Commute.map (Commute.all (Polynomial.X - Polynomial.C a)
        (Polynomial.X - Polynomial.C b)) (Polynomial.aeval (R := K) f)
      simpa [Algebra.algebraMap_eq_smul_one] using this
    exact h.pow_pow N N
  have hQ : ∀ (l : List (Fin e)) (j : Fin e), j ∈ l → ∀ x, ((f - c j • 1) ^ N) x = 0 →
      (l.map fun i => (f - c i • 1) ^ N).prod x = 0 := by
    intro l j
    induction l with
    | nil => intro h; simp at h
    | cons i t ih =>
      intro hj x hx
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rcases List.mem_cons.1 hj with rfl | hj
      · have hc : Commute ((f - c j • 1) ^ N) (t.map fun i => (f - c i • 1) ^ N).prod :=
          Commute.list_prod_right _ _ (fun y hy => by
            obtain ⟨m, -, rfl⟩ := List.mem_map.1 hy
            exact hcomm _ _)
        rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hx, map_zero]
      · rw [ih hj x hx, map_zero]
  ext v
  have hv : v ∈ ⨆ b, f.maxGenEigenspace b := by
    rw [iSup_maxGenEigenspace_eq_top]
    trivial
  refine Submodule.iSup_induction _ hv
    (motive := fun v => ((List.finRange e).map fun i => (f - c i • 1) ^ N).prod v = 0)
    ?_ (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  intro b x hx
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  have hxN : x ∈ f.genEigenspace b N := by
    rw [← maxGenEigenspace_eq_genEigenspace_finrank]
    exact hx
  have hgen : f.HasGenEigenvalue b N := by
    intro hbot
    rw [hbot] at hxN
    exact hx0 (by simpa using hxN)
  obtain ⟨j, rfl⟩ := hf b (hasEigenvalue_of_hasGenEigenvalue hgen)
  refine hQ _ j (List.mem_finRange j) x ?_
  rw [mem_genEigenspace_nat] at hxN
  exact LinearMap.mem_ker.1 hxN

end BrundanKleshchev.Hecke
