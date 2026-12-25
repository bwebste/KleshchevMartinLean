/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Theorem.SelfExtension
import Categorification.KLR.CyclotomicInj
import Mathlib.Algebra.DualNumber

/-! # Converse to `thm:main`

If a colour has multiplicity at least two, its one-strand cyclotomic algebra acts on
the dual numbers by sending the dot to ε. The ideal (ε) and the quotient by (ε) are
both the simple module k. Every lift of 1 is sent to ε by the dot, so the extension
does not split. -/

open Categorification.KLR Categorification.KLR.KLRAlgebra TrivSqZeroExt
open scoped DualNumber

namespace KleshchevMartin

universe v
variable {k : Type v} [Field k]

private theorem finiteDimensional_compHom {A B : Type v} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (φ : A →ₐ[k] B) (h : FiniteDimensional k B) :
    letI := Module.compHom B φ.toRingHom
    letI := Module.restrictScalars k A B
    FiniteDimensional k B := by
  let := Module.compHom B φ.toRingHom
  have he : Module.restrictScalars k A B = (inferInstance : Module k B) := by
    apply Module.ext
    funext c b
    change φ (algebraMap k A c) * b = c • b
    rw [φ.commutes, Algebra.smul_def]
  change @FiniteDimensional k B _ _ (Module.restrictScalars k A B)
  rw [he]
  exact h

private theorem dualNumber_extension {A : Type v} [Ring A] [Algebra k A]
    (φ : A →ₐ[k] k[ε]) (y : A) (hy : φ y = ε) :
    ∃ (D X : ModuleCat.{v} A) (f : D →ₗ[A] X) (g : X →ₗ[A] D),
      IsSimpleModule A D ∧ SelfExtension f g ∧
      letI := Module.restrictScalars k A D
      letI := Module.restrictScalars k A X
      FiniteDimensional k D ∧ FiniteDimensional k X ∧
      ¬ ∃ s : D →ₗ[A] X, g.comp s = LinearMap.id := by
  let ρ := (fstHom k k k).comp φ
  let := Module.compHom k ρ.toRingHom
  let := Module.compHom k[ε] φ.toRingHom
  let f : k →ₗ[A] k[ε] :=
    { toFun := inr
      map_add' := inr_add k
      map_smul' := by
        intro a d
        change inr ((φ a).fst * d) = φ a * inr d
        ext <;> simp }
  let g : k[ε] →ₗ[A] k :=
    { toFun := fst
      map_add' := fst_add
      map_smul' := fun _ _ => rfl }
  refine ⟨ModuleCat.of A k, ModuleCat.of A k[ε], f, g, ?_, ?_,
    finiteDimensional_compHom ρ (by infer_instance),
    finiteDimensional_compHom φ (inferInstanceAs (FiniteDimensional k (k × k))), ?_⟩
  · change IsSimpleModule A k
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
    intro d hd c
    refine ⟨algebraMap k A (c / d), ?_⟩
    change ρ (algebraMap k A (c / d)) * d = c
    rw [ρ.commutes, Algebra.algebraMap_self_apply, div_mul_cancel₀ _ hd]
  · refine ⟨inr_injective, fst_surjective, ?_⟩
    ext z
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨d, rfl⟩
      rfl
    · exact fun hz => ⟨z.snd, TrivSqZeroExt.ext hz.symm rfl⟩
  · change ¬ ∃ s : k →ₗ[A] k[ε], g.comp s = LinearMap.id
    rintro ⟨s, hs⟩
    have h1 : (s 1).fst = 1 := LinearMap.congr_fun hs 1
    have h0 : y • (1 : k) = 0 := by
      change (φ y).fst * 1 = 0
      rw [hy, DualNumber.fst_eps, zero_mul]
    have h : φ y * s 1 = 0 := (s.map_smul y 1).symm.trans (by rw [h0, map_zero])
    simpa [hy, h1] using congrArg snd h

variable {n : ℕ} (Q : Fin (n + 3) → Fin (n + 3) → MvPolynomial (Fin 2) k)
    {κ : Fin (n + 3) → ℕ} {i : Fin (n + 3)}
local notation "B" => CycKLR k Q (AffineA.cyc k κ) (Singleton.singleton i)

/-- Converse to `thm:main`. If the multiplicity of i is at least two, the one-strand
cyclotomic algebra of colour i has a finite-dimensional simple module with a
nonsplit finite-dimensional self-extension, for every choice of KLR parameters. -/
theorem exists_nonsplit_selfExtension (hi : 2 ≤ κ i) :
    ∃ (D X : ModuleCat.{v} B) (f : D →ₗ[B] X) (g : X →ₗ[B] D),
      IsSimpleModule B D ∧ SelfExtension f g ∧
      letI := Module.restrictScalars k B D
      letI := Module.restrictScalars k B X
      FiniteDimensional k D ∧ FiniteDimensional k X ∧
      ¬ ∃ s : D →ₗ[B] X, g.comp s = LinearMap.id := by
  let p := (Polynomial.aeval (ε : k[ε])).comp (singlePoly Q i)
  have hx : p (x ⟨0, by simp⟩) = ε := by
    unfold p
    rw [AlgHom.comp_apply, singlePoly_x, Polynomial.aeval_X]
  have hp : ∀ s : Categorification.KLR.Seq {i}, p (cycElt Q (AffineA.cyc k κ) s) = 0 := by
    intro s
    have hs : s.lbl ⟨0, by simp⟩ = i := Multiset.mem_singleton.mp (s.mem _)
    rw [cycElt_of_pos Q _ s (by simp), hs, AffineA.cyc_eq, map_pow, Polynomial.aeval_X,
      map_mul, map_pow, hx, pow_eq_zero_of_le hi DualNumber.eps_pow_two, zero_mul]
  refine dualNumber_extension (CycKLR.lift p hp)
    (CycKLR.mk k Q (AffineA.cyc k κ) {i} (x ⟨0, by simp⟩)) ?_
  rw [CycKLR.lift_mk, hx]

end KleshchevMartin
