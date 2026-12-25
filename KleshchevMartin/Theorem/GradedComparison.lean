/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Categorification.Algebra.Graded.FiniteResolution
import Categorification.Algebra.Graded.HomForm
import Categorification.Algebra.Graded.ProjectiveCover

/-!
# Graded and ungraded splittings

For `thm:main`, we compare splitting every ungraded extension with splitting graded
extensions for all shifts. One direction takes the degree-zero component of a section.
The other uses a graded projective presentation and decomposes maps from its kernel
into homogeneous components.
-/

open Categorification Categorification.Graded DirectSum LinearMap

namespace KleshchevMartin

universe u

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- To extend maps along a presentation map it suffices
to extend homogeneous maps. Only the source of the map needs finite generation. -/
theorem extend_of_homogeneous {K P N : Type*}
    [AddCommGroup K] [Module k K] [Module A K] [IsScalarTower k A K]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [AddCommGroup P] [Module A P] [Module.Finite A K]
    (𝒦 : ℤ → Submodule k K) (𝒩 : ℤ → Submodule k N)
    [Decomposition 𝒦] [Decomposition 𝒩]
    [SetLike.GradedSMul 𝒜 𝒦] [SetLike.GradedSMul 𝒜 𝒩]
    (i : K →ₗ[A] P)
    (h : ∀ d, ∀ f ∈ homGrade A 𝒦 𝒩 d, ∃ g : P →ₗ[A] N, g ∘ₗ i = f)
    (f : K →ₗ[A] N) : ∃ g : P →ₗ[A] N, g ∘ₗ i = f := by
  classical
  obtain ⟨s, hs, hspan⟩ := exists_homogeneous_generators (A := A) 𝒦
  let F := fun d : ℤ => degZero 𝒜 𝒦 (shift 𝒩 (-d)) f
  have hf (d : ℤ) : F d ∈ homGrade A 𝒦 𝒩 d := by
    intro j x hx
    simpa only [shift_apply, sub_neg_eq_add] using
      preservesGrading_degZero (ℳ := 𝒦) (𝒩 := shift 𝒩 (-d)) 𝒜 f hx
  choose g hg using fun d => h d (F d) (hf d)
  let t := s.biUnion fun p => (decompose 𝒩 (f p.2)).support.image (· - p.1)
  refine ⟨∑ d ∈ t, g d, LinearMap.ext_on hspan ?_⟩
  rintro _ ⟨⟨⟨j,x⟩, hx⟩, _, rfl⟩
  change (∑ d ∈ t, g d) (i x) = f x
  rw [LinearMap.sum_apply]
  have he (d : ℤ) : g d (i x) = (decompose 𝒩 (f x) (j + d) : N) := by
    rw [← comp_apply, hg]
    unfold F
    rw [degZero_apply_of_mem 𝒜 f (hs (j,x) hx)]
    exact (congrArg (fun a => (decompose (shift 𝒩 (-d)) (f x) a : N))
      (show j = j + d + -d by omega)).trans (decompose_shift 𝒩 (-d) (f x) (j + d))
  simp_rw [he]
  rw [← Finset.sum_image (f := fun a => (decompose 𝒩 (f x) a : N)) (add_right_injective j).injOn]
  refine Eq.trans ?_ (sum_support_decompose 𝒩 (f x))
  symm
  apply Finset.sum_subset
  · intro a ha
    exact Finset.mem_image.mpr ⟨a - j, Finset.mem_biUnion.mpr
      ⟨(j,x), hx, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩, by omega⟩
  · intro a _ ha
    simp only [DFinsupp.mem_support_iff, not_not] at ha
    rw [ha]
    rfl

variable {𝒜}

omit [GradedAlgebra 𝒜] in
/-- Push out the presentation along a graded map. -/
private theorem extend_of_split {K P M N : GFin 𝒜} (S : K.ShortExact P M)
    (h : ∀ (Y : GFin 𝒜) (T : N.ShortExact Y M),
      ∃ s : M.carrier →ₗ[A] Y.carrier, T.g ∘ₗ s = .id)
    (f : K.carrier →ₗ[A] N.carrier) (hf : PreservesGrading K.grading N.grading f) :
    ∃ g : P.carrier →ₗ[A] N.carrier, g ∘ₗ S.f = f := by
  let B := Graded.prod P.grading N.grading
  let b := S.f.prod (-f)
  let W := LinearMap.range b
  have hb : PreservesGrading K.grading B b :=
    fun _ _ hx => ⟨S.preservesGrading_f hx, neg_mem (hf hx)⟩
  let := quotDecompositionA B W (isHomogeneous_range hb)
  let Y : GFin 𝒜 :=
    { carrier := (P.carrier × N.carrier) ⧸ W
      grading := quotGradingA B W
      finiteDimensional := Module.Finite.of_surjective (W.mkQ.restrictScalars k)
        W.mkQ_surjective }
  let j := W.mkQ ∘ₗ inr A P.carrier N.carrier
  have hz (x) : S.g (S.f x) = 0 := (S.exact _).mpr ⟨x,rfl⟩
  let q := W.liftQ (S.g ∘ₗ fst A P.carrier N.carrier) (by
    rintro _ ⟨x,rfl⟩
    exact hz x)
  have hq (p n) : q (W.mkQ (p,n)) = S.g p := rfl
  have rel (x) : W.mkQ (S.f x, -f x) = 0 :=
    (Submodule.Quotient.mk_eq_zero W).mpr ⟨x,rfl⟩
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro n hn
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero W).mp
      (show W.mkQ (0,n) = 0 from hn)
    have h0 : x = 0 := S.injective ((congrArg Prod.fst hx).trans (map_zero S.f).symm)
    subst x
    simpa [b] using (congrArg Prod.snd hx).symm
  have sur : Function.Surjective q := by
    intro m
    obtain ⟨p,rfl⟩ := S.surjective m
    exact ⟨W.mkQ (p,0),rfl⟩
  have ex : Function.Exact j q := by
    intro y
    constructor
    · obtain ⟨⟨p,n⟩,rfl⟩ := W.mkQ_surjective y
      intro hy
      obtain ⟨x,rfl⟩ := (S.exact p).mp hy
      refine ⟨n + f x, ?_⟩
      change W.mkQ (0,n + f x) = W.mkQ (S.f x,n)
      rw [eq_comm, ← sub_eq_zero, ← map_sub]
      convert rel x using 2
      ext <;> simp
    · rintro ⟨n,rfl⟩
      exact map_zero S.g
  let T : N.ShortExact Y M :=
    { f := j
      g := q
      preservesGrading_f := fun _ n hn => preservesGrading_mkQ B W
        (show (0,n) ∈ B _ from ⟨zero_mem _,hn⟩)
      preservesGrading_g := by
        rintro d _ ⟨⟨p,n⟩, hp, rfl⟩
        exact S.preservesGrading_g hp.1
      injective := hj
      surjective := sur
      exact := ex }
  obtain ⟨s,hs⟩ := h Y T
  obtain ⟨r,hr⟩ := (ex.splitInjectiveEquiv sur).symm (ex.splitSurjectiveEquiv hj ⟨s,hs⟩)
  refine ⟨r ∘ₗ W.mkQ ∘ₗ inl A P.carrier N.carrier, ?_⟩
  ext x
  change r (W.mkQ (S.f x,0)) = f x
  have e : W.mkQ (S.f x,0) = j (f x) := by
    change W.mkQ _ = W.mkQ (0,f x)
    rw [← sub_eq_zero, ← map_sub]
    simpa using rel x
  rw [e]
  exact LinearMap.congr_fun hr _

/-- Correct a projective lift so it descends to the quotient. -/
private theorem split_of_extend {R K P M N X : Type*} [Ring R]
    [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup X] [Module R X] [Module.Projective R P]
    {a : K →ₗ[R] P} {b : P →ₗ[R] M} (hab : Function.Exact a b)
    (hb : Function.Surjective b)
    (h : ∀ f : K →ₗ[R] N, ∃ g : P →ₗ[R] N, g ∘ₗ a = f)
    {i : N →ₗ[R] X} {q : X →ₗ[R] M} (hi : Function.Injective i)
    (hq : Function.Surjective q) (he : Function.Exact i q) :
    ∃ s : M →ₗ[R] X, q ∘ₗ s = .id := by
  obtain ⟨l,hl⟩ := Module.projective_lifting_property q b hq
  have hl' (p) : q (l p) = b p := LinearMap.congr_fun hl p
  let e := LinearEquiv.ofInjective i hi
  let f := e.symm.toLinearMap ∘ₗ (l ∘ₗ a).codRestrict (range i) (fun x =>
    (he _).mp (by rw [comp_apply, hl']; exact (hab _).mpr ⟨x,rfl⟩))
  obtain ⟨g,hg⟩ := h f
  have hw : range a ≤ ker (l - i ∘ₗ g) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ker, LinearMap.sub_apply, sub_eq_zero, comp_apply, ← comp_apply g, hg]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨l (a x),
      (he _).mp (by rw [hl']; exact (hab _).mpr ⟨x,rfl⟩)⟩).symm
  refine ⟨(range a).liftQ _ hw ∘ₗ (hab.linearEquivOfSurjective hb).symm.toLinearMap, ?_⟩
  ext m
  obtain ⟨p,rfl⟩ := hb m
  simp only [comp_apply, LinearEquiv.coe_coe, hab.linearEquivOfSurjective_symm_apply]
  change q (l p - i (g p)) = b p
  rw [map_sub, hl', (he _).mpr ⟨g p,rfl⟩, sub_zero]

/-- Project a section to degree zero. -/
theorem gradedSection {Y M : GMod 𝒜} {q : Y.carrier →ₗ[A] M.carrier}
    (hq : PreservesGrading Y.grading M.grading q)
    (s : M.carrier →ₗ[A] Y.carrier) (hs : q ∘ₗ s = .id) :
    ∃ t : M.carrier →ₗ[A] Y.carrier, PreservesGrading M.grading Y.grading t ∧
      q ∘ₗ t = .id := by
  refine ⟨degZero 𝒜 M.grading Y.grading s, preservesGrading_degZero 𝒜 s, ?_⟩
  rw [comp_degZero (ℳ := M.grading) 𝒜 hq, hs]
  exact degZero_eq_self 𝒜 (fun _ _ hx => hx)

/-- Splitting criterion for `thm:main`. All extensions of `M` by `N` split exactly when every
graded extension of `M` by every shift of `N` has a degree-preserving section. -/
theorem split_iff_graded [Module.Finite k A] (M N : GFin 𝒜) :
    (∀ (X : Type u) [AddCommGroup X] [Module A X]
      (i : N.carrier →ₗ[A] X) (q : X →ₗ[A] M.carrier),
      Function.Injective i → Function.Surjective q → Function.Exact i q →
      ∃ s : M.carrier →ₗ[A] X, q ∘ₗ s = .id) ↔
    (∀ (d : ℤ) (Y : GFin 𝒜) (T : (N.shift d).ShortExact Y M),
      ∃ s : M.carrier →ₗ[A] Y.carrier, PreservesGrading M.grading Y.grading s ∧
        T.g ∘ₗ s = .id) := by
  constructor
  · intro h d Y T
    obtain ⟨s,hs⟩ := h Y.carrier T.f T.g T.injective T.surjective T.exact
    exact gradedSection (Y := Y.toGMod) (M := M.toGMod) T.preservesGrading_g s hs
  · intro h X _ _ i q hi hq he
    let S := M.coverShortExact
    have : Module.Projective A M.cover.toGFin.carrier := M.cover.projective
    have : Module.Finite A M.coverKernel.carrier :=
      Module.Finite.of_restrictScalars_finite k A _
    refine split_of_extend S.exact S.surjective ?_ hi hq he
    apply extend_of_homogeneous 𝒜 M.coverKernel.grading N.grading S.f
    intro d f hf
    refine extend_of_split (N := N.shift (-d)) S ?_ f ?_
    · intro Y T
      obtain ⟨s,_,hs⟩ := h (-d) Y T
      exact ⟨s,hs⟩
    · intro j x hx
      change f x ∈ N.grading (j - -d)
      rw [sub_neg_eq_add]
      exact hf hx

end KleshchevMartin
