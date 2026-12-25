/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.EigenStep
import BrundanKleshchev.Hecke.HeckeFamily
import BrundanKleshchev.Hecke.Spanning

/-!
# Jucys–Murphy data for the Iwahori–Hecke algebra `H_d(q)`

`BrundanKleshchev.heckeData m k q hq d` is the `HeckeData` structure of `H_d(q)` with
`T r` the generator of index `r` (`1` for `r + 1 ≥ d`), `X 0 = 1`, `X (r + 1) = q⁻¹ T r X r T r`
(the multiplicative Jucys–Murphy elements, BK09 §4.1 at level one) and `Xinv r` the inverse of
`X r`.  The relations are proved in `Hecke/JMGeneral.lean`, the finite dimensionality of `H_d(q)` in
`Hecke/Spanning.lean`, and the eigenvalue condition `annihilated` (BK09 §4.1, citing [G, Lemma 4.7])
here, by induction on `r` using `Hecke.annihilated_step` over an algebraic closure of `k`.
-/

open scoped TensorProduct

namespace BrundanKleshchev

open Hecke

variable {m : ℕ} {k : Type*} [Field k] {q : k}

/-- The eigenvalue assertion of [G, Lemma 4.7] at level one, by BK09 (4.10)–(4.12).
A product of powers of `X r - q ^ i` for `i < m + 2` annihilates the regular module. -/
theorem Hecke.annihilated_Xu (hq : IsPrimitiveRoot q (m + 2)) (d : ℕ) :
    ∀ r, r < d → ∃ N : ℕ, ((List.finRange (m + 2)).map fun i =>
      ((Xu q (hq.ne_zero (by omega)) (hTu (hq.ne_zero (by omega)) d) r : (IwahoriHecke k q d)ˣ)
        - algebraMap k (IwahoriHecke k q d) (q ^ i.val)) ^ N).prod = 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have := finiteDimensional_iwahoriHecke k q d
  let K := AlgebraicClosure k
  let φ : IwahoriHecke k q d →ₐ[k] Module.End K (K ⊗[k] IwahoriHecke k q d) :=
    ((Algebra.lmul K (K ⊗[k] IwahoriHecke k q d)).restrictScalars k).comp
      Algebra.TensorProduct.includeRight
  have hinj : Function.Injective φ := by
    intro x y h
    have h1 : (Algebra.TensorProduct.includeRight x : K ⊗[k] IwahoriHecke k q d) * 1
        = Algebra.TensorProduct.includeRight y * 1 :=
      congrArg (fun f : Module.End K (K ⊗[k] IwahoriHecke k q d) => f 1) h
    rw [mul_one, mul_one] at h1
    exact Algebra.TensorProduct.includeRight_injective (R := k) (A := K)
      (algebraMap k K).injective h1
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, List.prod_eq_zero ?_⟩
    refine List.mem_map.2 ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
    simp [coe_Xu_zero]
  | succ r ih =>
    intro hr
    have H := hJMFamily (k := k) (d := d) hq0
    refine annihilated_step hq (K := K) (T := hT q d r) (Xi := ((Xu q hq0 (hTu hq0 d) r)⁻¹ :
      (IwahoriHecke k q d)ˣ)) (Yi := ((Xu q hq0 (hTu hq0 d) (r + 1))⁻¹ :
      (IwahoriHecke k q d)ˣ)) (H.quad r hr) (T_mul_X_mul_T hq0 r (T := hTu hq0 d))
      (H.X_comm r (r + 1)) (Units.mul_inv _) (Units.inv_mul _) (Units.mul_inv _)
      (Units.inv_mul _) φ hinj (ih (by omega))

/-- The Jucys–Murphy data of the Iwahori–Hecke algebra `H_d(q)` for `q` a primitive `(m + 2)`-th
root of unity: `T r` is the generator of index `r` (`1` for `r + 1 ≥ d`), `X 0 = 1` and
`X (r + 1) = q⁻¹ T r X r T r` (BK09 §4.1 at level one, `X_1 = 1`), and `Xinv r` is the inverse of
`X r`.  The relations are BK09 (4.2)–(4.5), and the eigenvalues of `X r` are powers of `q`
([G, Lemma 4.7]). -/
noncomputable def heckeData (m : ℕ) (k : Type*) [Field k] (q : k) (hq : IsPrimitiveRoot q (m + 2))
    (d : ℕ) : HeckeData m k q (IwahoriHecke k q d) d :=
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have H := hJMFamily (k := k) (d := d) hq0
  { T := hT q d
    X := fun r => (Xu q hq0 (hTu hq0 d) r : IwahoriHecke k q d)
    Xinv := fun r => ((Xu q hq0 (hTu hq0 d) r)⁻¹ : (IwahoriHecke k q d)ˣ)
    X_mul_Xinv := fun r => Units.mul_inv _
    Xinv_mul_X := fun r => Units.inv_mul _
    X_zero := coe_Xu_zero hq0
    X_comm := fun r t => H.X_comm r t
    T_X_T := fun r _ => T_mul_X_mul_T hq0 r (T := hTu hq0 d)
    T_X_comm := fun r t hr ht h1 h2 => H.T_comm_X' r t ht h1 h2
    T_mul_self := H.quad
    braid := H.braid
    T_comm := fun r t h _ => H.comm r t h
    annihilated := fun r hr => Hecke.annihilated_Xu hq d r hr }

end BrundanKleshchev
