/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Hecke.JMGeneral

/-!
# The generators of `H_d(q)` as a family of units

The generators `CoxeterMatrix.HeckeAlgebra.gen (CoxeterMatrix.A (d - 1)) q` of `IwahoriHecke k q d`
form a `JMFamily`: they are invertible (`T_r⁻¹ = q⁻¹ T_r + q⁻¹ - 1`, from the quadratic relation
`T_r² = (q - 1) T_r + q`), and satisfy the braid relations of type `A_{d-1}`.  Zero-based
indexing, as in `BrundanKleshchev.HeckeData`: `T r` is the generator of index `r` if `r + 1 < d`
and `1` otherwise.
-/

namespace BrundanKleshchev.Hecke

open CoxeterMatrix

section Inverse

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {q : k}

theorem mul_inv_of_quad (hq : q ≠ 0) {t : A} (h : t * t = (q - 1) • t + algebraMap k A q) :
    t * (q⁻¹ • t + (q⁻¹ - 1) • (1 : A)) = 1 := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, h, mul_one, Algebra.algebraMap_eq_smul_one]
  match_scalars
  · field_simp
    ring
  · field_simp

theorem inv_mul_of_quad (hq : q ≠ 0) {t : A} (h : t * t = (q - 1) • t + algebraMap k A q) :
    (q⁻¹ • t + (q⁻¹ - 1) • (1 : A)) * t = 1 := by
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, h, one_mul, Algebra.algebraMap_eq_smul_one]
  match_scalars
  · field_simp
    ring
  · field_simp

end Inverse

variable {k : Type*} [Field k] {q : k} {d : ℕ}

/-- The generator `T_{r+1}` of BK09 (4.1) if `r + 1 < d`, and `1` otherwise. -/
noncomputable def hT (q : k) (d r : ℕ) : IwahoriHecke k q d :=
  if h : r + 1 < d then HeckeAlgebra.gen (CoxeterMatrix.A (d - 1)) q ⟨r, by omega⟩ else 1

theorem hT_of_lt {r : ℕ} (h : r + 1 < d) :
    hT q d r = HeckeAlgebra.gen (CoxeterMatrix.A (d - 1)) q ⟨r, by omega⟩ := by
  simp [hT, h]

theorem hT_of_le {r : ℕ} (h : d ≤ r + 1) : hT q d r = 1 := by
  simp [hT, not_lt.2 h]

/-- The quadratic relation BK09 (4.4). -/
theorem hT_mul_self {r : ℕ} (h : r + 1 < d) :
    hT q d r * hT q d r = (q - 1) • hT q d r + algebraMap k (IwahoriHecke k q d) q := by
  rw [hT_of_lt h]
  exact (HeckeAlgebra.isHeckeFamily_gen (CoxeterMatrix.A (d - 1)) q).mul_self _

/-- The inverse from BK09 (4.4) for `q ≠ 0`, given by `q⁻¹ T_r + q⁻¹ - 1` in range
and `1` otherwise. -/
noncomputable def hTinv (q : k) (d r : ℕ) : IwahoriHecke k q d :=
  if r + 1 < d then q⁻¹ • hT q d r + (q⁻¹ - 1) • 1 else 1

/-- The generator `T r` as a unit of `H_d(q)` by BK09 (4.4). -/
noncomputable def hTu (hq : q ≠ 0) (d r : ℕ) : (IwahoriHecke k q d)ˣ where
  val := hT q d r
  inv := hTinv q d r
  val_inv := by
    by_cases h : r + 1 < d
    · simpa only [hTinv, h, ite_true] using mul_inv_of_quad hq (hT_mul_self h)
    · simp [hTinv, h, hT_of_le (not_lt.1 h)]
  inv_val := by
    by_cases h : r + 1 < d
    · simpa only [hTinv, h, ite_true] using inv_mul_of_quad hq (hT_mul_self h)
    · simp [hTinv, h, hT_of_le (not_lt.1 h)]

theorem A_far {r t : ℕ} (hr : r < d - 1) (ht : t < d - 1) (h : r + 1 < t) :
    (CoxeterMatrix.A (d - 1)) ⟨r, hr⟩ ⟨t, ht⟩ = 2 := by
  have h1 : r ≠ t := by omega
  have h2 : ¬ t + 1 = r := by omega
  have h3 : ¬ r + 1 = t := by omega
  simp [CoxeterMatrix.A, Fin.ext_iff, h1, h2, h3]

theorem A_far' {r t : ℕ} (hr : r < d - 1) (ht : t < d - 1) (h : r + 1 < t) :
    (CoxeterMatrix.A (d - 1)) ⟨t, ht⟩ ⟨r, hr⟩ = 2 := by
  have h1 : t ≠ r := by omega
  have h2 : ¬ t + 1 = r := by omega
  have h3 : ¬ r + 1 = t := by omega
  simp [CoxeterMatrix.A, Fin.ext_iff, h1, h2, h3]

theorem A_adj {r : ℕ} (hr : r + 1 < d - 1) :
    (CoxeterMatrix.A (d - 1)) ⟨r, by omega⟩ ⟨r + 1, hr⟩ = 3 := by
  simp [CoxeterMatrix.A, Fin.ext_iff]

theorem A_adj' {r : ℕ} (hr : r + 1 < d - 1) :
    (CoxeterMatrix.A (d - 1)) ⟨r + 1, hr⟩ ⟨r, by omega⟩ = 3 := by
  simp [CoxeterMatrix.A, Fin.ext_iff]

/-- Distant generators commute as in BK09 (4.5). -/
theorem hT_comm {r t : ℕ} (h : r + 1 < t) : hT q d r * hT q d t = hT q d t * hT q d r := by
  by_cases ht : t + 1 < d
  · rw [hT_of_lt ht, hT_of_lt (by omega : r + 1 < d)]
    have key := (HeckeAlgebra.isHeckeFamily_gen (CoxeterMatrix.A (d - 1)) q).braid
      ⟨r, by omega⟩ ⟨t, by omega⟩ (fun e => by simp [Fin.ext_iff] at e; omega)
      (by rw [A_far (by omega) (by omega) h]; norm_num)
    simp only [CoxeterSystem.braidWord] at key
    rw [A_far (by omega) (by omega) h, A_far' (by omega) (by omega) h] at key
    simpa [CoxeterSystem.alternatingWord] using key
  · rw [hT_of_le (not_lt.1 ht), mul_one, one_mul]

/-- Adjacent generators satisfy the braid relation of BK09 (4.5). -/
theorem hT_braid {r : ℕ} (h : r + 2 < d) :
    hT q d r * hT q d (r + 1) * hT q d r = hT q d (r + 1) * hT q d r * hT q d (r + 1) := by
  rw [hT_of_lt (by omega : r + 1 < d), hT_of_lt h]
  have key := (HeckeAlgebra.isHeckeFamily_gen (CoxeterMatrix.A (d - 1)) q).braid
    ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (fun e => by simp [Fin.ext_iff] at e)
    (by rw [A_adj (by omega)]; norm_num)
  simp only [CoxeterSystem.braidWord] at key
  rw [A_adj (by omega), A_adj' (by omega)] at key
  simp [CoxeterSystem.alternatingWord] at key
  simpa only [mul_assoc] using key.symm

/-- The generators of `H_d(q)` satisfy BK09 (4.4)–(4.5) and hence yield the
Jucys–Murphy units satisfying (4.2)–(4.3). -/
theorem hJMFamily (hq : q ≠ 0) : JMFamily (A := IwahoriHecke k q d) q d (hTu hq d) where
  one _ h := hT_of_le h
  comm _ _ h := hT_comm h
  braid _ h := hT_braid h
  quad _ h := hT_mul_self h

end BrundanKleshchev.Hecke
