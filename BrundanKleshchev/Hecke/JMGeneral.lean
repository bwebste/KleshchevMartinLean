/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Data

/-!
# Multiplicative Jucys–Murphy elements from a Hecke family of units

For units `T r` of a `k`-algebra `A` satisfying the braid and quadratic relations of the Hecke
algebra of type `A_{d-1}` (and `T r = 1` for `r + 1 ≥ d`), the elements `X 0 = 1`,
`X (r + 1) = q⁻¹ T r X r T r` are units that satisfy the relations (4.2)–(4.4) of BK09 §4.1
(`X_1 = 1`, zero-based indexing).  This file proves those relations in the abstract setting
(`JMFamily`); `BrundanKleshchev.Hecke.JucysMurphy` instantiates it for `H_d(q)`.
-/

namespace BrundanKleshchev.Hecke

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]

/-- Units satisfying the type A Hecke relations BK09 (4.4)–(4.5), extended by `T r = 1`
for `r + 1 ≥ d`. They determine the Jucys–Murphy units of (4.2)–(4.3). -/
structure JMFamily (q : k) (d : ℕ) (T : ℕ → Aˣ) : Prop where
  one : ∀ r, d ≤ r + 1 → (T r : A) = 1
  comm : ∀ r t, r + 1 < t → (T r : A) * T t = T t * T r
  braid : ∀ r, r + 2 < d → (T r : A) * T (r + 1) * T r = T (r + 1) * T r * T (r + 1)
  quad : ∀ r, r + 1 < d → (T r : A) * T r = (q - 1) • (T r : A) + algebraMap k A q

/-- The Jucys–Murphy units of BK09 (4.2)–(4.3), with `X 0 = 1` by (1.2) at `Λ₀`
and `X (r + 1) = q⁻¹ T r X r T r`. -/
noncomputable def Xu (q : k) (hq : q ≠ 0) (T : ℕ → Aˣ) : ℕ → Aˣ
  | 0 => 1
  | r + 1 => Units.map (algebraMap k A : k →* A) (Units.mk0 q⁻¹ (inv_ne_zero hq)) * T r * Xu q hq T r
      * T r

variable {q : k} (hq : q ≠ 0) {d : ℕ} {T : ℕ → Aˣ}

theorem coe_Xu_zero : (Xu q hq T 0 : A) = 1 := rfl

theorem coe_Xu_succ (r : ℕ) :
    (Xu q hq T (r + 1) : A) = q⁻¹ • ((T r : A) * Xu q hq T r * T r) := by
  simp only [Xu, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0]
  rw [Algebra.smul_def]
  simp only [mul_assoc]

/-- The recursion for the Jucys–Murphy units in the form of BK09 (4.3). -/
theorem T_mul_X_mul_T (r : ℕ) :
    (T r : A) * Xu q hq T r * T r = algebraMap k A q * Xu q hq T (r + 1) := by
  rw [coe_Xu_succ, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hq, one_smul]

variable {hq}

theorem JMFamily.T_comm_X (H : JMFamily (A := A) q d T) :
    ∀ t r, t < r → (T r : A) * Xu q hq T t = Xu q hq T t * T r := by
  intro t
  induction t with
  | zero => intro r _; simp [coe_Xu_zero]
  | succ t ih =>
    intro r hr
    rw [coe_Xu_succ, mul_smul_comm, smul_mul_assoc]
    congr 1
    have h1 := H.comm t r (by omega)
    have h2 := ih r (by omega)
    calc (T r : A) * (T t * Xu q hq T t * T t)
        = (T r * T t) * Xu q hq T t * T t := by simp only [mul_assoc]
      _ = T t * (T r * Xu q hq T t) * T t := by rw [← h1]; simp only [mul_assoc]
      _ = T t * (Xu q hq T t * T r) * T t := by rw [h2]
      _ = T t * Xu q hq T t * (T r * T t) := by simp only [mul_assoc]
      _ = T t * Xu q hq T t * (T t * T r) := by rw [← h1]
      _ = _ := by simp only [mul_assoc]

/-- The braid calculation for adjacent strands in BK09 (4.2).
Up to scalars, `X_r = a W a` and `X_{r+1} = b X_r b`. -/
theorem core_comm {B : Type*} [Ring B] (a b W : B) (hab : a * b * a = b * a * b)
    (hWb : W * b = b * W) (hW : W * (a * W * a) = (a * W * a) * W) :
    (a * W * a) * (b * (a * W * a) * b) = (b * (a * W * a) * b) * (a * W * a) := by
  have hab' : ∀ z, a * (b * (a * z)) = b * (a * (b * z)) := fun z => by
    simp only [← mul_assoc, hab]
  have hab'' : ∀ z, b * (a * (b * z)) = a * (b * (a * z)) := fun z => by
    simp only [← mul_assoc, hab]
  have hab0 : b * (a * b) = a * (b * a) := by simpa only [mul_assoc] using hab.symm
  have hWb' : ∀ z, W * (b * z) = b * (W * z) := fun z => by
    simp only [← mul_assoc, hWb]
  have hbW' : ∀ z, b * (W * z) = W * (b * z) := fun z => by
    simp only [← mul_assoc, hWb]
  have hW' : ∀ z, W * (a * (W * (a * z))) = a * (W * (a * (W * z))) := fun z => by
    simp only [← mul_assoc]
    have := congrArg (· * z) hW
    simpa only [mul_assoc] using this
  have hL : (a * W * a) * (b * (a * W * a) * b)
      = a * (b * (a * (W * (a * (W * (b * a)))))) := by
    calc (a * W * a) * (b * (a * W * a) * b)
        = a * (W * (a * (b * (a * (W * (a * b)))))) := by simp only [mul_assoc]
      _ = a * (W * (b * (a * (b * (W * (a * b)))))) := by rw [hab' (W * (a * b))]
      _ = a * (b * (W * (a * (b * (W * (a * b)))))) := by rw [hWb' (a * (b * (W * (a * b))))]
      _ = a * (b * (W * (a * (W * (b * (a * b)))))) := by rw [hbW' (a * b)]
      _ = a * (b * (W * (a * (W * (a * (b * a)))))) := by rw [hab0]
      _ = a * (b * (a * (W * (a * (W * (b * a)))))) := by rw [hW' (b * a)]
  have hR : (b * (a * W * a) * b) * (a * W * a)
      = a * (b * (a * (W * (a * (W * (b * a)))))) := by
    calc (b * (a * W * a) * b) * (a * W * a)
        = b * (a * (W * (a * (b * (a * (W * a)))))) := by simp only [mul_assoc]
      _ = b * (a * (W * (b * (a * (b * (W * a)))))) := by rw [hab' (W * a)]
      _ = b * (a * (b * (W * (a * (b * (W * a)))))) := by rw [hWb' (a * (b * (W * a)))]
      _ = b * (a * (b * (W * (a * (W * (b * a)))))) := by rw [hbW' a]
      _ = a * (b * (a * (W * (a * (W * (b * a)))))) := by rw [hab'' (W * (a * (W * (b * a))))]
  rw [hL, hR]

/-- The braid calculation for `T_r X_{r+2} = X_{r+2} T_r` in BK09 (4.3). -/
theorem core_far {B : Type*} [Ring B] (a b W : B) (hab : a * b * a = b * a * b)
    (hWb : W * b = b * W) :
    a * (b * (a * W * a) * b) = (b * (a * W * a) * b) * a := by
  have hab' : ∀ z, a * (b * (a * z)) = b * (a * (b * z)) := fun z => by
    simp only [← mul_assoc, hab]
  have hab0 : b * (a * b) = a * (b * a) := by simpa only [mul_assoc] using hab.symm
  have hbW' : ∀ z, b * (W * z) = W * (b * z) := fun z => by
    simp only [← mul_assoc, hWb]
  calc a * (b * (a * W * a) * b)
      = a * (b * (a * (W * (a * b)))) := by simp only [mul_assoc]
    _ = b * (a * (b * (W * (a * b)))) := by rw [hab' (W * (a * b))]
    _ = b * (a * (W * (b * (a * b)))) := by rw [hbW' (a * b)]
    _ = b * (a * (W * (a * (b * a)))) := by rw [hab0]
    _ = (b * (a * W * a) * b) * a := by simp only [mul_assoc]

theorem JMFamily.adj_comm (H : JMFamily (A := A) q d T) :
    ∀ r, (Xu q hq T r : A) * Xu q hq T (r + 1) = Xu q hq T (r + 1) * Xu q hq T r := by
  intro r
  induction r with
  | zero => simp [coe_Xu_zero]
  | succ s ih =>
    by_cases hd : d ≤ s + 2
    · have h1 : (T (s + 1) : A) = 1 := H.one (s + 1) hd
      rw [coe_Xu_succ hq (s + 1), h1, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]
    · have hd' : s + 1 + 1 < d := by omega
      have hWb : (Xu q hq T s : A) * T (s + 1) = T (s + 1) * Xu q hq T s :=
        (H.T_comm_X s (s + 1) (by omega)).symm
      have hW : (Xu q hq T s : A) * (T s * Xu q hq T s * T s)
          = (T s * Xu q hq T s * T s) * Xu q hq T s := by
        have := ih
        rw [coe_Xu_succ hq s, mul_smul_comm, smul_mul_assoc] at this
        exact smul_right_injective A (inv_ne_zero hq) this
      have key := core_comm (T s : A) (T (s + 1)) (Xu q hq T s) (H.braid s hd') hWb hW
      rw [coe_Xu_succ hq (s + 1), coe_Xu_succ hq s]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [key, mul_assoc]

theorem JMFamily.X_comm_le (H : JMFamily (A := A) q d T) :
    ∀ t r, r ≤ t → (Xu q hq T r : A) * Xu q hq T t = Xu q hq T t * Xu q hq T r := by
  intro t
  induction t with
  | zero => intro r hr; obtain rfl : r = 0 := by omega
            rfl
  | succ t ih =>
    intro r hr
    rcases Nat.lt_or_ge r (t + 1) with h | h
    · rcases Nat.lt_or_ge r t with h' | h'
      · have h1 := H.T_comm_X (hq := hq) r t h'
        have h2 := ih r h'.le
        rw [coe_Xu_succ hq t, mul_smul_comm, smul_mul_assoc]
        congr 1
        calc (Xu q hq T r : A) * (T t * Xu q hq T t * T t)
            = (Xu q hq T r * T t) * Xu q hq T t * T t := by simp only [mul_assoc]
          _ = T t * (Xu q hq T r * Xu q hq T t) * T t := by rw [← h1]; simp only [mul_assoc]
          _ = T t * (Xu q hq T t * Xu q hq T r) * T t := by rw [h2]
          _ = T t * Xu q hq T t * (Xu q hq T r * T t) := by simp only [mul_assoc]
          _ = T t * Xu q hq T t * (T t * Xu q hq T r) := by rw [← h1]
          _ = _ := by simp only [mul_assoc]
      · obtain rfl : r = t := by omega
        exact H.adj_comm r
    · obtain rfl : r = t + 1 := by omega
      rfl

/-- The Jucys–Murphy elements commute pairwise by the first relation of BK09 (4.2). -/
theorem JMFamily.X_comm (H : JMFamily (A := A) q d T) (r t : ℕ) :
    (Xu q hq T r : A) * Xu q hq T t = Xu q hq T t * Xu q hq T r := by
  rcases le_total r t with h | h
  · exact H.X_comm_le t r h
  · exact (H.X_comm_le r t h).symm

theorem JMFamily.T_comm_X_far (H : JMFamily (A := A) q d T) (r : ℕ) :
    ∀ t, r + 2 ≤ t → t < d → (T r : A) * Xu q hq T t = Xu q hq T t * T r := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hd
    have hWb : (Xu q hq T r : A) * T (r + 1) = T (r + 1) * Xu q hq T r :=
      (H.T_comm_X r (r + 1) (by omega)).symm
    have key := core_far (T r : A) (T (r + 1)) (Xu q hq T r) (H.braid r hd) hWb
    rw [coe_Xu_succ hq (r + 1), coe_Xu_succ hq r]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [key]
  | succ t ht ih =>
    intro hd
    have h1 := H.comm r t (by omega)
    have h2 := ih (by omega)
    rw [coe_Xu_succ hq t, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc (T r : A) * (T t * Xu q hq T t * T t)
        = (T r * T t) * Xu q hq T t * T t := by simp only [mul_assoc]
      _ = T t * (T r * Xu q hq T t) * T t := by rw [h1]; simp only [mul_assoc]
      _ = T t * (Xu q hq T t * T r) * T t := by rw [h2]
      _ = T t * Xu q hq T t * (T r * T t) := by simp only [mul_assoc]
      _ = T t * Xu q hq T t * (T t * T r) := by rw [h1]
      _ = _ := by simp only [mul_assoc]

/-- BK09 (4.3) gives commutation of `T r` with `X t` away from strands `r` and `r + 1`. -/
theorem JMFamily.T_comm_X' (H : JMFamily (A := A) q d T) (r t : ℕ) (hd : t < d) (h1 : t ≠ r)
    (h2 : t ≠ r + 1) : (T r : A) * Xu q hq T t = Xu q hq T t * T r := by
  rcases Nat.lt_or_ge t r with h | h
  · exact H.T_comm_X t r h
  · exact H.T_comm_X_far r t (by omega) hd

end BrundanKleshchev.Hecke
