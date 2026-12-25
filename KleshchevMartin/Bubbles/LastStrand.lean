/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Imports

/-!
# Every idempotent of a nonempty block comes from a last-strand inclusion

For a nonempty block `δ` and a sequence `t` of colours of weight `δ`, let `i` be the last colour
of `t` and `β = δ - i`.  Then `e(t)` is the image of an idempotent under the last-strand
inclusion `R(β) → R(δ)` (`KLRAlgebra.lastIncl`; Kang–Kashiwara, arXiv:1102.4677v4, §4.2), so
`e(t) · lastIncl(1) = e(t)`.  Both sides of `lem:bubble` commute with every `e(t)`. Since
`1 = Σ_t e(t)`, it suffices to check the identity after right multiplication by each
`lastIncl_i(1)`.
-/

open Categorification Categorification.KLR Categorification.KLR.KLRAlgebra

namespace KleshchevMartin

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The sequence `t` of weight `δ` without its last entry, of weight `δ - (last colour)`. -/
def Seq.init {δ β : Multiset I} (t : Seq δ) (hc : Multiset.card δ = Multiset.card β + 1)
    (hβ : t.1 ⟨Multiset.card β, by omega⟩ ::ₘ β = δ) : Seq β :=
  ⟨fun a => t.1 ⟨a.val, by omega⟩, by
    have h1 : (Finset.univ.val.map t.1 : Multiset I) =
        t.1 ⟨Multiset.card β, by omega⟩ ::ₘ
          (Finset.univ.val.map fun a : Fin (Multiset.card β) => t.1 ⟨a.val, by omega⟩) := by
      rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_congr hc, List.ofFn_succ',
        List.concat_eq_append, ← Multiset.coe_add, add_comm, Multiset.coe_singleton,
        Multiset.singleton_add]
      rfl
    exact ((Multiset.cons_inj_right _).1 (hβ.trans (t.2.symm.trans h1))).symm⟩

omit [DecidableEq I] in
/-- A nonempty block `δ`, with `t` a sequence of weight `δ`: the last colour of `t`, the rest of
the block, and the proofs that they decompose `δ`. -/
theorem Seq.exists_last {δ : Multiset I} (hδ : δ ≠ 0) (t : Seq δ) :
    ∃ (β : Multiset I) (hc : Multiset.card δ = Multiset.card β + 1),
      t.1 ⟨Multiset.card β, by omega⟩ ::ₘ β = δ := by
  classical
  have hpos : 0 < Multiset.card δ := Multiset.card_pos.2 hδ
  let i := t.1 ⟨Multiset.card δ - 1, by omega⟩
  have hi : i ∈ δ := t.mem _
  have hc : Multiset.card δ = Multiset.card (δ.erase i) + 1 :=
    (Multiset.card_erase_add_one hi).symm
  refine ⟨δ.erase i, hc, ?_⟩
  have e : (⟨Multiset.card (δ.erase i), by omega⟩ : Fin (Multiset.card δ)) =
      ⟨Multiset.card δ - 1, by omega⟩ := Fin.ext (by simp only; omega)
  rw [e]
  exact Multiset.cons_erase hi

/-- For `lem:bubble`, every idempotent `e(t)` of a nonempty block is absorbed by the unit of a last-strand
inclusion, so `e(t) · lastIncl_i(1) = e(t)`, with `i` the last colour of `t`. -/
theorem exists_e_mul_lastIncl_one {δ : Multiset I} (hδ : δ ≠ 0) (t : Seq δ) :
    ∃ (i : I) (β : Multiset I) (h : {i} + β = δ),
      (e t : KLRAlgebra k Q δ) * lastIncl Q i h 1 = e t := by
  obtain ⟨β, hc, hβ⟩ := Seq.exists_last hδ t
  have h : {t.1 ⟨Multiset.card β, by omega⟩} + β = δ := by
    rw [Multiset.singleton_add]; exact hβ
  refine ⟨t.1 ⟨Multiset.card β, by omega⟩, β, h, ?_⟩
  obtain ⟨t', ht', hlab⟩ := (isLeftBlock_lastIncl (Q := Q) _ h).e_eq (Seq.init t hc hβ)
  have htt : t' = t := by
    refine Subtype.ext (funext fun c => ?_)
    rw [hlab c]
    by_cases hlt : c.val < Multiset.card β
    · simp only [hlt, ↓reduceDIte]; rfl
    · simp only [hlt, ↓reduceDIte]
      exact congrArg t.1 (Fin.ext (by have := c.2; show Multiset.card β = c.val; omega))
  have key : (e t' : KLRAlgebra k Q δ) * lastIncl Q _ h 1 = e t' := by
    rw [← ht', ← map_mul, mul_one]
  rw [htt] at key
  exact key

end KleshchevMartin
