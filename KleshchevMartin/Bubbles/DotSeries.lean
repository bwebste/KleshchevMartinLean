/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin.Bubbles.BubbleAction

/-!
# The dot series of a block

For a block `β` and a colour `ℓ`, the paper's polynomial `p_ℓ(u) = ∏_{a : i_a = ℓ} (u - y_a)`
is used here in the reversed form
`∏_{a : i_a = ℓ} (1 - y_a t)`, `t = u⁻¹`, so that the bubble formula `lem:bubble` is an identity of
power series in `t` with constant term `1`.  `dotFactor s f` is the product
`∏_a (1 - y_a t)^{f (i_a)}` on the idempotent `e(s)`, a polynomial in `t` over the commutative ring
`k[y_1, …, y_n]`; `dotCoeff f d` is its coefficient of `t^d`, as an element of `R^Λ(β)` through
`KLRAlgebra.polNu` (Khovanov–Lauda I, arXiv:0803.4121v2, §2.3).  When `f` is constant on the
colours it is a symmetric polynomial of the dots of each colour, hence central (KL I Thm. 2.9).
-/

open Categorification Categorification.KLR Polynomial

namespace KleshchevMartin

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k]

/-- `∏_a (1 - y_a t)^{f (i_a)}` for the sequence `s` of colours, in `k[y_1, …, y_n][t]`. -/
noncomputable def dotFactor {β : Multiset I} (s : Seq β) (f : I → ℕ) :
    (MvPolynomial (Fin (Multiset.card β)) k)[X] :=
  ∏ a : Fin (Multiset.card β), (1 - C (MvPolynomial.X a) * X) ^ f (s.1 a)

/-- The coefficient of `t^d` in `∏_a (1 - y_a t)^{f (i_a)}`, as an element of the cyclotomic
KLR algebra `R^Λ(β)`. -/
noncomputable def dotCoeff (Q : I → I → MvPolynomial (Fin 2) k) (a : I → k[X])
    (β : Multiset I) (f : I → ℕ) (d : ℕ) : CycKLR k Q a β :=
  CycKLR.mk k Q a β (KLRAlgebra.polNu fun s => (dotFactor k s f).coeff d)

end KleshchevMartin
