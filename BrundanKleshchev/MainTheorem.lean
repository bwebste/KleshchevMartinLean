/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev.Degenerate.Assembly
import BrundanKleshchev.Degenerate.BraidA
import BrundanKleshchev.Degenerate.Quadratic
import BrundanKleshchev.Hecke.Assembly
import BrundanKleshchev.Hecke.BraidA
import BrundanKleshchev.Hecke.Quadratic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Brundan–Kleshchev isomorphism at level one

J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda algebras*,
Invent. Math. 178 (2009), arXiv:0808.2032v4, Main Theorem, for the level-one weight `Λ₀` and
BK's quiver `Γ_e`, `e = m + 2 ≥ 2` (`BrundanKleshchev/Quiver.lean`):

* `brundanKleshchev_symmetricGroup`: over a field of prime characteristic `e`, the group algebra
  `kS_d` is isomorphic to the cyclotomic KLR algebra `R^{Λ₀}_d = CycKLRΛ₀ m k d`;
* `brundanKleshchev_hecke`: if `q` is a primitive `e`-th root of unity in the field `k`, the
  Iwahori–Hecke algebra `H_d(q)` (`BrundanKleshchev/Defs.lean`) is isomorphic to `R^{Λ₀}_d`.

The proofs construct BK's map `R^{Λ₀}_d → kS_d`, resp. `→ H_d(q)` (BK09 Theorems 3.2 and 4.2;
`Degenerate/`, `Hecke/`), show it is surjective (BK09 (3.42), (4.43)) and compare dimensions: both
sides have dimension `d!` (`KLR/DimensionQuiver.lean`, `Hecke/Dimension.lean`).  The statements are
frozen: `scripts/FinalStatements.lean`.
-/

namespace BrundanKleshchev

/-- **Brundan–Kleshchev, degenerate case at level one** ([BK09, Main Theorem], `q = 1`,
`Λ = Λ₀`).  If `k` is a field of prime characteristic `e = m + 2`, the group algebra of the
symmetric group `S_d` is isomorphic to the level-one cyclotomic KLR algebra `R^{Λ₀}_d` of `Γ_e`. -/
theorem brundanKleshchev_symmetricGroup (m : ℕ) (k : Type*) [Field k] [CharP k (m + 2)]
    (d : ℕ) :
    Nonempty (CycKLRΛ₀ m k d ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin d))) :=
  brundanKleshchev_symmetricGroup_of m k d
    (fun ν r hr i => ((symmetricData m k d).atContent ν).ψ_sq r hr i)
    (fun ν r hr i => ((symmetricData m k d).atContent ν).ψ_braid r hr i)

/-- **Brundan–Kleshchev, nondegenerate case at level one** ([BK09, Main Theorem], `q ≠ 1`,
`Λ = Λ₀`).  If `q` is a primitive `e`-th root of unity in the field `k`, `e = m + 2 ≥ 2`, the
Iwahori–Hecke algebra `H_d(q)` is isomorphic to the level-one cyclotomic KLR algebra `R^{Λ₀}_d`
of `Γ_e`. -/
theorem brundanKleshchev_hecke (m : ℕ) (k : Type*) [Field k] (q : k)
    (hq : IsPrimitiveRoot q (m + 2)) (d : ℕ) :
    Nonempty (CycKLRΛ₀ m k d ≃ₐ[k] IwahoriHecke k q d) :=
  brundanKleshchev_hecke_of m k q hq d
    (fun ν r hr i => ((heckeData m k q hq d).atContent ν).ψ_sq ν.val hq r hr i)
    (fun ν r hr i => ((heckeData m k q hq d).atContent ν).ψ_braid ν.val hq r hr i)

end BrundanKleshchev
