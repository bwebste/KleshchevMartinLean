# Back-translation of the two final statements (e = m + 2 ≥ 2)

Reviewer: Claude (Opus 5.5), 2026-12-20, written **without reading the paper**, PLAN/NOTES/DECISIONS,
or other reviews.  Everything below is read off the Lean; docstrings were not trusted.
Abbreviations: `Q.lean` = `BrundanKleshchev/Quiver.lean`, `B.lean` =
`.lake/packages/Categorification/Categorification/KLR/Basic.lean`, `C.lean` = `.../KLR/Cyclotomic.lean`,
`P.lean` = `.lake/packages/LieLean/LieLean/GroupTheory/Coxeter/Hecke/Presentation.lean`.

**Location.**  During the review the working tree moved both theorems (uncommitted, branch `layout`)
from `Symmetric/MainTheorem.lean:29-31` and `Hecke/MainTheorem.lean:30-32` to
`BrundanKleshchev/MainTheorem.lean:36-38` and `:47-49`.  The statements are textually unchanged.
`Defs.lean` now holds only `IwahoriHecke` (`Defs.lean:26-27`); `CycKLRΛ₀` is in `Q.lean:57-59`.

## 1. The statements in plain mathematics

Write e = m + 2, so e ≥ 2, and I = ℤ/eℤ (`Fin (m+2)`, whose `+` is addition mod e).

**Theorem A (`brundanKleshchev_symmetricGroup`, MainTheorem.lean:36-38).**  Let m, d ∈ ℕ and let
k be a field of characteristic exactly e (`CharP k (m+2)`: n·1 = 0 in k ⟺ e | n).  Then there
exists a k-algebra isomorphism  R^{Λ₀}_d ≅ k S_d  (`MonoidAlgebra k (Equiv.Perm (Fin d))`, the
group algebra of the symmetric group on d letters).

**Theorem B (`brundanKleshchev_hecke`, MainTheorem.lean:47-49).**  Let k be a field and q ∈ k a
primitive e-th root of unity (`IsPrimitiveRoot q e`: q^e = 1, and q^l = 1 ⟹ e | l; so q has
multiplicative order exactly e, hence q ≠ 1).  Then there exists a k-algebra isomorphism
R^{Λ₀}_d ≅ H_d(q).

Both assert only `Nonempty (_ ≃ₐ[k] _)`: an abstract, ungraded k-algebra isomorphism, with no
statement about which map, blocks or idempotents correspond.

### 1.1 The quiver Γ_e (`Q.lean:40`)
`arrows i j = 1` if j = i + 1 in ℤ/eℤ, else 0.  So there is one arrow i → i+1 for each i,
**including the wrap-around arrow e−1 → 0**.  For e ≥ 3 this is the oriented e-cycle
0 → 1 → ⋯ → e−1 → 0; i ⇄ j never happens.  For **e = 2** it has arrows 0 → 1 *and* 1 → 0
(because 1 + 1 = 0), so `arrows 0 1 = arrows 1 0 = 1`.  No loops (i = i+1 is impossible for e ≥ 2).
Checked by `decide` in a scratch file: e = 2: (0,1),(1,0) are arrows; e = 3: 0→1, 1→2, 2→0 and
not 1→0, 0→2, 2→1; e = 4: 3→0, but not 0→3, 0→2, 2→0.

### 1.2 The polynomials Q_ij(u, v) (`Q.lean:43-46`)
u = `X 0` is the dot on the **left** strand (label i), v = `X 1` the dot on the right strand (label j);
`B.lean:213-214` substitutes `X 0 ↦ x_k`, `X 1 ↦ x_{k+1}` with i = i_k, j = i_{k+1}.
Q_ii = 0 and, for i ≠ j, Q_ij(u,v) = (u − v)^{#(i→j)} (v − u)^{#(j→i)}.  Explicitly:

| case (i ≠ j) | Q_ij(u, v) |
|---|---|
| e ≥ 3, j = i + 1 (i → j) | u − v |
| e ≥ 3, j = i − 1 (j → i), incl. (i,j) = (0, e−1) | v − u |
| e ≥ 3, j ≠ i ± 1 | 1 |
| e = 2, (0,1) or (1,0) | (u − v)(v − u) = −(u − v)² |

Checked in Lean by `simp` (scratch file): e=2: Q₀₁ = Q₁₀ = −(X0−X1)², Q₀₀ = 0; e=3: Q₀₁ = X0−X1,
Q₁₀ = X1−X0, Q₂₀ = X0−X1, Q₀₂ = X1−X0; e=4: Q₀₂ = 1, Q₃₀ = X0−X1.  Q_ij(u,v) = Q_ji(v,u) holds
in all cases.  Q_ii is never used (both relations that read Q return 0 when the labels agree).

### 1.3 The KLR algebra R(ν) (`B.lean:160-230`)
ν a multiset of d residues; Seq(ν) = sequences i = (i_1,…,i_d) ∈ I^d with content ν (`B.lean:62-63`).
Generators e(i) (i ∈ Seq ν), x_1,…,x_d, ψ_1,ψ_2,… (Lean indexes from 0; I use 1-based here).
Products are composition, read right to left.  Relations (`Rel`, `B.lean:182-223`):

1. e(i)e(j) = δ_ij e(i);  Σ_i e(i) = 1  (184, 186).
2. x_a e(i) = e(i) x_a;  ψ_r e(i) = e(s_r i) ψ_r, where s_r swaps positions r, r+1 (188, 190-191;
   `sadj`, TypeA/Basic.lean:49-50);  ψ_r = 0 for r ≥ d (193).
3. x_a x_b = x_b x_a;  ψ_r ψ_s = ψ_s ψ_r for |r − s| > 1;  x_a ψ_r = ψ_r x_a for a ≠ r, r+1 (195-200).
4. **Dot–crossing** (202-208): (x_r ψ_r − ψ_r x_{r+1}) e(i) = δ_{i_r,i_{r+1}} e(i) and
   (ψ_r x_r − x_{r+1} ψ_r) e(i) = δ_{i_r,i_{r+1}} e(i).
5. **Quadratic** (210-214): ψ_r² e(i) = 0 if i_r = i_{r+1}, else Q_{i_r i_{r+1}}(x_r, x_{r+1}) e(i).
   With the table: ψ_r² e(i) = (x_r − x_{r+1}) e(i) if i_{r+1} = i_r + 1 (e ≥ 3);
   (x_{r+1} − x_r) e(i) if i_{r+1} = i_r − 1 (e ≥ 3); e(i) if i_r, i_{r+1} unjoined;
   **e = 2, i_r ≠ i_{r+1}: −(x_r − x_{r+1})² e(i).**
6. **Braid** (216-223): (ψ_r ψ_{r+1} ψ_r − ψ_{r+1} ψ_r ψ_{r+1}) e(i) =
   [i_r = i_{r+2} ≠ i_{r+1}] · Q̄(x_r, x_{r+1}, x_{r+2}) e(i), where Q̄ = `qbar Q_{i_r i_{r+1}}`
   satisfies (a − c)·Q̄(a,b,c) = Q(a,b) − Q(c,b) (`qbar_spec`, B.lean:141-142), so
   Q̄ = (Q(a,b) − Q(c,b))/(a − c).  With i = i_r = i_{r+2}, j = i_{r+1}:
   * e ≥ 3, j = i + 1: Q̄ = 1, i.e. ψ_{r+1}ψ_rψ_{r+1} e(i) = (ψ_rψ_{r+1}ψ_r − 1) e(i);
   * e ≥ 3, j = i − 1: Q̄ = −1, i.e. ψ_{r+1}ψ_rψ_{r+1} e(i) = (ψ_rψ_{r+1}ψ_r + 1) e(i);
   * e ≥ 3, j ≠ i ± 1, or i_r ≠ i_{r+2}, or all three equal: ordinary braid relation;
   * **e = 2** (i = (0,1,0) or (1,0,1)): Q̄ = −x_r + 2x_{r+1} − x_{r+2}, i.e.
     ψ_{r+1}ψ_rψ_{r+1} e(i) = (ψ_rψ_{r+1}ψ_r + x_r − 2x_{r+1} + x_{r+2}) e(i).
     (In characteristic 2, as in Theorem A at e = 2, this is (x_r + x_{r+2}) and Q = u² + v².)

`ncEval` (B.lean:113-114) evaluates a polynomial in the dots in a fixed monomial order; since the dots
commute this is ordinary evaluation (`ncEval_eq_pol`, B.lean:391).

**Same relations in y_r := −x_r** (the substitution `Q.lean`'s docstring says matches BK; I have not
checked BK): ψ_r y_{r+1} e(i) = (y_r ψ_r + δ) e(i), y_{r+1} ψ_r e(i) = (ψ_r y_r + δ) e(i);
ψ_r² e(i) = (y_{r+1} − y_r) if i_r → i_{r+1}, (y_r − y_{r+1}) if i_r ← i_{r+1},
(y_{r+1} − y_r)(y_r − y_{r+1}) if e = 2, 1 if unjoined, 0 if equal;
ψ_{r+1}ψ_rψ_{r+1} e(i) = ψ_rψ_{r+1}ψ_r e(i) + {−1 if i_r = i_{r+2} → i_{r+1};  +1 if
i_r = i_{r+2} ← i_{r+1};  −(y_r − 2y_{r+1} + y_{r+2}) if e = 2, i_r = i_{r+2} ≠ i_{r+1};  0 else} e(i),
where "i → j" means j = i + 1.  **This braid sign is the one item a paper-reader must compare with
BK (1.15).**  It is not a free choice: see §3.3.

### 1.4 Cyclotomic quotient (`C.lean:53-56, 73-74, 83-84`; `Q.lean:49`)
a_0(X) = X and a_i(X) = 1 for i ≠ 0.  R^{Λ₀}(ν) = R(ν) / ⟨ a_{i_1}(x_1) e(i) : i ∈ Seq ν ⟩
(two-sided ideal; x_1 is the dot on the **leftmost** strand).  So: x_1 e(i) = 0 when i_1 = 0, and
e(i) = 0 when i_1 ≠ 0.  When d = 0 the generator is 0 (no relation).

### 1.5 The product (`Q.lean:57-59`)
R^{Λ₀}_d := Π_{ν ∈ Sym(I, d)} R^{Λ₀}(ν), where `Sym I d` = multisets of size d on I
(Mathlib `Data/Sym/Basic.lean:43-44`).  Finite product with componentwise k-algebra structure, i.e.
the direct sum of all blocks of height d, zero blocks included (harmless).

## 2. The Hecke algebra side (`Defs.lean:26-27`, `P.lean:197-207`)
H_d(q) := `(CoxeterMatrix.A (d − 1)).HeckeAlgebra q` with natural-number subtraction.
`CoxeterMatrix.A n` (Mathlib `Coxeter/Matrix.lean:107-110`) on Fin n: m_ii = 1, m_ij = 3 if
|i − j| = 1, else 2; never 0 (= ∞), so every braid relation is imposed.  H_d(q) is the free
k-algebra on T_1,…,T_{d−1} (Lean's generator i is T_{i+1}) modulo
* (T_r − q)(T_r + 1) = 0 for every r (`P.lean:198`);
* for every ordered pair i ≠ j: `braidWord i j` = alternating word of length m_ij ending in j
  (Mathlib `Coxeter/Basic.lean:399-405`).  Checked by `decide`: braidWord 0 1 = [1,0,1],
  braidWord 0 2 = [0,2].  So T_r T_{r+1} T_r = T_{r+1} T_r T_{r+1} and T_r T_s = T_s T_r
  (|r − s| ≥ 2).  Both orders of each pair are listed (redundant, harmless).

d = 0 and d = 1: d − 1 = 0, no generators, no relations, H = FreeAlgebra k (Fin 0) ≅ k.
d = 2: k[T]/((T − q)(T + 1)).

## 3. Verdicts

**3.1 Vacuity.**  Theorem A: a field of characteristic e exists iff e is prime (`CharP` on a field
forces e prime or 0), so A is vacuous for composite e (e = 4, 6, …) and non-vacuous for every prime
e, including e = 2 (k = ZMod p).  That is the degenerate case's intended scope (e = char k).
Theorem B: non-vacuous for every e ≥ 2 (e.g. k = ℂ); for e = 2 it forces q = −1 and char k ≠ 2.
Neither theorem covers e = 0 (char 0 / q not a root of unity, BK's linear quiver), nor
levels > 1: scope restrictions, named as such ("level one", e = m + 2).
**No trivial truth/falsity found.**  Both sides are honest: the RHS's are the group algebra and the
standard presentation of H_d(q) (dimension d!), so an isomorphism forces dim R^{Λ₀}_d = d!, which
rules out a collapsed KLR side.

**3.2 Small cases (hand-checked from the relations above).**
* d = 0: one ν = ∅, one sequence, e = 1, no dots, all ψ = 0, no cyclotomic relation ⇒ k.  RHS k. ✓
* d = 1: ν = {i}: R = k[x_1]; i = 0 gives k, i ≠ 0 gives 0 ⇒ k.  kS_1 = H_1 = k. ✓
* d = 2, e ≥ 3: nonzero blocks only {0,1} and {0,e−1}, each k (ψ e(0j) = e(j0)ψ = 0, so
  0 = ψ² e(0j) = ±x_2 e(0j)); {0,0} = 0 (from 1.4 and 4: ψe = 0, then e = −ψx_2e = 0); unjoined
  {0,j}: e(0j) = ψ² e(0j) = 0.  Total k × k, = kS_2 (p ≥ 3) = H_2(q), q ≠ −1. ✓
* d = 2, e = 2 (the doubled edge): block {0,1} = k[x_2]/(x_2²) (from −(x_1 − x_2)² e = 0, x_1 e = 0);
  dim 2 = kS_2 in char 2 ≅ k[t]/t² ≅ H_2(−1) = k[T]/(T + 1)². ✓
* e = 3: wrap-around arrow 2 → 0 present, so Q₀₂(u,v) = v − u and Q₂₀ = u − v (decide/simp-checked).

**3.3 Do the KLR relations match the standard KLR relations for the cyclic quiver?  Yes.**
* All standard relation families are present (§1.3, items 1-6); none extra.
* Q is the quiver choice Q_ij(u,v) = (u − v)^{#(i→j)}(v − u)^{#(j→i)} (Rouquier's shape, up to
  orientation/sign convention), with Q_ij(u,v) = Q_ji(v,u) and unit leading coefficients; for e = 2
  it is −(u − v)², homogeneous of degree 2 as required for the doubled edge.
* Internal sign consistency **checked**: a sympy script
  (`scratchpad/polyrep.py`) verifies that, for e = 2, 3, 4 and
  every sequence of length 3, all of relations 4-6 hold in the polynomial representation
  (ψ_r = (f − s_r f)/(x_r − x_{r+1}) on equal labels, f ↦ (x_{r+1} − x_r)^{#(i_r→i_{r+1})} s_r f on
  distinct labels).  So the signs are mutually consistent: the Lean algebra acts on the standard
  polynomial representation, as a KLR algebra must.
* The braid sign is forced by the dot–crossing sign: computing x_r B − B x_{r+2} for
  B = ψ_rψ_{r+1}ψ_r − ψ_{r+1}ψ_rψ_{r+1} on e(iji) gives ±(Q(x_r,x_{r+1}) − Q(x_{r+2},x_{r+1})); with
  the opposite braid sign one would get 2(x_r − x_{r+2})Q̄ e(iji) = 0.  So if BK's printed (1.15)
  differs in sign from §1.3 under the same reading of "→", the discrepancy is in the reading of
  the arrow direction or of y = ±x, not a free choice (and in characteristic 2 the sign is moot).
* Cyclotomic relation: the standard level-one Λ₀ one, x_1^{⟨h_{i_1},Λ₀⟩} e(i) = 0, on the leftmost
  strand.  Sign of x vs y is irrelevant here.

**3.4 What the statement does not say** (fidelity notes, not errors).  (a) Only existence of an
abstract ungraded isomorphism of the whole algebras, not BK's blockwise R^{Λ₀}_α ≅ H_α or the
explicit generators/grading.  (b) The KLR side is a product over all multisets, the Hecke side has
no block decomposition: block matching is not asserted.

**3.5 Proof status.**  No `sorry`, `axiom`, `native_decide`, `implemented_by` or `extern` in
`BrundanKleshchev/` (grep).  `#print axioms` on both theorems, against the working-tree build of
`BrundanKleshchev/MainTheorem.olean` (17:59): `[propext, Classical.choice, Quot.sound]` for each.
