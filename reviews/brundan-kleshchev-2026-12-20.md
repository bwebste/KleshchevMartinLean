# Back-translation of `BrundanKleshchev/Statements.lean`

Reviewer: blind fidelity review (paper, PLAN/NOTES/DECISIONS/README and `refs/` not read;
docstrings not trusted).  Pins: categorification-lean `9e94f5f`, LieLean `47d1d28`,
Mathlib `d13f23b`.  Conventions below were checked by reading the definitions and, where
marked, by elaborating a scratch file against the built oleans (all `example`s went through).

Throughout, `e = m + 3` (so `e ≥ 3`), `I = Fin e = {0, 1, …, e−1}` with its *numerical*
order, and positions/strands are numbered `0, …, d−1` (I write them `1, …, d` below, as in
the usual KLR notation, shifting the Lean index by one).

## 1. The two theorems

### `brundanKleshchev_symmetricGroup` (Statements.lean:32–35)

*Let `m, d ∈ ℕ`, `e = m+3`, and let `k` be a field of characteristic `e`.  Then there exists
an isomorphism of `k`-algebras `R^{Λ₀}_d ≅ k S_d`.*

- `k S_d` is `MonoidAlgebra k (Equiv.Perm (Fin d))`: the group algebra of the group of
  permutations of `{0,…,d−1}` (product = composition).  Its algebra structure is Mathlib's.
- `R^{Λ₀}_d` is `CycKLRLevelOne m k d` (Defs.lean:36–38), described in §2.  It is the
  product algebra `∏_ν R^{Λ₀}(ν)` over all multisets `ν` of size `d` in `I`, with
  componentwise operations (instance is `Pi.algebra`; checked by `rfl`).
- "Isomorphism" is `Nonempty (_ ≃ₐ[k] _)`: existence of a bijective ring map commuting with
  the structure maps from `k`.  No grading, no prescribed images of generators.

Since `k` is a field and `e > 0`, `CharP k e` forces `e` to be prime (Mathlib
`CharP.char_is_prime_or_zero`; checked: `[Field k] [CharP k 4] ⊢ False`).  So the content is:
**for every prime `p ≥ 3`, every field `k` of characteristic `p`, and every `d ≥ 0`,
`R^{Λ₀}_d` of the `p`-cycle is isomorphic to `k S_d`.**

### `brundanKleshchev_hecke` (Statements.lean:41–44)

*Let `m, d ∈ ℕ`, `e = m+3`, `k` a field, and `q ∈ k` a primitive `e`-th root of unity
(`q^e = 1`, and `q^l = 1 ⇒ e ∣ l`).  Then `R^{Λ₀}_d ≅ H_d(q)` as `k`-algebras.*

- `R^{Λ₀}_d` is the same algebra as above, now over a field of any characteristic (necessarily
  not dividing `e`, since a primitive `e`-th root exists).  It does not depend on `q`.
- `H_d(q)` is `IwahoriHecke k q d = (CoxeterMatrix.A (d−1)).HeckeAlgebra q` (Defs.lean:43–44),
  `d − 1` truncated.  Unfolded (Presentation.lean:197–207, Mathlib Coxeter/Basic.lean:399–405,
  Coxeter/Matrix.lean:107–110): the free `k`-algebra on `T_0, …, T_{d−2}` modulo
  - `(T_i − q)(T_i + 1) = 0` for each `i`  (i.e. `T_i² = (q−1)T_i + q`);
  - for `i ≠ j`, `m_ij ≠ 0`: `braidWord i j = braidWord j i`, where `m_ij = 3` if `|i−j| = 1`
    and `2` otherwise, and `braidWord i j` is the alternating word of length `m_ij` *ending
    in `j`*.  Checked: `braidWord 0 1 = [1,0,1]`, `braidWord 0 2 = [0,2]`.  So the relations
    are `T_iT_{i+1}T_i = T_{i+1}T_iT_{i+1}` and `T_iT_j = T_jT_i` for `|i−j| ≥ 2`.
  This is the standard Iwahori–Hecke algebra of `S_d` with `(T−q)(T+1) = 0`.
- `d = 0, 1`: index set `Fin 0`, no generators, no relations: `H = k`.  `d = 2`:
  `k[T]/((T−q)(T+1))`.

## 2. The definitions used

**`AffineA.Q`** (AffineA.lean:67–71), `Q_{ij} ∈ k[u,v]` (`u = X 0`, `v = X 1`):
- `Q_{ii} = 0`;
- `i, j` adjacent in `cycleGraph e` (Mathlib CycleGraph.lean:29–33: `i − j = ±1` in `ℤ/e`)
  and `i < j` numerically: `Q_{ij} = u − v`;  adjacent and `i > j`: `Q_{ij} = v − u`;
- not adjacent: `Q_{ij} = 1`.
So the graph is the `e`-cycle `0 – 1 – ⋯ – (e−1) – 0`, and each edge is oriented from the
numerically smaller to the larger endpoint (an *acyclic* orientation).  Checked for `e = 3`:
`Q_{01} = u − v`, `Q_{02} = u − v`, `Q_{20} = v − u`; for `e = 4`: `Q_{02} = 1`.
In particular the wrap-around edge `{e−1, 0}` has `Q_{e−1,0} = v − u`, the *opposite* sign
from what the cyclic orientation `i → i+1` would give.  `Q_{ji}(u,v) = Q_{ij}(v,u)` (`hQ`).

**`AffineA.n`, `AffineA.a`** (AffineA.lean:40, 45): `n_0 = 1`, `n_i = 0` (`i ≠ 0`);
`a_i(u) = u^{n_i}`, i.e. `a_0 = u`, `a_i = 1` for `i ≠ 0`.

**Not used by the statements:** `AffineA.RD` (lines 26–34, the cycle Cartan matrix as a
weight datum), `AffineA.Λ` (line 37), and the lemmas `hn, ha, hΛ, hsl, hQ, hlead, hdeg, hQlin`
(proof infrastructure only; they cannot change the statements).  `Data.lean` is not imported
by `Statements.lean` and was not reviewed.

**`KLRAlgebra k Q ν`** (Basic.lean:160–230), for a multiset `ν` of size `n` in `I`.
`Seq ν` (62–63) = sequences `i = (i_1,…,i_n) ∈ I^n` whose multiset of entries is `ν`;
`S_n` acts by `(w·i)_a = i_{w⁻¹(a)}` (92–97); `s_r = (r, r+1)` (TypeA/Basic.lean:49–50).
Free `k`-algebra on `e(i)` (`i ∈ Seq ν`), `x_1,…,x_n`, `ψ_r` (`r ∈ ℕ`), modulo:
1. `e(i)e(j) = δ_{ij} e(i)`, `Σ_i e(i) = 1`;
2. `x_a e(i) = e(i) x_a`; `ψ_r e(i) = e(s_r i) ψ_r`;
3. `ψ_r = 0` for `r ≥ n` (Lean: `ψ_j = 0` for `j + 1 ≥ n`, zero-based);
4. `x_a x_b = x_b x_a`; `ψ_r ψ_s = ψ_s ψ_r` for `|r − s| > 1`; `x_a ψ_r = ψ_r x_a` for
   `a ∉ {r, r+1}`;
5. `(x_r ψ_r − ψ_r x_{r+1}) e(i) = δ_{i_r, i_{r+1}} e(i)` and
   `(ψ_r x_r − x_{r+1} ψ_r) e(i) = δ_{i_r, i_{r+1}} e(i)`;
6. `ψ_r² e(i) = 0` if `i_r = i_{r+1}`, else `Q_{i_r i_{r+1}}(x_r, x_{r+1}) e(i)`
   (first variable = left strand; `ncEval` (113–114) orders monomials `x_r^a x_{r+1}^b`,
   harmless since the `x` commute);
7. `(ψ_rψ_{r+1}ψ_r − ψ_{r+1}ψ_rψ_{r+1}) e(i) = Q̄_{i_r i_{r+1}}(x_r,x_{r+1},x_{r+2}) e(i)` if
   `i_r = i_{r+2} ≠ i_{r+1}`, else `0`, where `Q̄(a,b,c) = (Q(a,b) − Q(c,b))/(a − c)`
   (`qbar`, 126–128, proved equal to this by `qbar_spec`).
For the `Q` above: `Q̄ = +1` when `i_r < i_{r+1}` adjacent, `−1` when `i_r > i_{r+1}` adjacent,
`0` when non-adjacent.  So `ψ_r² e(i)` is `e(i)` (non-adjacent), `±(x_r − x_{r+1})e(i)`
(adjacent), `0` (equal).

**`CycKLR k Q a ν`** (Cyclotomic.lean:53–84): `KLRAlgebra` modulo the two-sided ideal
generated by `a_{i_1}(x_1) e(i)` for all `i ∈ Seq ν` (nothing if `n = 0`).  Here: `x_1 e(i) = 0`
if `i_1 = 0`, and `e(i) = 0` if `i_1 ≠ 0` — the standard level-one `Λ₀` cyclotomic relation
on the leftmost strand.

**`CycKLRLevelOne m k d`** (Defs.lean:36–38): `∏_{ν ∈ Sym(I, d)} CycKLR k Q a ν`,
`Sym(I,d)` = multisets of size `d` (finite, so this is `⊕_ν`).

**`IwahoriHecke k q d`**: see §1.

## 3. Verdicts

1. **Both statements are faithful level-one Brundan–Kleshchev statements, as far as a blind
   reading can tell.**  LHS = standard `R^{Λ₀}_d = ⊕_{|ν|=d} R^{Λ₀}(ν)` for the quiver of type
   `A^{(1)}_{e−1}`; RHS = `k S_d`, resp. `H_d(q)` with `(T−q)(T+1) = 0`.  I found nothing that
   makes either statement trivially true or false.
2. **KLR sign conventions are internally consistent.**  Relation 5 carries `+δ` and relation 7
   carries `+Q̄` for `ψ_rψ_{r+1}ψ_r − ψ_{r+1}ψ_rψ_{r+1}`.  I checked this pairing in the
   polynomial representation (`ψ_r` = Demazure operator `(f − s_r f)/(x_r − x_{r+1})` on equal
   labels, `f ↦ g·s_r f` with `g_{ij}g_{ji}`-factorisation of `Q` otherwise): on `e(iji)`,
   `i<j` adjacent, `ψ₁ψ₂ψ₁ − ψ₂ψ₁ψ₂ = +1` as required.  The other consistent convention
   (`−δ`, `−Q̄`; the one I recall from Kang–Kashiwara/Rouquier, not checked against a source)
   differs by `ψ_r ↦ −ψ_r`, so the algebras are isomorphic.
3. **Orientation of the cycle is linear, not cyclic** (AffineA.lean:68–70).  The edge
   `{e−1, 0}` gets `Q_{e−1,0} = v − u`, whereas orienting `i → i+1` would give it the same
   sign as the other edges.  This does **not** affect the statements: replacing
   `ψ_r e(i)` by `λ_{i_r i_{r+1}} ψ_r e(i)` with `λ_{ii} = 1`, `λ_{ij}λ_{ji} = −1` on that edge
   rescales `Q_{ij}, Q_{ji}` by `−1`, is compatible with relations 2–7 (both sides of 7 scale
   by `λ_{ij}λ_{ji}`) and fixes the cyclotomic ideal.  Since only `Nonempty (≃ₐ)` is asserted,
   the choice is immaterial; it would matter for a statement that names the BK map.
4. **Vacuity, degenerate case.**  `[Field k] [CharP k (m+3)]` is unsatisfiable whenever `m+3`
   is composite (`m = 1, 3, 5, 6, …`); for those `m` the theorem is vacuously true.  For
   `m+3 = p` prime it is satisfiable (`ZMod p`).  This matches "e = char k" but means the
   theorem is a statement about primes `p ≥ 3` only.  Excluded and *not* covered: `char k = 0`
   (`e = 0`) and `char k = 2` (`e = 2`).
5. **Vacuity, nondegenerate case.**  `IsPrimitiveRoot q (m+3)` is satisfiable for every `m`
   (e.g. `ℂ`, `ζ_e`; or mixed characteristic, `k = 𝔽_7`, `q = 2`, `e = 3`).  It forces
   `q ≠ 0, ±1`.  Excluded: `q = −1` (`e = 2`) and `q` not a root of unity (`e = 0`).  `q = 1` is
   (correctly) the other theorem.
6. **Edge cases**, worked by hand from the definitions:
   `d = 0`: one `ν = ∅`, one sequence, `e(∅) = 1`, all `ψ_r = 0`, no dots, cyclotomic relation
   empty: LHS `= k`; `k S_0 = k`; `H = k` (`Fin 0`).  ✓
   `d = 1`: `R({i}) = k[x]`; cyclotomic gives `k` for `i = 0`, `0` for `i ≠ 0`: LHS `= k`; RHS
   `k`. ✓
   `d = 2`: only `ν = {0,1}` and `{0,e−1}` survive, each `= k` (`ψ e(0j) = e(j0)ψ = 0`, so
   `0 = ψ²e(0j) = ±(x_1 − x_2)e(0j)`, hence `x_2 e(0j) = 0`); `{0,0}` gives `0` (level one),
   non-adjacent `{0,j}` gives `0` (`ψ²e = e`).  LHS `= k × k`.  `k S_2 ≅ k × k` since
   `char k ≠ 2`; `H_2(q) ≅ k × k` since `q ≠ −1`.  ✓  (This uses `e ≥ 3`, so `1 ≠ e−1`.)
7. **Strength.**  Only the *existence* of an ungraded `k`-algebra isomorphism is asserted.  BK's
   theorem (as I understand the standard statement) gives an explicit isomorphism, sending
   `e(i)` to idempotents projecting onto generalised eigenspaces of the Jucys–Murphy elements,
   and hence a grading on `kS_d`/`H_d(q)`.  The Lean statements are strictly weaker in that
   respect; a proof could in principle use any isomorphism.  Not a fidelity bug if existence is
   the intended target, but the names/docstrings ("Main Theorem") slightly overstate.
8. **Universes / instances.**  `k : Type u`; both sides live in `Type u` (`Fin e`, `Gen ν`,
   `Perm (Fin d)` are in `Type 0`).  The algebra structure on the product is `Pi.algebra`
   (checked `rfl`), on `CycKLR` and `HeckeAlgebra` it is `RingQuot`'s.  No issues found.
9. **Cosmetic.**  `CycKLRLevelOne` asks for `[Field k]` but only needs `CommRing`;
   `IwahoriHecke` asks for `CommRing`.  The Defs.lean docstring (lines 15–26) agrees with
   what the Lean says, including "generator `i` is `T_{i+1}`" and `d = 0, 1 ⇒ k`.

## Addendum (2026-12-20): the e ≥ 2 restatement
The statements were restated for every `e = m + 2 ≥ 2` over BK's quiver `Γ_e` (`BrundanKleshchev/Quiver.lean`):
`Q_ij = (x_r − x_{r+1})^{#(i→j)} (x_{r+1} − x_r)^{#(j→i)}` for `i ≠ j` (`#(i→j) = 1` iff `j = i + 1` mod `e`),
`Q_ii = 0`; `a_0 = X`, `a_i = 1` otherwise; hypotheses `CharP k (m+2)` and `IsPrimitiveRoot q (m+2)`.
The supervisor checked `KLRSymm` and sample values (`e = 2, 3`) in Lean, and the match with BK09 (1.12)–(1.15)
under `y = −x` by hand.  Ben read the definitions and statements and approved them (2026-12-20).
