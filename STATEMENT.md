# What is proved, and what you have to trust

Lean's kernel checks that each theorem follows from the axioms.  It cannot check that a theorem says what we claim.  This
file is for that second check: it gives the statements, and the definitions they rest on.

## 1. The conjecture for symmetric groups and Hecke algebras

Library `KleshchevMartinConjecture`, file [MainTheorem.lean](KleshchevMartinConjecture/MainTheorem.lean).

For `e = m + 3 ≥ 3`, a simple module `D` and a short exact sequence `0 → D → X → D → 0`
(`f` injective, `g` surjective, `range f = ker g`), there is a section `s` with `g ∘ s = id`:

```lean
theorem KleshchevMartinConjecture.symmetricGroup (m : ℕ) (k : Type v) [Field k] [CharP k (m + 3)] (d : ℕ)
    {D X : Type v} [AddCommGroup D] [Module (MonoidAlgebra k (Equiv.Perm (Fin d))) D]
    [IsSimpleModule (MonoidAlgebra k (Equiv.Perm (Fin d))) D]
    [AddCommGroup X] [Module (MonoidAlgebra k (Equiv.Perm (Fin d))) X]
    (f : D →ₗ[MonoidAlgebra k (Equiv.Perm (Fin d))] X)
    (g : X →ₗ[MonoidAlgebra k (Equiv.Perm (Fin d))] D)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    ∃ s : D →ₗ[MonoidAlgebra k (Equiv.Perm (Fin d))] X, g.comp s = LinearMap.id

theorem KleshchevMartinConjecture.hecke (m : ℕ) (k : Type v) [Field k] (q : k)
    (hq : IsPrimitiveRoot q (m + 3)) (d : ℕ)
    {D X : Type v} [AddCommGroup D] [Module (IwahoriHecke k q d) D]
    [IsSimpleModule (IwahoriHecke k q d) D]
    [AddCommGroup X] [Module (IwahoriHecke k q d) X]
    (f : D →ₗ[IwahoriHecke k q d] X) (g : X →ₗ[IwahoriHecke k q d] D)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    ∃ s : D →ₗ[IwahoriHecke k q d] X, g.comp s = LinearMap.id
```

- **Trust.**  Beyond Mathlib, the statements use only `BrundanKleshchev.IwahoriHecke` (§3).
  The KLR algebras enter through the proofs only: `KleshchevMartin.theoremA_unconditional` is applied with BK's `Quiver.Q`,
  whose standing conditions are proved in `KleshchevMartinConjecture/Conditions.lean`.
- **No finiteness hypotheses.**  The theorem for KLR algebras assumes `D` and `X` finite-dimensional.
  Both algebras here are finite-dimensional, so every simple module is too, and so is every
  self-extension of one (`SelfExtSplits.of_finite`).
- **Universes.**  `D` and `X` live in the universe of `k`.
- **Not covered.**
  - `e = 2`, where the statement is false.  In characteristic 2, `kS_2 ≅ k[x]/(x²)`, and the regular
    module is a nonsplit self-extension of the trivial module.
  - Characteristic 0, and `q` not a root of unity.  There the algebras are semisimple, and the statement
    is classical.

## 2. The theorem for cyclotomic KLR algebras

Library `KleshchevMartin`.

**The main theorem of the paper.**
- **Setting:**
  - `k` is any field and `e ≥ 3`;
  - `Λ = Σ κᵢϖᵢ` is a dominant weight of type `A^{(1)}_{e−1}` with every `κᵢ ≤ 1`, for example `Λ = Λ₀`;
  - `R^Λ(β)` is the cyclotomic KLR algebra over `k`, for any `β ∈ ℕI`;
  - the parameters `Q` are KLR parameters with the standing conditions below.
- **Ungraded form.**  If `D` is a finite-dimensional simple `R^Λ(β)`-module, then every short exact sequence
  `0 → D → X → D → 0` with `X` finite-dimensional splits.
- **Graded form.**  If `D` is a finite-dimensional graded simple module, then for every `d ∈ ℤ` every graded short
  exact sequence `0 → D⟨d⟩ → Y → D → 0` has a degree-preserving splitting.  That is, `Ext¹(D, D⟨d⟩) = 0`.
- **Converse.**  The condition `κᵢ ≤ 1` is needed: if `κᵢ ≥ 2` for some `i`, then `R^Λ(αᵢ)` has a finite-dimensional
  simple module with a nonsplit self-extension.

In Lean (`KleshchevMartin/MainTheorem.lean`, `KleshchevMartin/Converse.lean`), with local notation written out, `e = n + 3`, `I = Fin (n + 3)` and
`κ : I → ℕ` (the paper writes `wᵢ` for `κᵢ`):

```lean
theorem theoremA_multiplicityFree (hκ : ∀ i, κ i ≤ 1) {β : Multiset I}
    {D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) β)} {f : D →ₗ[CycKLR k Q (cyc k κ) β] X}
    {g : X →ₗ[CycKLR k Q (cyc k κ) β] D} [IsSimpleModule (CycKLR k Q (cyc k κ) β) D]
    (E : SelfExtension f g) :
    letI := Module.restrictScalars k (CycKLR k Q (cyc k κ) β) D
    letI := Module.restrictScalars k (CycKLR k Q (cyc k κ) β) X
    FiniteDimensional k D → FiniteDimensional k X →
    ∃ s : D →ₗ[CycKLR k Q (cyc k κ) β] X, g.comp s = LinearMap.id

theorem theoremA_graded_multiplicityFree (hκ : ∀ i, κ i ≤ 1) {β : Multiset I}
    (D : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) κ β))
    (hD : IsGradedSimple (CycKLR.grade (AffineA.gradingDatum hQlin) κ β) D.grading) :
    ∀ (d : ℤ) (Y : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) κ β))
      (T : (D.shift d).ShortExact Y D),
      ∃ s : D.carrier →ₗ[CycKLR k Q (fun i => Polynomial.X ^ κ i) β] Y.carrier,
        PreservesGrading D.grading Y.grading s ∧ T.g.comp s = LinearMap.id

theorem exists_nonsplit_selfExtension (hi : 2 ≤ κ i) :
    ∃ (D X : ModuleCat.{v} (CycKLR k Q (cyc k κ) {i})) (f : D →ₗ[_] X) (g : X →ₗ[_] D),
      IsSimpleModule _ D ∧ SelfExtension f g ∧
      letI := Module.restrictScalars k (CycKLR k Q (cyc k κ) {i}) D
      letI := Module.restrictScalars k (CycKLR k Q (cyc k κ) {i}) X
      FiniteDimensional k D ∧ FiniteDimensional k X ∧
      ¬ ∃ s : D →ₗ[_] X, g.comp s = LinearMap.id
```

The case `Λ = Λ₀` is also stated separately, and follows from the general one:

```lean
theorem theoremA_unconditional {β : Multiset I} {D X : ModuleCat.{v} (CycKLR k Q (a k) β)}
    {f : D →ₗ[CycKLR k Q (a k) β] X} {g : X →ₗ[CycKLR k Q (a k) β] D}
    [IsSimpleModule (CycKLR k Q (a k) β) D]
    (E : SelfExtension f g) :
    letI := Module.restrictScalars k (CycKLR k Q (a k) β) D
    letI := Module.restrictScalars k (CycKLR k Q (a k) β) X
    FiniteDimensional k D → FiniteDimensional k X →
    ∃ s : D →ₗ[CycKLR k Q (a k) β] X, g.comp s = LinearMap.id

theorem theoremA_graded_unconditional {β : Multiset I}
    (D : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) AffineA.n β))
    (hD : IsGradedSimple (CycKLR.grade (AffineA.gradingDatum hQlin) AffineA.n β) D.grading) :
    ∀ (d : ℤ) (Y : GFin (CycKLR.grade (AffineA.gradingDatum hQlin) AffineA.n β))
      (T : (D.shift d).ShortExact Y D),
      ∃ s : D.carrier →ₗ[CycKLR k Q (fun i => Polynomial.X ^ AffineA.n i) β] Y.carrier,
        PreservesGrading D.grading Y.grading s ∧ T.g.comp s = LinearMap.id
```

The four forms of the theorem also take the standing conditions on `Q` as explicit arguments `hQ hlead hdeg hQlin`, and
nothing else.  The converse holds for every `Q`.  The field `k`, the number `n`, `Q` and the block `β` are arbitrary.

### The standing conditions on `Q`
`Q : I → I → MvPolynomial (Fin 2) k` gives the KLR parameters `Q_{jl}(u, v)`:
- `hQ : KLRSymm Q`: `Q_{jl}(u, v) = Q_{lj}(v, u)`.
- `hQlin`: for `j ≠ l`, `Q_{jl} = c · (u − v)^{−a_{jl}}` for a unit `c ∈ k`.  So `Q_{jl}` is a unit constant for
  non-adjacent `j`, `l`, and `c(u − v)` for adjacent ones.
- `hlead`, `hdeg`: the leading coefficient in `v` is a unit, and the degree in `v` is `−a_{jl}`.  Both follow from
  `hQlin`, and are kept for the lemmas that use them.

These are the usual parameters of type `A^{(1)}_{e−1}`.  `KleshchevMartin/NonVacuity.lean` instantiates the
theorems at the concrete `AffineA.Q` over an arbitrary field, so the conditions are satisfiable.

### Definitions the statements depend on
Computed by following the statements and the bodies of the definitions they mention, not proofs.
- **`KleshchevMartin`** (6 definitions):
  - `SelfExtension f g`: `f` injective, `g` surjective, `range f = ker g` (`Theorem/SelfExtension.lean`).
  - `AffineA.RD`: the weight datum of the cycle Cartan matrix, with `⟨h_i, α_j⟩ = a_{ij}`.
  - `AffineA.n i = if i = 0 then 1 else 0`, i.e. `Λ₀`.
  - `AffineA.a k i = X ^ n i`, the cyclotomic polynomials.
  - `AffineA.cyc k κ i = X ^ κ i`, the cyclotomic polynomials for `Λ = Σ κᵢϖᵢ`.
  - `AffineA.gradingDatum`: dots in degree 2, a crossing of colours `i, j` in degree `−a_{ij}`.  This is the
    standard KLR grading of Khovanov–Lauda I.
- **categorification-lean** (A. Ellis), at the commit pinned in `lake-manifest.json` (77 declarations):
  - `KLRAlgebra`: generators `e(ν)`, `x_a`, `ψ_a` and relations `Rel` with parameters `Q`, the presentation of
    Khovanov–Lauda I and Rouquier;
  - `CycKLR`: the quotient by the cyclotomic ideal generated by `a_{ν_1}(x_1) e(ν)`;
  - `KLRSymm`, `polyInY`, `cartan`;
  - the graded-module layer `Graded.GMod`, `GFin`, `IsGradedSimple`, `PreservesGrading`, `GFin.ShortExact`,
    `shift`;
  - `GradingDatum` and `CycKLR.grade`.
- **Mathlib** for everything else: modules, linear maps, `MvPolynomial`, `SimpleGraph.cycleGraph`,
  `FiniteDimensional`, `IsSimpleModule`.
- **Conventions.**  `E_i` is restriction (Ellis's `globalF`) and `F_i` is induction (`globalE`).  Ellis indexes
  the weight of the block `β` by `β − Λ`, the negative of the paper's `Λ − β`.

## 3. The Brundan–Kleshchev isomorphism at level one

Library `BrundanKleshchev`.

Let $k$ be a field, $d \ge 0$ and $e = m + 2 \ge 2$. Write $R^{\Lambda_0}_d$ for the
level-one cyclotomic Khovanov–Lauda–Rouquier (KLR) algebra on $d$ strands for
Brundan and Kleshchev's quiver $\Gamma_e$ and the fundamental weight $\Lambda_0$.
Taking all residue contents together, the [BK09 Main Theorem](https://arxiv.org/abs/0808.2032v4)
at this weight gives the following isomorphisms of $k$-algebras.

- **Symmetric group.** If $k$ has prime characteristic $e$, then $R^{\Lambda_0}_d \cong kS_d$,
  the group algebra of the symmetric group on $d$ letters.
- **Hecke algebra.** If $q \in k$ is a primitive $e$-th root of unity, then
  $R^{\Lambda_0}_d \cong H_d(q)$, the Iwahori–Hecke algebra of $S_d$.

These are the signatures in [MainTheorem.lean](BrundanKleshchev/MainTheorem.lean),
in the `BrundanKleshchev` namespace.

```lean
theorem brundanKleshchev_symmetricGroup (m : ℕ) (k : Type*) [Field k] [CharP k (m + 2)]
    (d : ℕ) :
    Nonempty (CycKLRΛ₀ m k d ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin d)))

theorem brundanKleshchev_hecke (m : ℕ) (k : Type*) [Field k] (q : k)
    (hq : IsPrimitiveRoot q (m + 2)) (d : ℕ) :
    Nonempty (CycKLRΛ₀ m k d ≃ₐ[k] IwahoriHecke k q d)
```

`Nonempty (R ≃ₐ[k] A)` asserts the existence of an **ungraded** $k$-algebra isomorphism.
The proofs construct a map, but the statements specify neither its values on generators
nor a correspondence between individual blocks. They make no claim about a grading.
The case $e = 0$ and higher levels are outside their scope.

#### When the hypotheses hold

- `CharP k (m + 2)` means that $n \cdot 1_k = 0$ exactly when $e$ divides $n$.
  Since $k$ is a field and $e > 0$, this forces $e$ to be prime. Every prime $p$
  occurs over `ZMod p`, including `ZMod 2` at $e = 2$.
- `IsPrimitiveRoot q (m + 2)` means that $q^e = 1$ and $q^n = 1$ implies $e \mid n$.
  Thus $q$ has order exactly $e$, so $q \ne 0$ and $q \ne 1$. Every $e \ge 2$ occurs over $\mathbb C$.
  In positive characteristic $p$, this requires $p \nmid e$. At $e = 2$ the hypothesis
  is equivalent to $q = -1$ and $\operatorname{char} k \ne 2$. For example, take $-1$ in $\mathbb Q$.
- Both statements include $d = 0$ and $d = 1$. In either case $S_d$ is trivial, there are no
  Hecke generators and both target algebras are isomorphic to $k$.

### Definitions the statements depend on

Run `lake env lean scripts/StatementDeps.lean` to reproduce the inventory below.
[StatementDeps.lean](scripts/StatementDeps.lean) starts at the two theorem types,
follows definition bodies and constructor types, skips proofs and stops at Mathlib
and Lean core. Those libraries supply the field and characteristic predicates,
primitive roots, algebra equivalences, finite multisets, polynomial and quotient
constructions, and the group algebra `MonoidAlgebra k (Equiv.Perm (Fin d))`.

#### BrundanKleshchev (5)

[Quiver.lean](BrundanKleshchev/Quiver.lean) defines the four ingredients on the KLR side.

1. `Quiver.arrows` counts the arrows $i \to j$ in $\Gamma_e$. The vertices are
   $I = \mathbb Z/e\mathbb Z$, represented by `Fin (m + 2)`. There is one arrow from
   $i$ to $i+1$ modulo $e$ and no others. This includes $e-1 \to 0$ and gives
   $0 \rightleftarrows 1$ at $e = 2$.
2. `Quiver.Q` gives the crossing polynomials. In categorification-lean's variables,
   $u$ is the **left** dot (`X 0`) and $v$ the right dot (`X 1`). We have $Q_{ii}=0$ and
   $Q_{ij}(u,v)=(u-v)^{\#(i\to j)}(v-u)^{\#(j\to i)}$ for $i \ne j$.
   Thus a single forward arrow gives $u-v$, a single reverse arrow gives $v-u$,
   unjoined vertices give $1$, and the doubled edge gives $-(u-v)^2$.
3. `Quiver.a` gives the cyclotomic polynomials for $\Lambda_0$. We have $a_0(X)=X$
   and $a_i(X)=1$ for $i \ne 0$. On a word starting with residue zero the first dot
   vanishes, and on any other nonempty word the idempotent itself vanishes.
4. `CycKLRΛ₀` forms the finite product $\prod_\nu R^{\Lambda_0}(\nu)$ over
   `ν : Sym (Fin (m + 2)) d`, the multisets of $d$ residues. Each factor is the
   cyclotomic quotient for words of content $\nu$, with the above $Q$ and $a$.
   Multiplication is componentwise.

[Defs.lean](BrundanKleshchev/Defs.lean) defines `IwahoriHecke` as LieLean's
presented Hecke algebra for Mathlib's type A Coxeter matrix `CoxeterMatrix.A (d - 1)`.
Subtraction on natural numbers truncates at zero. Generator `r : Fin (d - 1)`
corresponds to $T_{r+1}$.

#### LieLean (2)

In [Presentation.lean](https://github.com/apellis/lie-lean/blob/47d1d28608a0df36b59fd012640cc6941e45643a/LieLean/GroupTheory/Coxeter/Hecke/Presentation.lean),
`CoxeterMatrix.HeckeRel` imposes the quadratic and braid relations on the free
$k$-algebra. In type A they read

$$
(T_r-q)(T_r+1)=0,\qquad
T_r T_{r+1} T_r=T_{r+1} T_r T_{r+1},\qquad
T_r T_s=T_s T_r \quad (|r-s|>1).
$$

`CoxeterMatrix.HeckeAlgebra` is the quotient by these relations.

#### categorification-lean (27)

Names below are relative to `Categorification.KLR` except for the fully qualified
adjacent transposition. The presentation is in [KLR/Basic.lean](https://github.com/apellis/categorification-lean/blob/0fe8f474ce4b9ac61a9ebc23090ad79b435394e6/Categorification/KLR/Basic.lean).

**Words and action (6)**

- `Seq` assigns to $\nu$ the words $\mathbf i=(i_1,\ldots,i_d)$ whose multiset of
  residues is $\nu$. `Seq.lbl` reads the residue at a position.
- `Seq.instDecidableEq` provides equality tests for words and `Seq.instFintype`
  provides the finite enumeration used to sum the idempotents.
- `Seq.instMulActionPermFinCard` permutes positions, so $(w \cdot \mathbf i)_{w(r)}=i_r$.
  `Categorification.TypeA.sadj` in [TypeA/Basic.lean](https://github.com/apellis/categorification-lean/blob/0fe8f474ce4b9ac61a9ebc23090ad79b435394e6/Categorification/TypeA/Basic.lean)
  swaps positions $r,r+1$ and acts as the identity outside the valid range.

**Free generators and relations (10)**

- `Gen` has constructors `Gen.idem` for words, `Gen.dot` for strands and `Gen.cross`
  for adjacent crossings. `fe`, `fx` and `fψ` insert these symbols into the free algebra.
- `Rel` gives the KLR relations, including the rule that a crossing indexed by
  $r \in \mathbb N$ vanishes if $r+1 \ge d$ in Lean's indexing.
- `ncEval` evaluates monomials in a fixed variable order, which gives ordinary
  polynomial evaluation once the dots commute. `qbar` computes the polynomial
  divided difference $(Q(a,b)-Q(c,b))/(a-c)$ for the braid relation.

**Presented algebra (6)**

- `KLRAlgebra` is the quotient $R(\nu)$ of the free algebra by `Rel`.
  `KLRAlgebra.mk` is the quotient map. `KLRAlgebra.e` and `KLRAlgebra.x`
  are the images of the idempotents and dots used in the cyclotomic relation.
- `KLRAlgebra.instRing` and `KLRAlgebra.instAlgebra` give the induced ring
  and $k$-algebra structures.

**Cyclotomic quotient (5)**

- In [KLR/Cyclotomic.lean](https://github.com/apellis/categorification-lean/blob/0fe8f474ce4b9ac61a9ebc23090ad79b435394e6/Categorification/KLR/Cyclotomic.lean),
  `KLRAlgebra.cycElt` is $a_{i_1}(x_1)e(\mathbf i)$ on the first strand (numbered
  from one here), or zero for the empty word. `KLRAlgebra.CycRel` sets each such
  element equal to zero.
- `CycKLR` is the resulting quotient $R^{\Lambda_0}(\nu)$ for our $Q$ and $a$.
  `CycKLR.instRing` and `CycKLR.instAlgebra` supply its ring and $k$-algebra structures.

### Comparing conventions with BK09

Lean strand `r` is BK's strand `r + 1`. Once both sides are numbered from one,
the dot convention is **$y_r = -x_r$**, with $y_r$ from BK and $x_r$ from categorification-lean.
Idempotents and crossings are unchanged. The Jucys–Murphy eigenvalue associated
to residue $i$ is a separate scalar, `(i.val : k)` in the symmetric group case
and `q ^ i.val` in the Hecke case.

With this substitution and `Quiver.Q`, the cyclotomic presentation agrees exactly
with BK09 (1.6)–(1.15), including the doubled edge at $e=2$.
[KLR/LiftBK.lean](BrundanKleshchev/KLR/LiftBK.lean) constructs the map out of
the quotient from any family satisfying those relations.

| BK09 | Relation in the library |
| --- | --- |
| (1.6) | The cyclotomic relation on the leftmost strand for `Quiver.a` |
| (1.7)–(1.11) | Orthogonal idempotents summing to one, their interaction with dots and crossings, commuting dots and distant commutations |
| (1.12), (1.13) | `dot_cross_left` and `dot_cross_right` respectively, with $x=-y$ |
| (1.14) | `cross_sq` uses $Q_{ij}(-y_r,-y_{r+1})$ for consecutive labels $i,j$ |
| (1.15) | `braid` evaluates `qbar` at the three negated BK dots |

For example, on alternating labels $i,j,i$ with $i \ne j$ at $e=2$,
$Q_{ij}(u,v)=-(u-v)^2$ gives the divided difference $-a+2b-c$. Thus (1.15) reads

$$
(\psi_r\psi_{r+1}\psi_r-\psi_{r+1}\psi_r\psi_{r+1})e(\mathbf i)
= (y_r-2y_{r+1}+y_{r+2})e(\mathbf i).
$$

## 4. Axioms and checks

`scripts/check.sh` runs all of these.
- **Build.**  `lake build` compiles everything, with warnings treated as errors.
- **Axioms.**  `scripts/AxiomAudit.lean` checks that every declaration of the three libraries uses only `propext`,
  `Classical.choice` and `Quot.sound`.  In particular there is no `sorry`.
- **Statements.**  Four files print the fully elaborated statements, and the check compares their SHA-256 hashes with
  the recorded ones: `scripts/ConjectureStatements.lean` (§1), `scripts/HigherStatements.lean` and
  `scripts/FinalStatements.lean` (§2, for general `Λ` and for `Λ₀`), `scripts/BrundanKleshchevStatements.lean` (§3).
  The body of a definition can change without changing these hashes, so the definitions listed above also need review.
- **Definitions.**  `scripts/StatementDeps.lean` lists every definition that the statements depend on, outside Mathlib.
- **Reviews.**  For each group of statements, an AI agent translated the Lean back into ordinary mathematics; see [reviews/](reviews).
- **Versions.**  [lake-manifest.json](lake-manifest.json) pins every library, and [lean-toolchain](lean-toolchain) pins
  Lean.
