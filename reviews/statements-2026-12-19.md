# Back-translation of the frozen statements: "Ungraded self-extensions at level one"

Independent review, 2026-12-19. Sources read:

- `S` = `scratchpad/StatementsNew.lean`, lines 27–137 (the earlier part, nilHecke and bubble, is out of scope).
- `H` = `scratchpad/H.lean` (structure `Hypotheses`, fields h1–h4); its approved reading is
  `scratchpad/hypotheses-backtranslation.md` ("HB" below).
- `SE` = `scratchpad/SelfExtension.lean` (identical to `KleshchevMartin/SelfExtension.lean` on `main`, checked with `diff`).
- `Crystal`, `DividedPowers`, `Central`, `AffineA` = `KleshchevMartin/*.lean` at `origin/codex/constitution-failed`
  (`Crystal` and `DividedPowers` are byte-identical to `main`).
- Ellis = `.lake/packages/Categorification/Categorification/…`.
- Paper = `scratchpad/paper/kleshchev-martin.tex`: §4 l.627–711, §5 l.713–813.

**Elaboration check.** I put `H.lean` and the section under review into one scratch file
(`scratchpad/sreview/Combined.lean`). It compiles against the built oleans with `lake env lean` in 35 s.
`#print axioms theoremA` gives `propext, sorryAx, Classical.choice, Quot.sound`, where `sorryAx` is the expected open target.
The `#check` output agrees with every literal reading below:
- there are no hidden implicit hypotheses;
- `hQ, hlead, hdeg, hQlin` are explicit arguments of every theorem;
- everything lives in `ModuleCat.{v}`, where `k : Type v`.

---

## 0. Standing notation

I use HB §0 throughout. In particular:
- e = n+3 ≥ 3 and I = ℤ/e;
- B β = R^{Λ₀}(β), the level-one cyclotomic KLR algebra of the multiset β;
- a_{ij} = `RD.pair (RD.iY i) (RD.iX j)`: 2 on the diagonal, −1 exactly when i, j are neighbours on the e-cycle, 0 otherwise;
- `placed D` = `restrictPow RD Λ c D 0`, which does not depend on the colour c: the family with D in block β and 0 in every other block;
- ε_i, φ_i are as in HB (ε_i(D) = max{m : E_i^m D ≠ 0}, φ_i = ε_i + ⟨h_i, Λ₀ − β⟩ ∈ ℤ);
- E_i^{(m)} = `dividedE i m` and F_i^{(m)} = `dividedF i m`, acting on families;
- z_{ℓ,r} ∈ Z(B β) is the r-th elementary symmetric polynomial in the dots on strands of colour ℓ (`Central:18`).

**The parameters Q** (`S:76–82`).
- `hQlin`: for j ≠ l, Q_{jl}(u,v) = c_{jl}(u−v)^{−a_{jl}} with c_{jl} ∈ k^×.
- `hQ` (KLRSymm): Q_{lj}(u,v) = Q_{jl}(v,u).
- `hlead` and `hdeg` follow from `hQlin` and the symmetry of the Cartan matrix, so they add no strength.
- Q_{ii} never enters the relations (Ellis `KLR/Basic.lean:210–215`).
- Every admissible Q gives an algebra isomorphic to the standard one: rescale the crossing ψ_k e(**i**) by a scalar depending only on (i_k, i_{k+1}). Each relation is homogeneous under this, so each edge constant can be normalised. [checked by hand]

**Self-extensions** (`SE:13–17`, `27`, `157–199`).
- `SelfExtension f g` says that 0 → D →f X →g D → 0 is exact: f is injective, g is surjective, and im f = ker g.
- ν := f∘g : X → X, and ν² = 0.
- For D simple, every central b ∈ B β that kills D satisfies b|_X = χ(b)·ν for a unique χ(b) ∈ k (`chi_eq_iff`, `SE:175`).
  - Uniqueness holds because ν ≠ 0. Existence uses End(D) = k, which follows from KL I Cor. 3.19 and is proved with no extra assumption on k.
  - So χ does not depend on any choice made in the proofs.
- `series ℓ : ℕ → k` has `series ℓ 0 = 0` and `series ℓ r = (−1)^r χ(z_{ℓ,r})` for r ≥ 1.
  - Equivalently (`p_coeff`, `SE:214`), with p_ℓ(u) = ∏_{colour ℓ}(u − y_a) and b_ℓ the number of ℓ-strands:
    p_ℓ(u)|_X = u^{b_ℓ}(1 + c_ℓ(X)(u)·ν), where c_ℓ(X)(u) := Σ_{r≥1} series ℓ r · u^{−r}.
  - This is the ungraded series Ben specified.
  - For a graded X (ν of degree d), only the coefficient r = d/2 can be nonzero, and it equals the paper's scalar c_ℓ(X) (paper l.648–651). So "series = 0" ⇔ "c_ℓ(X) = 0", and "series ≠ 0" ⇔ "c_ℓ(X) ≠ 0".
- **Normalisation.** The series depends on (f, g) only through ν. Replacing f by λf multiplies it by λ^{−1}. Its vanishing is therefore intrinsic to the extension class, but an *equality* of two series (as in `neighbour`) needs the two ν's to correspond. The shared iso `d` in `representedExtension` ensures this (§1.2).

---

## 1. The definitions, literally

### 1.1 `placedMap u` (`S:44–54`)

For a B β-linear u : D → X, `placedMap u` is the morphism of families placed D → placed X:
- on the block (x, b) with b = β it is u, transported along the canonical identification of the components with D and X;
- on every other block it is 0. Those components are zero modules, so 0 is the only possible map.

I checked the elaborated term: after `subst`, the β-component is `cast (cast (ModuleCat.ofHom u))` and the others are `0`.
A multiset occurs in exactly one weight space, since `WeightBlocks x = {β // blockWeight β = x}` (Ellis `Global.lean:69`). So this is the unique extension by zero.

Functoriality (`placedMap (w∘u) = placedMap u ≫ placedMap w`, `placedMap id = 𝟙`) is not proved, but it is evident.
**Recommendation:** prove `placedMap_id`, `placedMap_comp` and the "β-component is u" lemma first. The tactic-built definition carries `Eq.mpr` casts, which will otherwise have to be fought at every use.

### 1.2 `representedExtension T f g P` (`S:56–66`)

Let T be an endofunctor of the category of families and P a property of short exact sequences of simple modules. Then `representedExtension T f g P` says that there exist:
- a block γ;
- B γ-modules U, V, with U **simple**;
- B γ-maps u : U → V and w : V → U such that 0 → U →u V →w U → 0 is exact;
- isomorphisms of families d : T(placed D) ≅ placed U and x : T(placed X) ≅ placed V,

such that **both** squares commute with the **same** d at the two ends:

    T(placed f) ; x = d ; placed u        (as maps T(placed D) → placed V)
    T(placed g) ; d = x ; placed w        (as maps T(placed X) → placed U)

and P(γ, U, V, u, w) holds.

In words: T applied to the sequence D → X → D is concentrated in one block γ, and there it is isomorphic, *as a diagram*, to a self-extension u, w of a simple U that satisfies P.

What follows from it:
- Composing the squares gives T(placed ν) = x ; placed(u∘w) ; x⁻¹. So the ν' := u∘w of the presentation corresponds to T(ν) under x.
- x is B γ-linear blockwise, so central elements of B γ act compatibly. Hence χ and the series of (u, w) equal those of the sequence T(placed f), T(placed g) read in block γ.
- **Any P that is invariant under isomorphism of diagrams therefore has the same truth value in every presentation.** For such P, "∃ presentation with P" ⇔ "a presentation exists, and P holds for T(D → X → D)".
- Both uses (§1.3, `neighbour`) have iso-invariant P.

### 1.3 `splittingIndex f g i` (`S:68–73`)

    ε_i(D) > 0   and   representedExtension (E_i^{(ε_i(D))}) f g  ("w has a B γ-linear section").

**Is this the paper's "i is splitting" (l.656–658)?** Yes, under the conventions of HB §0 (paper E = Lean restriction; divided powers agree up to iso). The two directions:

- **Lean ⇒ paper.** Take a presentation and a section s of w. Then d ; placed s ; x⁻¹ is a section of T(placed g). So E_i^{(m)}X → E_i^{(m)}D splits. (This uses functoriality of `placedMap`, §1.1.)
- **Paper ⇒ Lean.** Suppose i is active and E_i^{(m)}X → E_i^{(m)}D splits, where m = ε_i(D). We need *one* presentation; the section then transfers back by the same computation. A presentation exists:
  - H1(b) (`H:70–71`) gives d : E_i^{(m)}(placed D) ≅ placed U with U simple, in block γ = β − m·i.
  - E_i^{(m)}(placed X) is concentrated in the same block γ, because restriction moves block β to β − {i}.
  - E_i^{(m)} is exact: it is the image of an idempotent on E_i^m, and E_i^m is truncation by an idempotent (Ellis `InductionAlongRes`). So its γ-components form an exact sequence V.
  - Take x to be the canonical iso, and u, w the γ-components of d⁻¹ ; T(placed f) ; x and x⁻¹ ; T(placed g) ; d.

**Vacuous? Weaker or stronger?**
- It is **not vacuous**: for every active i a presentation exists, by the last bullet.
- It is **not accidentally weaker or stronger**:
  - the block is forced by the isomorphism;
  - U is forced to be E_i^{(m)}D up to iso;
  - because d is shared, there is no freedom to rescale one end against the other;
  - "w has a section" is invariant under isomorphism of diagrams.
- **Caveat.** The existence of a presentation is **not** a hypothesis field and not yet a lemma. The §5 proof needs it in the direction "i active and *not* splitting ⇒ E_i^{(m)}X is a nonsplit self-extension of a simple module" (§3, gap G1).
- A definition by "active ∧ T(placed g) is a split epimorphism" would avoid the existential, but the lemma is needed for the induction anyway. So the current form is fine.

### 1.4 `blockSeries E i` (`S:83–92`)

This is the sequence r ↦ coefficient of u^{−r} in c_i(X)(u), as in §0, and its entry at 0 is 0. Concretely: `SelfExtension.series` with the canonical k-module structure on D and X obtained by restricting scalars along k → B β. It needs D simple (instance at `S:85`).

`blockSeries E i = 0` means c_i(X)(u) = 0, i.e. every z_{i,r} with r ≥ 1 acts by 0 on X. `≠ 0` means some z_{i,r} acts nonzero.

---

## 2. The theorems

Common hypotheses for all four:
- n ∈ ℕ, so e = n+3;
- a field k (any characteristic, not necessarily algebraically closed);
- Q with `hQ, hlead, hdeg, hQlin` (§0);
- **H : Hypotheses Q …**, i.e. H1–H4 of HB;
- a multiset β;
- a **simple** B β-module D (`S:94`) and a B β-module X, both with carrier in `Type v`;
- B β-maps f : D → X and g : X → D.

### 2.1 `splitting` (`S:95–103`) vs paper prop:splitting (l.677)

**Literal statement.** Assume:
- E: 0 → D →f X →g D → 0 is exact;
- (ns) g has no B β-linear section;
- i ∈ I is a splitting index for (f, g) in the sense of §1.3.

Then:
- (a) c_ℓ(X)(u) = 0 for every ℓ ≠ i;
- (b) c_i(X)(u) ≠ 0;
- (c) φ_i(D) > 0.

**Hypotheses vs paper.** The paper's standing hypotheses (l.632) are D simple and X nonsplit. Both are present: `[IsSimpleModule]` and `ns`, together with exactness `E`. `ns` is genuinely needed: a split X has every active index splitting and all series zero, so (b) would fail. Nothing extra is assumed beyond H.

**Conclusion vs paper.** It is the paper's conclusion with "c = 0 / ≠ 0" read as "series = 0 / ≠ 0" (§0).

**Truth of the ungraded form.** I re-ran the paper's proof ungraded.
- *(a).* E_i^{(m)}X ≅ U ⊕ U splits, with section σ.
  - For ℓ ≠ i, z^β_{ℓ,r}·e(γ, i^m) is the image of z^γ_{ℓ,r}: no ℓ-dots sit on the last m strands.
  - Hence z^γ_{ℓ,r} acts on E_i^{(m)}X as (−1)^r c_{ℓ,r}·E^{(m)}(ν).
  - Being central, it preserves im σ. It also kills U, so z·σ(y) = σ(z·y) = 0, while z·σ(y) = c_{ℓ,r}·E(f)(y).
  - E(f) is injective, so c_{ℓ,r} = 0.
- *(b), (c).* Let P = F_i^{(m)}U.
  - P has simple head D, by H2(a) plus the proved adjunction.
  - A map P → X whose composite with g is nonzero is surjective, because a nonsplit extension of a simple module by itself has simple socle f(D).
  - If φ_i(D) = 0, then P is simple by H1(c) applied to U (m = φ_i(U)), and X would be simple: contradiction. So (c) holds.
  - Lift ν∘f to some g' ∈ End(P). By H2(b), g' is multiplication by a polynomial c(z_{i,•}) = c₀ + Σ a_r z_{i,r} + (products).
  - On X, products of positive z's act by 0 (`chi_mul`). So ν = c₀ + λν with λ = Σ a_r(−1)^r c_{i,r}.
  - Applying this to an element of ker ν gives c₀ = 0. Then λ = 1, so some c_{i,r} ≠ 0.
  - No grading is used anywhere.

**One input for this proof is not among H1–H4.** The lift of ν∘f uses the paper's claim (l.698) that E_i^{(m)}P ≅ U^{⊕binom(m+p,m)}, i.e. E^{(m)}F^{(m)}U is U-isotypic semisimple when ε_i(U) = 0.
- Without it, Hom(U, E^{(m)}P) → Hom(U, E^{(m)}X) need not be surjective.
- The paper gives no reference for it.
- It follows from the sl₂ commutation isomorphisms, which Ellis's library has in sorry-free form (`KLR/CyclotomicAction/KangKashiwara.lean`: `blockLoc`, `blockBoundary`). NOTES.md l.362–365 already plans this exact derivation for H2.
- So it is a **proof obligation of medium–hard size, not a defect of the statement**.
- If it stalls, the fallback is a fifth hypothesis field (BD 4.31(4)/(5) for F, or Chuang–Rouquier). HB §3 said the fields "cover prop:splitting"; this step was missed there.

**Verdict: FAITHFUL.** True.

### 2.2 `unique_splitting` (`S:105–110`) vs cor:unique-splitting (l.703)

**Literal statement.** Under E and ns, if i and j are both splitting indices for (f, g), then i = j.

**Hypotheses.** `ns` is needed: a split X can have several splitting indices.

**Conclusion.** "At most one splitting index", exactly as in the paper. It follows from `splitting` in two lines: (a) for i gives c_j = 0, while (b) for j gives c_j ≠ 0.

**Verdict: FAITHFUL.**

### 2.3 `neighbour` (`S:112–125`) vs prop:neighbour (l.719)

**Literal statement.** Assume:
- E (exactness; *no* nonsplitness assumed);
- c_ℓ(X)(u) = 0 for all ℓ ≠ i, and c_i(X)(u) ≠ 0;
- a_{ij} = −1, i.e. j = i ± 1 on the cycle (this forces j ≠ i);
- ε_j(D) = 0.

Put q := φ_j(D) ∈ ℤ. Then:
- (a) the coefficient of u^{−r} in c_i(X)(u) vanishes for every r > q;
- (b) F_j^{(q)} applied to D → X → D has a presentation (§1.2) as a self-extension 0 → U → V → U → 0 of a **simple** U (in fact U ≅ F_j^{(q)}D, through d), and the series of this presentation at j equals c_i(X)(u):
  c_j(X')(u) = c_i(X)(u).

**Hypotheses vs paper.**
- The paper assumes c_ℓ = 0 (ℓ ≠ i), c_i ≠ 0, j = i ± 1 and ε_j(D) = 0. All are present.
- Nonsplitness is implied by c_i ≠ 0 (`SE:225`, `nonsplit`), so its absence is correct.
- `q.toNat = q` because q ≥ 0 by H1(a).

**Conclusion vs paper.**
- (a) is the ungraded form of "k ≤ q" (Ben's specification).
  - Check: by lem:bubble and ν² = 0, the j-bubble acts on X by u^{⟨h_j,Λ−β⟩}(1 − ν Σ_ℓ a_{jℓ}c_ℓ(u)) = u^q(1 + c_i(u)ν).
  - E_jX = 0 by exactness, so lem:truncation(1) makes this a polynomial. Hence u^q c_i(u) has no negative powers.
  - True.
- (b) is "X' is a self-extension of the simple F_j^{(q)}D and c_j(X') = c_i(X)".
  - Check: cor:new-dots gives ∏_new(u − y) = u^q(1 + c_i(u)ν') on X'.
  - The old j-dots act through X by u^{b_j}, since c_j(X) = 0 (this is where hz at ℓ = j is used).
  - So p_j(u)|_{X'} = u^{b_j+q}(1 + c_i(u)ν'). True coefficient by coefficient.
- Because d is shared (§1.2), ν' corresponds to F^{(q)}(ν), so the *equality* of series is meaningful and presentation-independent. The existential is therefore equivalent to "for the canonical X'".

**Extra content.** (a) is not used in the §5 proof. It is harmless and nearly free: the polynomiality of the bubble on X is needed anyway to state cor:new-dots.

**Verdict: FAITHFUL.** True.

### 2.4 `theoremA` (`S:127–134`) vs thm:main (l.48)

**Literal statement.** For:
- every n (e = n+3 ≥ 3) and every field k;
- every admissible Q satisfying H1–H4;
- every β, every simple R^{Λ₀}(β)-module D, and every module X, f, g with 0 → D → X → D → 0 exact;
- with D and X finite-dimensional over k,

there is an R^{Λ₀}(β)-linear s : D → X with g∘s = id_D. That is, Ext¹(D, D) = 0, ungraded.

**vs paper.** The paper states the graded form for all shifts and notes (l.56–60) that it is equivalent to the ungraded one, because simple modules are gradable and Ext¹ = ⊕_d Ext¹_gr. The Lean form is the ungraded one that Ben approved.

**Hypotheses.**
- e ≥ 3 and Λ₀ are hard-wired (`n+3`, `AffineA`).
- The two `FiniteDimensional` hypotheses are **redundant but harmless**:
  - B β is finite-dimensional (`CycKLR.module_finite`, used in `SE:85`);
  - a simple module is cyclic, hence finite-dimensional;
  - X is an extension of two finite-dimensional modules.
- Keep them or drop them. If they stay, the induction must also supply finite-dimensionality of the represented U, V (gap G6).
- Admissible Q give isomorphic algebras (§0), so quantifying over Q costs nothing.

**Verdict: FAITHFUL** to the approved ungraded Theorem A.

---

## 3. Do the four statements chain into the §5 proof?

The §5 proof is a minimal counterexample on (defect, height). Each step, with what supplies it:

| §5 step | Supplied by |
|---|---|
| Well-founded measure; defect ≥ 0 | `Defect.twiceDefect`; `DefectBound.twiceDefect_nonneg` (uses H1(a)). Alternatively, (height, defect) lex also decreases at both steps (paper Remark l.815) and is well founded without the bound. |
| β = 0: R^Λ(0) = k, so everything splits | **G2** (base case, not stated) |
| n > 0 ⇒ some active index | **G2** (Σ_i e(β−i, i) = 1, so some E_iD ≠ 0; not stated) |
| Active but not splitting ⇒ E_i^{(m)}X is a nonsplit self-extension of a simple module in block β − m·i, with lower height and defect ≤ | **G1** (presentation existence, §1.3) + ¬`splittingIndex` + H1(b) + eq:defect (`twiceDefect_sub_replicate`) + H1(a) |
| ⇒ every active index splits; at most one | `unique_splitting` |
| c_ℓ = 0 (ℓ ≠ i), c_i ≠ 0, p ≥ 1 | `splitting` |
| Σ_ℓ φ_ℓ(D) = m + 1 | `Defect.level_one` + definition of φ (`Crystal:82`) |
| choose j = i ± 1 with q ≤ m/2, using e ≥ 3 | combinatorics on the cycle (**G5**) |
| ε_j(D) = 0 | only active index is i |
| X' = F_j^{(q)}X, simple head, c_j(X') = c_i(X) ≠ 0 | `neighbour` (b) |
| X' nonsplit | `SelfExtension.nonsplit` (proved) |
| block of X' is β + q·j; eq:defect: same defect | **G1** (support) + `twiceDefect_shift` |
| eq:stembridge q times: ε_i(D') = m − a, φ_i(D') = p + q − a | H4 iterated. Intermediate f̃_j^t D are simple by H2(a) at colour j (ε_j(D) = 0, t ≤ q) + H3. D' ≅ hd F_j^{(q)}D ≅ f̃_j^q D by d + H3. **G3** (iso-invariance of ε, φ, f̃, head) |
| i active and not splitting for X' | `splitting` applied to X' (needs U' simple: in the presentation; ns: from c_j(X') ≠ 0) |
| E_i^{(m')}X' is a nonsplit self-extension in block β′, defect(β′) = defect(β) − (m−a)(p+q−a) < defect(β) | **G1** + eq:defect twice |
| minimality contradiction | induction hypothesis (needs **G6** if FD is kept) |

**Answer.** Nothing in the module theory of §5 is missing from the four statements plus H1–H4. Every remaining gap is derivable infrastructure, with no new literature input:

- **G1 — presentation existence.** For T = E_i^{(m)} or F_j^{(m)} and an exact 0 → D → X → D → 0 with D simple:
  - T(placed ·) is concentrated in the block β ∓ m·i;
  - T is exact;
  - so a presentation exists whenever T(placed D) is represented by a simple module (H1).

  This is the largest piece. It needs exactness of `dividedE`/`dividedF` (image of an idempotent on an exact functor) and a block-support lemma. It is used three times in §5 and to identify the block in `neighbour`.
- **G2** — the β = 0 base case and "β ≠ 0 ⇒ some ε_i(D) > 0".
- **G3** — ε, φ, `head`, `fTilde` respect isomorphisms of placed families; head(simple) = simple.
- **G4** — placedMap functoriality (§1.1).
- **G5** — on the e-cycle with e ≥ 3: a_{i,i±1} = −1 and i−1 ≠ i+1.
- **G6** — finite-dimensionality of represented modules, only if the FD hypotheses stay.

Inside the proofs of the statements themselves (not the chain), the inputs beyond H1–H4 are:
- E^{(m)}F^{(m)}U ≅ U^{⊕N} for `splitting` (§2.1; derivable from Ellis's Kang–Kashiwara isomorphisms);
- cor:new-dots and lem:truncation for `neighbour` (lem:bubble and lem:nilhecke are already proved; `Truncation.lean` exists).

---

## 4. Edge cases

- **β = 0.** B 0 = k. Every ε_i(D) = 0 (`restrictPow_isZero_of_card_lt`), so `splittingIndex` is false and `splitting`/`unique_splitting` are vacuous. In B 0, z_{ℓ,r} = 0 for r ≥ 1 (empty elementary symmetric polynomial), so `neighbour`'s hypothesis c_i ≠ 0 fails. `theoremA` is true (G2).
- **D with no active index.** For D ≠ 0 this happens only at β = 0. Same as above.
- **i not adjacent to j.** `neighbour` requires a_{ij} = −1, as the paper requires j = i ± 1. There is no statement for a_{ij} = 0, and the proof never needs one.
- **q = 0.** Conclusion (a) then reads c_i(X)(u) = 0, which contradicts the hypothesis. So `neighbour` implicitly asserts that the hypotheses force q ≥ 1. This is true: it is the paper's k ≤ q with k ≥ 1. Independently, q = 0 would make X' ≅ X with c_j(X) = c_i(X) ≠ 0, contradicting c_j(X) = 0. Not a problem.
- **q < 0.** Impossible by H1(a), so `q.toNat` is harmless.
- **Finite-dimensionality.** Only `theoremA` assumes it, redundantly (§2.4). The other statements need no finiteness hypothesis: X is automatically finite-dimensional, and End(D) = k is proved without one.
- **Universes.**
  - All modules are in `Type v`, the universe of k. Colours and weights are in `Type 0`; `Modules.{0,v,0,0}` gives `ModuleCat.{v}`, consistently with H.
  - Theorem A covers only modules in `Type v`. Every relevant module is finite-dimensional, hence isomorphic to one in `Type v`, so nothing is lost.
- **Vacuity in hindsight.** Theorem A makes `ns` (and c_i ≠ 0) unsatisfiable. So `splitting`, `unique_splitting` and `neighbour` are vacuously true once Theorem A is known, and none of them can be sanity-checked on an example. That is inherent to a proof by minimal counterexample, and the paper is the same. Their correctness above rests on re-running the paper's arguments ungraded.

---

## 5. Overall verdict

All four statements are **FAITHFUL** to the paper, in the ungraded series form Ben specified, and all are true.

- `splittingIndex` is equivalent to the paper's "E_i^{(ε_i(D))}X splits":
  - the existential over block presentations is neither vacuous nor a loophole, because a presentation always exists for an active i;
  - the shared end-identification d makes every property used (split, series) presentation-independent.
- `splitting` and `unique_splitting` carry exactly the paper's hypotheses (D simple, X nonsplit).
- `neighbour` correctly omits nonsplitness, and its extra conclusion (vanishing beyond q) is the ungraded "k ≤ q": true but unused in §5.
- `theoremA` is the approved ungraded Theorem A, with two redundant finite-dimensionality hypotheses.

Together with H1–H4 and the already-proved defect, level-one and `nonsplit` lemmas, the statements suffice for the §5 induction. What remains is derivable infrastructure, not new mathematics, chiefly:
- G1: exactness and block support of divided powers, giving presentation existence;
- the β = 0 base case and the existence of an active index;
- isomorphism-invariance bookkeeping.

One risk is worth recording before work starts: the proof of `splitting` needs E_i^{(m)}F_i^{(m)}U to be U-isotypic semisimple (paper l.698, no citation). That is not among H1–H4. It should be derived from Ellis's Kang–Kashiwara isomorphisms, or added as a fifth field if that stalls.

Recommended before freezing (no change of meaning): add `placedMap_id`/`placedMap_comp` lemmas, and optionally drop the FD hypotheses from `theoremA`.
