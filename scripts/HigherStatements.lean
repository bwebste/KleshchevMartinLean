/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartin

/-! The fully elaborated statements of Theorem A for `Λ = ∑ κᵢ ϖᵢ` with every `κᵢ ≤ 1`, and of its
converse.  `scripts/check.sh` compares the hash of this output with `scripts/higher-statements.sha256`.
The statements at `ϖ₀` are frozen separately, in `scripts/FinalStatements.lean`.  Regenerate the hash
only when a statement is meant to change, and say so in the commit message. -/

set_option pp.all true
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 100000000

#check @KleshchevMartin.theoremA_multiplicityFree
#check @KleshchevMartin.theoremA_graded_multiplicityFree
#check @KleshchevMartin.exists_nonsplit_selfExtension
