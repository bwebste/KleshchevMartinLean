/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KleshchevMartinConjecture

/-! The fully elaborated statements of the `KleshchevMartinConjecture` corollaries.  `scripts/check.sh`
hashes this file's output and compares it with `scripts/conjecture-statements.sha256`, as for
the other statement files.  Regenerate the hash only when a statement is meant to change, and
say so in the commit message. -/

set_option pp.all true
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 100000000

#check @KleshchevMartinConjecture.symmetricGroup
#check @KleshchevMartinConjecture.hecke
