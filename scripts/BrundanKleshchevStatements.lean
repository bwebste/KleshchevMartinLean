/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev

/-! The fully elaborated statements of the final theorems.  `scripts/check.sh` hashes this file's
output and compares it with `scripts/brundan-kleshchev-statements.sha256`, so no change to the repository can
alter what the final theorems say, even through a definition they mention.  Regenerate the hash
only when a statement is meant to change, and say so in the commit message. -/

set_option pp.all true
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 100000000

#check @BrundanKleshchev.brundanKleshchev_symmetricGroup
#check @BrundanKleshchev.brundanKleshchev_hecke
