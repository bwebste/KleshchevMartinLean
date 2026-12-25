/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev
import KleshchevMartin
import KleshchevMartinConjecture
import Batteries.Tactic.Lint

/-! Run Batteries' linters over the project: `lake env lean scripts/Lint.lean` should report 0 errors. -/

#lint in BrundanKleshchev
#lint in KleshchevMartin
#lint in KleshchevMartinConjecture
