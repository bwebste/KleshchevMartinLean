#!/usr/bin/env bash
# Check the whole project from the repository root: build, axiom audit, independence of the two main
# libraries, and the frozen statements.  Exit 0 only if everything passes.
set -u
export PATH="$HOME/.elan/bin:$PATH"
fail=0
bad() { echo "FAIL: $*"; fail=1; }

# Theorem A and the Brundan–Kleshchev isomorphism are independent; only the conjecture uses both.
grep -rnE '^import (BrundanKleshchev|KleshchevMartinConjecture)' KleshchevMartin KleshchevMartin.lean \
  && bad "KleshchevMartin imports another library of this project"
grep -rnE '^import KleshchevMartin' BrundanKleshchev BrundanKleshchev.lean \
  && bad "BrundanKleshchev imports another library of this project"

log="$(mktemp)"; trap 'rm -f "$log"' EXIT
# Warnings are errors (lakefile.toml).
lake build > "$log" 2>&1 || bad "lake build failed"
tail -5 "$log"
[ $fail -eq 0 ] || exit 1

lake env lean scripts/AxiomAudit.lean > "$log" 2>&1 || bad "axiom audit failed"
tail -5 "$log"

frozen() {  # frozen <Lean file> <hash file>
  lake env lean "$1" > "$log" 2>&1 || bad "$1 failed"
  if command -v sha256sum >/dev/null; then h=$(sha256sum < "$log" | cut -d' ' -f1)
  else h=$(shasum -a 256 < "$log" | cut -d' ' -f1); fi
  if [ "$h" = "$(cat "$2")" ]; then echo "$1: statements unchanged."
  else bad "the elaborated statements in $1 changed (hash $h)"; fi
}
frozen scripts/FinalStatements.lean scripts/final-statements.sha256
frozen scripts/HigherStatements.lean scripts/higher-statements.sha256
frozen scripts/BrundanKleshchevStatements.lean scripts/brundan-kleshchev-statements.sha256
frozen scripts/ConjectureStatements.lean scripts/conjecture-statements.sha256

[ $fail -eq 0 ] && echo "ALL CHECKS PASSED"
exit $fail
