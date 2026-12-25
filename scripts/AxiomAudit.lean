/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev
import KleshchevMartin
import KleshchevMartinConjecture
import Lean.Util.CollectAxioms

/-! Audit every declaration defined by a module of the three libraries (adapted from
categorification-lean's `scripts/AxiomAudit.lean`).  Allowed axioms: `propext`,
`Classical.choice`, `Quot.sound`; in particular no `sorryAx`.

Run from the repository root: `lake env lean scripts/AxiomAudit.lean`. -/

open Lean Elab Command

set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let loaded : NameSet := moduleNames.foldl (·.insert ·) {}
  let mut unloaded : Array Name := #[]
  for dir in ["BrundanKleshchev", "KleshchevMartin", "KleshchevMartinConjecture"] do
    for path in ← (System.FilePath.walkDir dir : IO _) do
      if path.extension == some "lean" then
        let module := (path.withExtension "").components.foldl Name.mkStr Name.anonymous
        unless loaded.contains module do
          unloaded := unloaded.push module
  unless unloaded.isEmpty do
    throwError "Source files not imported by their library root (add them there for the \
      audit): {unloaded.qsort (·.toString < ·.toString)}"
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := moduleNames[idx.toNat]!
    unless [`BrundanKleshchev, `KleshchevMartin, `KleshchevMartinConjecture].contains mod.getRoot do
      continue
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Disallowed axiom {ax} in {name} (module {mod})"
    checked := checked + 1
  logInfo m!"Audited {checked} declarations; all use only propext, Classical.choice, Quot.sound."
