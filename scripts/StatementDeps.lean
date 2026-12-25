/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev
import KleshchevMartin
import KleshchevMartinConjecture

/-! What a reader must trust: the declarations of this project, categorification-lean and LieLean that the final
theorems' statements depend on.  Follows the statements and the bodies of definitions (not proofs), stopping at
Mathlib and Lean core.  Used for `STATEMENT.md`.  Run: `lake env lean scripts/StatementDeps.lean`. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => mods[i.toNat]! | none => `none
  let interesting (n : Name) : Bool :=
    let m := modOf n
    (`KleshchevMartin).isPrefixOf m || (`KleshchevMartinConjecture).isPrefixOf m ||
      (`BrundanKleshchev).isPrefixOf m || (`Categorification).isPrefixOf m || (`LieLean).isPrefixOf m
  let roots := [`KleshchevMartinConjecture.symmetricGroup, `KleshchevMartinConjecture.hecke,
    `BrundanKleshchev.brundanKleshchev_symmetricGroup, `BrundanKleshchev.brundanKleshchev_hecke,
    `KleshchevMartin.theoremA_unconditional, `KleshchevMartin.theoremA_graded_unconditional,
    `KleshchevMartin.theoremA_multiplicityFree, `KleshchevMartin.theoremA_graded_multiplicityFree,
    `KleshchevMartin.exists_nonsplit_selfExtension]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[]
  for r in roots do
    if let some ci := env.find? r then
      for m in ci.type.getUsedConstants do stack := stack.push m
  while h : stack.size > 0 do
    let n := stack.back; stack := stack.pop
    if seen.contains n || !interesting n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut next := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => next := next ++ d.value.getUsedConstants
    | .inductInfo ii => for c in ii.ctors do
        if let some cc := env.find? c then next := next ++ cc.type.getUsedConstants
    | _ => pure ()
    if ci matches .thmInfo _ then continue
    for m in next do stack := stack.push m
  let mut byPkg : Std.HashMap String (Array Name) := {}
  for n in seen.toList do
    if n.isInternal then continue
    if let some ci := env.find? n then
      if ci matches .thmInfo _ then continue
    let m := modOf n
    let pkg := m.getRoot.toString
    byPkg := byPkg.insert pkg ((byPkg.getD pkg #[]).push n)
  for (p, ns) in byPkg.toList do
    logInfo m!"{p} ({ns.size}): {ns.qsort (·.toString < ·.toString)}"
