/-
Copyright (c) 2026 Ben Webster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BrundanKleshchev
import KleshchevMartin
import KleshchevMartinConjecture

/-! List the declarations of the three libraries that nothing kept depends on.

The roots are the final theorems, the paper's results that are not on their path, and the concrete
data used by `NonVacuity.lean`.  A declaration is kept if some root uses it, directly or indirectly, as
recorded in the kernel terms.  Everything else is printed, grouped by module, as a candidate for
deletion.  Notation and other generated auxiliaries are skipped.

Run from the repository root: `lake env lean scripts/Unused.lean`. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some idx => [`BrundanKleshchev, `KleshchevMartin, `KleshchevMartinConjecture].contains
        moduleNames[idx.toNat]!.getRoot
    | none => false
  let roots : List Name := [`KleshchevMartinConjecture.symmetricGroup, `KleshchevMartinConjecture.hecke,
    `BrundanKleshchev.brundanKleshchev_hecke, `BrundanKleshchev.brundanKleshchev_symmetricGroup,
    `KleshchevMartin.theoremA_unconditional,
    `KleshchevMartin.theoremA_graded_unconditional,
    `KleshchevMartin.exists_nonsplit_selfExtension, `KleshchevMartin.crystalProperties,
    `KleshchevMartin.unique_splitting,
    `KleshchevMartin.AffineA.Q, `KleshchevMartin.AffineA.hQ, `KleshchevMartin.AffineA.hlead,
    `KleshchevMartin.AffineA.hdeg, `KleshchevMartin.AffineA.hQlin]
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots.toArray
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for m in ci.getUsedConstantsAsSet.toList do
      if ours m && !seen.contains m then stack := stack.push m
    if let .inductInfo ii := ci then
      for c in ii.ctors do stack := stack.push c
  let generated (n : Name) : Bool :=
    let last := n.components.getLast!.toString
    last.startsWith "_" || last.startsWith "eq_" || last.startsWith "match_" ||
      last.startsWith "proof_" || last == "congr_simp" || last == "splitter" ||
      ["casesOn", "recOn", "noConfusion", "noConfusionType", "inj", "injEq", "sizeOf_spec",
        "below", "brecOn", "binductionOn", "ctorIdx"].contains last ||
      n.components.any fun c => c.toString.startsWith "_" && c.toString != "_private"
  let mut byMod : Std.HashMap Name (Array Name) := {}
  let mut unused := 0
  for (n, ci) in env.constants.toList do
    unless ours n do continue
    if generated n || seen.contains n then continue
    if ci matches .ctorInfo _ | .recInfo _ then continue
    -- local notation declares parser descriptors
    if ci.type.isConstOf ``ParserDescr || ci.type.isConstOf ``TrailingParserDescr then continue
    unused := unused + 1
    let mod := moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    byMod := byMod.insert mod ((byMod.getD mod #[]).push n)
  logInfo m!"{unused} declarations are not used by the roots."
  for (mod, ns) in byMod.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    logInfo m!"{mod}: {ns.qsort (·.toString < ·.toString)}"
