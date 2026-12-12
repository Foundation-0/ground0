import Lean.Elab.Print
import Lean.Meta.InferType
import Lean.Util.CollectAxioms
import BedrockTheorems

/-! External kernel-expression audit. No metaprogramming module enters the library. -/
open Lean Meta

run_meta do
  let h := (← getEnv).header
  let mut count : Nat := 0
  let mut props : Nat := 0
  let mut decls : Nat := 0
  for m in h.moduleNames, data in h.moduleData do
    unless (`BedrockTheorems).isPrefixOf m do continue
    logInfo m!"MODULE {m}"
    for info in data.constants do
      decls := decls + 1
      let used ← collectAxioms info.name
      unless used.isEmpty do
        logError m!"{info.name} depends on {used}"
      let .thmInfo th := info | continue
      count := count + 1
      logInfo m!"THEOREM {th.name}"
      props := props + (← forallTelescope th.type fun xs _ => do
        let body := th.value.betaRev xs.reverse (useZeta := true)
        let mut p : Nat := 0
        for x in xs do
          if ← isProp (← inferType x) then
            p := p + 1
            unless body.containsFVar x.fvarId! do
              logError m!"{th.name} has unused Prop argument {x}"
        return p)
  if count == 0 then throwError "empty environment"
  logInfo m!"{decls} declarations, {count} theorems, axioms [], {props} Prop binders, 0 unused"
open Lean Elab Command
run_cmd do
  let h := (← getEnv).header
  for m in h.moduleNames, data in h.moduleData do
    unless (`BedrockTheorems).isPrefixOf m do continue
    for info in data.constants do
      let .thmInfo th := info | continue
      elabCommand (← `(#print axioms $(mkIdent th.name)))
