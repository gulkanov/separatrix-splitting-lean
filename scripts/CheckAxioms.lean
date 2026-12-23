import Separatrix

/-!
Prints the number of theorems of the project and the axioms on which they depend. Fails if there is
an axiom other than `propext`, `Classical.choice` and `Quot.sound` (`sorry` would show as `sorryAx`).

Run from the project folder, after `lake build`: `lake env lean scripts/CheckAxioms.lean`
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut theorems : Nat := 0
  let mut axs : NameSet := {}
  for (n, ci) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      if (`Separatrix).isPrefixOf env.header.moduleNames[i.toNat]! && ci matches ConstantInfo.thmInfo _ then
        unless n.isInternalDetail do theorems := theorems + 1
        for a in ← liftCoreM (collectAxioms n) do axs := axs.insert a
  logInfo m!"theorems: {theorems}\naxioms: {axs.toList}"
  let other := axs.toList.filter
    (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound)
  unless other.isEmpty do throwError "other axioms: {other}"
