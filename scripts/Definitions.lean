import Separatrix

/-!
Lists all definitions of the project on which the *statements* of the main theorems depend, directly
or through other definitions. Proofs are not followed. Used by `scripts/statements.py`, which checks
that every one of these definitions is shown in `STATEMENTS.md`.

Run from the project folder: `lake env lean scripts/Definitions.lean`
Output: `DEP|name|module|first line|last line`, a definition after the ones it was reached from.
-/

open Lean Elab Command

namespace Definitions

/-- The declaration belongs to this project. -/
def isProj (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`Separatrix).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

partial def visit (env : Environment) (n : Name) (st : NameSet × Array Name) :
    NameSet × Array Name := Id.run do
  if st.1.contains n || !isProj env n then return st
  let some ci := env.find? n | return st
  let mut st := (st.1.insert n, st.2)
  if ci matches .thmInfo _ then return st
  st := (st.1, st.2.push n)
  for c in ci.type.getUsedConstants do st := visit env c st
  match ci with
  | .defnInfo d => for c in d.value.getUsedConstants do st := visit env c st
  | .opaqueInfo d => for c in d.value.getUsedConstants do st := visit env c st
  | .inductInfo d => for c in d.ctors do st := visit env c st
  | _ => pure ()
  return st

end Definitions

open Definitions in
run_cmd do
  let env ← getEnv
  let mut st : NameSet × Array Name := ({}, #[])
  for t in [`Separatrix.Main.theorem_1, `Separatrix.Main.theorem_2, `Separatrix.Main.theorem_3,
      `Separatrix.Main.theorem_4, `Separatrix.Main.prop_1_2_i, `Separatrix.Main.prop_1_2_ii,
      `Separatrix.Main.prop_1_2_iii, `Separatrix.Main.remark_1_3, `Separatrix.Main.prop_2_1,
      `Separatrix.Main.prop_2_2, `Separatrix.Dynamics.prop_2_1, `Separatrix.Dynamics.prop_2_2,
      `Separatrix.Main.remark_2_4, `Separatrix.Main.prop_3_1, `Separatrix.Main.prop_3_2,
      `Separatrix.Main.def_8_4, `Separatrix.Main.def_8_4_any,
      `Separatrix.Main.theorem_1_sharp, `Separatrix.Main.theorem_1_iff,
      `Separatrix.Main.theorem_1_iff_paper, `Separatrix.Dynamics.prop_2_1_sharp_det,
      `Separatrix.Main.remark_1_3_sharp, `Separatrix.Dynamics.Two.half_bound,
      `Separatrix.Main.asymptotics_half_general, `Separatrix.Main.asymptotics_uniform,
      `Separatrix.Dynamics.half_expansion, `Separatrix.Dynamics.prop_2_2_sharp,
      `Separatrix.Main.remark_2_4_sharp,
      `Separatrix.Main.chi_entire, `Separatrix.Main.chi_differential,
      `Separatrix.Dynamics.pf_eq_oddTP, `Separatrix.Main.remark_9_3,
      `Separatrix.Main.splitting_function, `Separatrix.Main.lobe_area,
      `Separatrix.Main.theorem_1_all, `Separatrix.Main.theorem_2_all, `Separatrix.Main.theorem_3_all,
      `Separatrix.Main.remark_1_3_all,
      `Separatrix.Main.asymptotics_half_all, `Separatrix.Main.splitClaim_iff_of_le_half,
      `Separatrix.Main.splitting_small_of_lt_half, `Separatrix.Main.splitting_large_of_lt_half,
      `Separatrix.Main.eq_13_4, `Separatrix.Dynamics.Cyl.prop_2_1_slow,
      `Separatrix.FormalNewton.formal_newton, `Separatrix.FormalNewton.existsUnique_formalSol_iff,
      `Separatrix.Laplace.Hhat_class, `Separatrix.Laplace.lemma_12_1_Omega,
      `Separatrix.Dynamics.eq_13_1, `Separatrix.Dynamics.first_order_theory,
      `Separatrix.Dynamics.eq_13_2, `Separatrix.Dynamics.eq_13_3_first_order,
      `Separatrix.Dynamics.sec132_formula_13_4] do
    let some ci := env.find? t | logError m!"no such theorem: {t}"
    for c in ci.type.getUsedConstants do st := visit env c st
  for n in st.2 do
    if n.isInternalDetail || env.isProjectionFn n then continue
    if (env.find? n).any (fun c => c matches .ctorInfo _ | .recInfo _) then continue
    let some r ← liftCoreM (findDeclarationRanges? n) | continue
    let some i := env.getModuleIdxFor? n | continue
    IO.println s!"DEP|{n}|{env.header.moduleNames[i.toNat]!}|{r.range.pos.line}|{r.range.endPos.line}"
