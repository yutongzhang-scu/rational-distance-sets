import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Axiom audit utilities for the two top-level audit files.
Collect dependencies in a single shared traversal of the kernel environment. -/
open Lean Elab Command
namespace RDS.Audit

def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def exactSet (what : String) (actual expected : Array Name) : CommandElabM Unit := do
  let extra := actual.filter (!expected.contains ·)
  let missing := expected.filter (!actual.contains ·)
  if !extra.isEmpty || !missing.isEmpty then
    throwError "{what} has unexpected dependencies {extra} and missing dependencies {missing}"

/-- Check all imported constants of the project, including private definitions.
The two libraries have different allowed sets of external declarations. -/
def library (expected : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut roots := #[]
  let mut declared := #[]
  for (n, info) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[i.toNat]!
      if (`RationalDistance).isPrefixOf modName || modName == `WithExternal then
        if let .axiomInfo _ := info then declared := declared.push n
        if !(`RationalDistance.Audit).isPrefixOf modName then roots := roots.push n
  if roots.isEmpty then throwError "No project declarations found"
  exactSet "Local declarations" declared expected
  let visit : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, s) := (visit.run env).run {}
  exactSet "Kernel dependency closure" s.axioms (standard ++ expected)
  logInfo m!"Checked {roots.size} project declarations. External inputs {declared.size}."

def theoremUses (n : Name) (expected : Array Name) : CommandElabM Unit := do
  let some (.thmInfo _) := (← getEnv).find? n
    | throwError "{n} is not a theorem"
  let deps ← collectAxioms n
  exactSet n.toString (deps.filter (!standard.contains ·)) expected
  logInfo m!"{n} uses {expected.size} external inputs."

end RDS.Audit
