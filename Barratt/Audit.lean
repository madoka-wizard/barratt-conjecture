import Barratt
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check the transitive axiom dependencies of every declaration from
the public library, including the comparison lemmas. The checks run at
build time and are not imported by users of Barratt. -/

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`Barratt).isPrefixOf modName then
      for decl in data.constNames do
        for ax in (← collectAxioms decl) do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {decl}"
        count := count + 1
  if count == 0 then
    throwError "No declarations from Barratt found"
  logInfo m!"Checked the axiom dependencies of {count} declarations in Barratt."
