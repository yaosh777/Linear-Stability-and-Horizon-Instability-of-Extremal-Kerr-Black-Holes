import ExtremalKerr
import Lean.Util.CollectAxioms

/-!
# Verification of the two scalar field theorems

Inspect the statements and their hypotheses. Then check the transitive
axiom dependencies of every theorem in the imported project modules.
-/

open ExtremalKerr

#print LocalizedScalarData
#print Solves
#print AbsoluteBound
#print weightedExteriorValues
#print exteriorValues
#print modeSup
#print inducedCauchySobolevNorm
#print inducedCauchySobolevNorm₄

#check LocalizedScalarData.uniform_boundedness
#check LocalizedScalarData.absolute_azimuthal_bounds

#print axioms LocalizedScalarData.exists_smooth_solution
#print axioms Solves.unique
#print axioms Solves.positionTrace
#print axioms Solves.normalTrace
#print axioms AbsoluteBound.weighted_supremum
#print axioms Solves.projected
#print axioms Solves.closed_cauchySobolev_bound
#print axioms Solves.mode_cauchySobolev_bound
#print axioms Solves.absolute_azimuthal_cauchy_bounds
#print axioms LocalizedScalarData.uniform_boundedness
#print axioms LocalizedScalarData.absolute_azimuthal_bounds

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for result in #[``LocalizedScalarData.uniform_boundedness,
      ``LocalizedScalarData.absolute_azimuthal_bounds] do
    let some (.thmInfo _) := env.find? result
      | throwError "Expected a theorem declaration for {result}"
    for ax in ← collectAxioms result do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {result}"
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for modInfo in env.header.modules, data in env.header.moduleData do
    unless (`ExtremalKerr).isPrefixOf modInfo.module do continue
    modules := modules + 1
    for info in data.constants do
      match info with
      | .axiomInfo a => throwError "Local axiom {a.name} in {modInfo.module}"
      | .thmInfo t =>
        theorems := theorems + 1
        for ax in ← collectAxioms t.name do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {t.name}"
      | _ => pure ()
  unless modules > 0 ∧ theorems > 0 do
    throwError "No local theorem declarations were checked"
  logInfo m!"Axiom audit passed for {theorems} theorem declarations in {modules} modules."
