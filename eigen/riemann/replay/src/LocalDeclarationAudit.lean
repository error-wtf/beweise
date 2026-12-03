import Lean
import ConditionalConsumer
import MellinRamp
import MellinPrime
import JumpMoment
import JumpDecay
import Envelope

open Lean Elab Command

private def targets : Array Name := #[
  ``RHResearch.mellinRamp,
  ``RHResearch.primeMellin_eq_jumpLog,
  ``RHResearch.weightedRamp_summable,
  ``RHResearch.nonzeroOfLocalLogDerivFloor,
  ``RHResearch.rightLocalFloor_iff_RH,
  ``RHResearch.rhOfRightLocalFloor,
  ``RHResearch.rightLocalFloorOfRH,
  ``VolterraComparison.rh_iff_upper_jump_ne_zero,
  ``RHXiSeam.origin_jump,
  ``RiemannXiKernel.xi_fourier_kernel,
  ``JumpTransfer.J_eq,
  ``JumpTransfer.D_reflect,
  ``JumpLog.expanded,
  ``JumpMoment.derivative,
  ``JumpDecay.noFloor,
  ``JumpEnvelope.thetaReal]

run_cmd do
  for n in targets do
    let ci ← getConstInfo n
    let some v := ci.value? (allowOpaque := true) | throwError "missing proof: {n}"
    let pack := fun (xs : Array Name) => toJson (xs.map toString)
    let row := Json.mkObj [("name", toJson (toString n)),
      ("type_constants", pack ci.type.getUsedConstants), ("proof_constants", pack v.getUsedConstants),
      ("transitive_axioms", pack (← Lean.collectAxioms n))]
    logInfo m!"ROW {row.compress}"

#check @RHResearch.rightLocalFloor_iff_RH
#check @RHResearch.rhOfRightLocalFloor
#check @VolterraComparison.rh_iff_upper_jump_ne_zero
#check @RHResearch.mellinRamp
