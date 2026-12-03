import MasonResolvent
import MasonFinite
import E067P5ActionBlock
import Lean.Elab.Command

open Lean Elab Command

-- Emit the actual declarations loaded by Lean, not a source regex.
-- Definitions include the elaborated value, not just its type.
elab "#mason_snapshot " id:ident : command => do
  let key := id.getId
  let some info := (← getEnv).find? key
    | throwError "Missing Mason declaration {key}"
  let (kind, value) ← match info with
    | .thmInfo _ => pure ("theorem", "")
    | .defnInfo defn => pure ("definition", reprStr defn.value)
    | _ => throwError "Unexpected declaration kind for {key}"
  let row := Json.mkObj [
    ("name", toJson key.toString), ("kind", toJson kind),
    ("universes", toJson (info.levelParams.map Name.toString)),
    ("type", toJson (reprStr info.type)), ("value", toJson value)]
  liftIO <| IO.println row.compress

#mason_snapshot mason_geom_sum
#mason_snapshot mason_nilpotent_inverse
#mason_snapshot mason_two_kernel
#mason_snapshot ssz_block_kernel
#mason_snapshot mason_instance_two_thirds
#mason_snapshot E067MasonAlgebra.direct_solve_iff
#mason_snapshot E067MasonAlgebra.feedback_solve_iff
#mason_snapshot E067MasonAlgebra.action_stationarity_iff
#mason_snapshot E067MasonAlgebra.characteristic_transfer
#mason_snapshot MasonFinite.adjugate_two_sided
#mason_snapshot MasonFinite.nilpotent_two_sided
#mason_snapshot MasonFinite.quotient_example
#mason_snapshot MasonSingular.block_det
#mason_snapshot MasonSingular.unique_solution
#mason_snapshot MasonSingular.singular_pivot_left
#mason_snapshot MasonSingular.singular_pivot_right
#mason_snapshot MasonSingular.singular_zero_iff
#mason_snapshot MasonSingular.rank_zero_block
#mason_snapshot MasonSingular.rank_one_singular
#mason_snapshot MasonSingular.residual_amplification
#mason_snapshot MasonSingular.residual_component_bound
#mason_snapshot E067P5ActionBlock.stationary_iff
#mason_snapshot E067P5ActionBlock.unique_stationary
#mason_snapshot E067P5ActionBlock.neutral_stationary_iff
#mason_snapshot E067MasonAlgebra.delta
#mason_snapshot E067MasonAlgebra.equations
#mason_snapshot E067MasonAlgebra.loopGain
#mason_snapshot E067MasonAlgebra.mason₁
#mason_snapshot E067MasonAlgebra.mason₂
#mason_snapshot E067MasonAlgebra.quadratic
#mason_snapshot MasonSingular.block
#mason_snapshot E067P5ActionBlock.e1
#mason_snapshot E067P5ActionBlock.e2
#mason_snapshot E067P5ActionBlock.j1
