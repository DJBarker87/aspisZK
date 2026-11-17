import AspisPoolLoggedRuntime28

namespace AspisRefine.Pool.Logged28
open Aeneas Aeneas.Std AspisX2

open Lean Meta Elab Tactic in
elab "guard_project_bind" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOf ``Projects do throwError "not a projection goal"
  let x := t.getAppArgs[3]!
  unless x.isAppOf ``Aeneas.Std.bind || x.isAppOf ``Bind.bind do
    throwError "not a monadic bind"

/-- Structural proof procedure: compose monadic projections, split only source
control flow, and use the primitive logging equation. No arithmetic is reduced. -/
macro "project_eval" : tactic => `(tactic|
  repeat' first
  | exact projects_refl _
  | exact appendCall_projects _ _ _ _
  | apply projects_return
  | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry, eraseState, id_eq])
  | (guard_project_bind; apply projects_bind (erase := id))
  | (guard_project_bind; apply projects_bind (erase := eraseState))
  | (intro logValue; try casesm* _ × _)
  | split)

theorem seed_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R))
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent) :
    Projects eraseState
      (processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst)
        (r,log) payer account base seed system size owner seeds rent)
      (processor.create_or_allocate_with_seed_copy_with_rent_v1 inst
        r payer account base seed system size owner seeds rent) := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1
  project_eval

#print axioms seed_simulation
end AspisRefine.Pool.Logged28
