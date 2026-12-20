import AspisStage2Observed
import E2EPoolCostFCore

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night

open Aeneas Aeneas.Std AspisX1 AspisRefine.Stage2

/-- Project a successful payload through both result layers. All errors
and divergence are preserved. -/
def mapStage {α β : Type} (f : α → β)
    (r : Result (core.result.Result α solana_program_error.ProgramError)) :
    Result (core.result.Result β solana_program_error.ProgramError) := do
  let inner ← r
  match inner with
  | .Ok a => .ok (.Ok (f a))
  | .Err e => .ok (.Err e)

private theorem mapStage_bind {α β γ : Type} (f : α → β) (r : Result γ)
    (k : γ → Result (core.result.Result α solana_program_error.ProgramError)) :
    mapStage f (Aeneas.Std.bind r k) = Aeneas.Std.bind r (fun a => mapStage f (k a)) := by
  unfold mapStage
  rw [Aeneas.Std.bind_assoc]

/-- The validation prefix is shared even on failures, so projecting an
observation commutes with the literal Stage2 entry. -/
theorem mapStage_entry {α β : Type} (f : α → β)
    (next : Statement → AspisRefine.Join.Public → Slice U8 →
      Result (core.result.Result α solana_program_error.ProgramError))
    (c : EntryContext) :
    mapStage f (entry next c.program_id c.accounts c.data c.current_slot) =
      entry (fun s pub proof => mapStage f (next s pub proof))
        c.program_id c.accounts c.data c.current_slot := by
  unfold entry
  dsimp only
  repeat' first
    | rw [mapStage_bind]; congr 1; funext
    | apply mapStage_bind
    | solve | simp only [mapStage, bind_ok]
    | split
  all_goals
    rename_i residual
    cases residual with
    | Ok impossible => cases impossible
    | Err error =>
      simp only [mapStage,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_tc_eq, bind_ok]

theorem observed_output (inst : aspis_core.digest.Digest32 Unit) (c : EntryContext) :
    mapStage (fun o : Observation => o.2.2.2) (observed inst c) =
      entry (finish inst) c.program_id c.accounts c.data c.current_slot := by
  unfold observed
  rw [mapStage_entry]
  congr 1
  funext s pub proof
  have leaf (r : Result (core.result.Result ResultBytes solana_program_error.ProgramError)) :
      mapStage (fun o : Observation => o.2.2.2)
        (do
          let inner ← r
          match inner with
          | .Ok out => .ok (.Ok (s, pub, proof, out))
          | .Err e => .ok (.Err e)) = r := by
    rcases AspisE2E.PoolCostF.result_trichotomy r with
      ⟨inner, rfl⟩ | ⟨_, rfl⟩ | rfl
    · cases inner <;> simp only [mapStage, bind_ok]
    · simp only [mapStage, bind_fail]
    · simp only [mapStage, bind_div]
  exact leaf _

#print axioms mapStage_entry
#print axioms observed_output

end AspisE2E.PortH.Night
