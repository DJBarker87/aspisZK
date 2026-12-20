import E2EPortHL5NightVerifyStage

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisE2E.PortH

/-- Project verifier occurrences in order, retaining their arguments and returned values. -/
def verifierProjection {R : Type} (log : List (Entry R)) : List (VerifierRecord Unit) :=
  log.filterMap fun e => match e with
    | .verifier call => some call
    | _ => none

private theorem projection_pool {R : Type} (calls : List (CallRecord R)) :
    verifierProjection (calls.map Entry.pool) = [] := by
  induction calls with
  | nil => rfl
  | cons call calls ih => exact ih

theorem collectPool_projection {R A : Type}
    {f : Result (core.result.Result A solana_program_error.ProgramError × (R × List (CallRecord R)))}
    {ans : core.result.Result A solana_program_error.ProgramError} {r : R}
    {initial out : List (Entry R)}
    (h : collect f Entry.pool initial = .ok ((ans, r), out)) :
    verifierProjection out = verifierProjection initial := by
  obtain ⟨calls, _, eq⟩ := collect_inv _ _ _ _ _ _ h
  rw [eq, verifierProjection, List.filterMap_append]
  change verifierProjection initial ++ verifierProjection (calls.map Entry.pool) = _
  rw [projection_pool, List.append_nil]

private theorem projection_append_write {R : Type} (initial : List (Entry R))
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (ans : core.result.Result Unit solana_program_error.ProgramError) :
    verifierProjection (initial ++ [.WRITE account start stop bytes ans]) =
      verifierProjection initial := by
  simp only [verifierProjection, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, List.append_nil]

private theorem rootWrites_projection {R : Type}
    (page : solana_account_info.AccountInfo) (mode : pair_forest.RootPageWriteV1)
    (initial out : List (Entry R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : rootWrites page mode initial = .ok (answer, out)) :
    verifierProjection out = verifierProjection initial := by
  cases mode <;> unfold rootWrites write emit at h
  all_goals trace_steps h
  all_goals
    cases Result.ok_injective h
    simp only [projection_append_write]

set_option maxHeartbeats 2000000 in
theorem terminalWrites_projection {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : terminalWrites accounts layout lane verified image created initial = .ok (answer, out)) :
    verifierProjection out = verifierProjection initial := by
  unfold terminalWrites write emit at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    cases Result.ok_injective h
    first
    | rfl
    | (simp only [projection_append_write]; done)
    | rw [rootWrites_projection _ _ _ _ _ (by assumption), projection_append_write]
    | rw [projection_append_write, rootWrites_projection _ _ _ _ _ (by assumption),
          projection_append_write]

#print axioms collectPool_projection
#print axioms terminalWrites_projection

end AspisE2E.PortH.L5.Night
