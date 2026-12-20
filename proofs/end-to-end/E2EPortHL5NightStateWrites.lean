import E2EPortHL5NightVerifierProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.State.Log5

private theorem write_projection {R : Type}
    {account : solana_account_info.AccountInfo} {start stop : Usize} {bytes : Slice U8}
    {initial out : List (Entry R)} {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : write account start stop bytes initial = .ok (answer, out)) :
    verifierProjection out = verifierProjection initial := by
  unfold write emit at h
  obtain ⟨_, _, eq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective eq
  simp only [verifierProjection, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, List.append_nil]

private theorem root_write_projection {R : Type}
    {account : solana_account_info.AccountInfo} {mode : pair_forest.RootPageWriteV1}
    {initial out : List (Entry R)} {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : rootWrites account mode initial = .ok (answer, out)) :
    verifierProjection out = verifierProjection initial := by
  cases mode <;> unfold rootWrites at h
  all_goals trace_steps h
  all_goals
    first
    | exact write_projection h
    | exact (write_projection h).trans (write_projection (by assumption))
    | (cases Result.ok_injective h
       repeat' first | rfl | refine (write_projection (by assumption)).trans ?_)

set_option maxHeartbeats 3000000 in
theorem initializeWrites_projection {R : Type}
    {accounts : Slice solana_account_info.AccountInfo} {created : pair_forest.InitializeCreatedV1}
    {master : Array U8 384#usize} {lanes : Slice (Array U8 768#usize)}
    {initial out : List (Entry R)} {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : initializeWrites accounts created master lanes initial = .ok (answer, out)) :
    verifierProjection out = verifierProjection initial := by
  unfold initializeWrites at h
  trace_steps h
  all_goals
    cases Result.ok_injective h
    repeat' first | rfl | refine (write_projection (by assumption)).trans ?_

theorem checkpointWrites_projection {R : Type}
    {checkpoint master : solana_account_info.AccountInfo} {size : Usize}
    {checkpointImage : Array U8 192#usize} {masterImage : Array U8 384#usize}
    {initial out : List (Entry R)} {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : checkpointWrites checkpoint master size checkpointImage masterImage initial = .ok (answer, out)) :
    verifierProjection out = verifierProjection initial := by
  unfold checkpointWrites at h
  trace_steps h
  all_goals
    first
    | exact (write_projection h).trans (write_projection (by assumption))
    | (cases Result.ok_injective h
       first | rfl | exact write_projection (by assumption))

theorem depositWrites_projection {R : Type}
    {accounts : Slice solana_account_info.AccountInfo} {page : Usize} {created : Option Usize}
    {mode : pair_forest.PairForestDepositPageModeV1} {inputs : pair_forest.DepositInputsV1}
    {initial out : List (Entry R)} {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : depositWrites accounts page created mode inputs initial = .ok (answer, out)) :
    verifierProjection out = verifierProjection initial := by
  unfold depositWrites at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    first
    | exact (root_write_projection h).trans (write_projection (by assumption))
    | (cases Result.ok_injective h
       first | rfl | exact write_projection (by assumption))

#print axioms initializeWrites_projection
#print axioms checkpointWrites_projection
#print axioms depositWrites_projection

end AspisE2E.PortH.L5.Night
