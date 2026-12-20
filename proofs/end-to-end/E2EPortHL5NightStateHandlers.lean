import E2EPortHL5NightStateWrites

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.State.Log5

private theorem nativeInitialize_projection {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {init : state.PoolInitializationV1} {rent : solana_rent.Rent}
    {runtime next : R} {initial out : List (Entry R)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : nativeInitializeTrace inst program accounts init rent runtime initial = .ok ((answer, next), out)) :
    verifierProjection out = verifierProjection initial := by
  unfold nativeInitializeTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    cases Result.ok_injective h
    repeat' first
    | rfl
    | refine (initializeWrites_projection (by assumption)).trans ?_
    | refine (collectPool_projection (by assumption)).trans ?_

set_option maxHeartbeats 3000000 in
theorem initialize_projection {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent}
    {runtime next : R} {initial out : List (Entry R)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : initializeTrace inst program accounts data rent runtime initial = .ok ((answer, next), out)) :
    verifierProjection out = verifierProjection initial := by
  unfold initializeTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    first
    | exact nativeInitialize_projection h
    | (cases Result.ok_injective h
       repeat' first
       | rfl
       | refine (initializeWrites_projection (by assumption)).trans ?_
       | refine (collectPool_projection (by assumption)).trans ?_)

set_option maxHeartbeats 3000000 in
theorem checkpoint_projection {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent}
    {runtime next : R} {initial out : List (Entry R)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : checkpointTrace inst program accounts data rent runtime initial = .ok ((answer, next), out)) :
    verifierProjection out = verifierProjection initial := by
  unfold checkpointTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    cases Result.ok_injective h
    repeat' first
    | rfl
    | refine (checkpointWrites_projection (by assumption)).trans ?_
    | refine (collectPool_projection (by assumption)).trans ?_

set_option maxHeartbeats 3000000 in
theorem deposit_projection {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent}
    {runtime next : R} {initial out : List (Entry R)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : depositTrace inst program accounts data rent runtime initial = .ok ((answer, next), out)) :
    verifierProjection out = verifierProjection initial := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals
    cases Result.ok_injective h
    repeat' first
    | rfl
    | refine (depositWrites_projection (by assumption)).trans ?_
    | refine (collectPool_projection (by assumption)).trans ?_

#print axioms initialize_projection
#print axioms checkpoint_projection
#print axioms deposit_projection

end AspisE2E.PortH.L5.Night
