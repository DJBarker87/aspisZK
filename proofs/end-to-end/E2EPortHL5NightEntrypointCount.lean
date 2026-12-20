import E2EPortHL5NightNativeCount
import E2EPortHL5NightStateHandlers

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Combined32.PortS AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.PortH

set_option maxHeartbeats 3000000 in
theorem dispatchTraceAt7_projected_delta (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (initial out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (answer : core.result.Result (core.result.Result Unit solana_program_error.ProgramError)
      solana_program_error.ProgramError)
    (h : dispatchTraceAt7S sp env program accounts data initial = .ok (answer, out)) :
    ProjectedVerifyDelta sp (verifierProjection32 initial) (verifierProjection32 out) := by
  unfold dispatchTraceAt7S at h
  repeat' (night_trace32_steps h; casesm _ × _)
  all_goals
    cases Result.ok_injective h
    first
    | exact Or.inl rfl
    | exact run32_projected_delta sp _ _ _ _ _ _ _ _ _ _ _ (by assumption)
    | exact Or.inl (liftTrace30_no_verifier (by assumption) fun _ ht => initialize_projection ht)
    | exact Or.inl (liftTrace30_no_verifier (by assumption) fun _ ht => checkpoint_projection ht)
    | exact Or.inl (liftTrace30_no_verifier (by assumption) fun _ ht => deposit_projection ht)

theorem processTraceAt7_projected_delta (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (initial out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : processTraceAt7S sp env program accounts data initial = .ok (answer, out)) :
    ProjectedVerifyDelta sp (verifierProjection32 initial) (verifierProjection32 out) := by
  unfold processTraceAt7S at h
  night_trace32_steps h
  all_goals
    cases Result.ok_injective h
    first
    | exact Or.inl rfl
    | exact dispatchTraceAt7_projected_delta sp env program accounts data _ _ _ (by assumption)

/-- Any returned Pool entrypoint result started with an empty log has at most
one verifier occurrence, including unsuccessful Pool results. -/
theorem processTraceAt7_verifier_count (sp : TerminalSpec) (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : processTraceAt7S sp env program accounts data [] = .ok (answer, out)) :
    (verifierProjection32 out).length ≤ 1 :=
  (processTraceAt7_projected_delta sp env program accounts data [] out answer h).length_le

#print axioms processTraceAt7_projected_delta
#print axioms processTraceAt7_verifier_count

end AspisE2E.PortH.L5.Night
