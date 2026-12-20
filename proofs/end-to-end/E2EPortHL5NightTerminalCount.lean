import E2EPortHL5NightVerifierProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisE2E.PortH

/-- The projected log can gain only the record of one actual runtime call. -/
def ProjectedVerifyDelta (sp : TerminalSpec)
    (initial out : List (VerifierRecord Unit)) : Prop :=
  out = initial ∨ ∃ ix infos ret,
    sp.vr.invoke_for_return_data_v1 () ix infos = .ok (ret, ()) ∧
    out = initial ++ [.invoke_for_return_data () () ix infos ret]

theorem projected_delta {R : Type} {sp : TerminalSpec} {initial out : List (Entry R)}
    (h : VerifyDelta sp initial out) :
    ProjectedVerifyDelta sp (verifierProjection initial) (verifierProjection out) := by
  rcases h with eq | ⟨ix, infos, ret, called, eq⟩
  · exact Or.inl (congrArg verifierProjection eq)
  · exact Or.inr ⟨ix, infos, ret, called, by
      simp only [eq, verifierProjection, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil]⟩

theorem ProjectedVerifyDelta.length_le {sp : TerminalSpec} {initial out : List (VerifierRecord Unit)}
    (h : ProjectedVerifyDelta sp initial out) : out.length ≤ initial.length + 1 := by
  rcases h with rfl | ⟨_, _, _, _, rfl⟩
  · exact Nat.le_succ _
  · simpa only [List.length_append, List.length_cons, List.length_nil] using
      Nat.le_refl (initial.length + 1)

private theorem after_pool {R A : Type} {sp : TerminalSpec}
    {f : Result (core.result.Result A solana_program_error.ProgramError × (R × List (CallRecord R)))}
    {ans : core.result.Result A solana_program_error.ProgramError} {r : R}
    {initial middle out : List (Entry R)}
    (call : collect f Entry.pool middle = .ok ((ans, r), out))
    (delta : ProjectedVerifyDelta sp (verifierProjection initial) (verifierProjection middle)) :
    ProjectedVerifyDelta sp (verifierProjection initial) (verifierProjection out) := by
  simpa only [collectPool_projection call] using delta

private theorem after_writes {R : Type} {sp : TerminalSpec}
    {accounts : Slice solana_account_info.AccountInfo}
    {layout : pair_forest.PairForestSpendLayoutV1}
    {lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1}
    {verified : pair_forest.TerminalVerifiedV1} {image : Array U8 208#usize}
    {created : Option Usize} {initial middle out : List (Entry R)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    (writes : terminalWrites accounts layout lane verified image created middle = .ok (answer, out))
    (delta : ProjectedVerifyDelta sp (verifierProjection initial) (verifierProjection middle)) :
    ProjectedVerifyDelta sp (verifierProjection initial) (verifierProjection out) := by
  simpa only [terminalWrites_projection _ _ _ _ _ _ _ _ _ writes] using delta

private theorem verify_after_prepare {R A : Type} {sp : TerminalSpec}
    {f : Result (core.result.Result A solana_program_error.ProgramError × (R × List (CallRecord R)))}
    {ans : core.result.Result A solana_program_error.ProgramError} {r : R}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {inputs : pair_forest.TerminalInputsV1} {layout : pair_forest.PairForestSpendLayoutV1}
    {slot : U64} {host next : Unit} {initial middle out : List (Entry R)}
    {answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError}
    (verify : verifyTraceS sp program accounts inputs layout slot host middle =
      .ok ((answer, next), out))
    (prepare : collect f Entry.pool initial = .ok ((ans, r), middle)) :
    ProjectedVerifyDelta sp (verifierProjection initial) (verifierProjection out) := by
  rw [← collectPool_projection prepare]
  exact projected_delta (verifyTrace_delta sp _ _ _ _ _ _ _ _ _ _ verify)

private theorem unchanged {sp : TerminalSpec} {log : List (VerifierRecord Unit)} :
    ProjectedVerifyDelta sp log log := Or.inl rfl

set_option maxHeartbeats 2000000 in
/-- Every returned terminal result retains at most one new verifier occurrence.
This includes errors in verification, settlement, fee handling and writes. -/
theorem terminalTrace_projected_delta {R : Type} (sp : TerminalSpec)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime next : R) (host after : Unit)
    (initial out : List (Entry R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : terminalTraceS sp inst program accounts data slot rent runtime host initial =
      .ok ((answer, next, after), out)) :
    ProjectedVerifyDelta sp (verifierProjection initial) (verifierProjection out) := by
  unfold terminalTraceS at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    try casesm* _ × _
    cases Result.ok_injective h
    unfold prepareTrace settleTrace feeTrace at *
    repeat' first
    | exact unchanged
    | exact verify_after_prepare (by assumption) (by assumption)
    | refine after_writes (by assumption) ?_
    | refine after_pool (by assumption) ?_

#print axioms terminalTrace_projected_delta

end AspisE2E.PortH.L5.Night
