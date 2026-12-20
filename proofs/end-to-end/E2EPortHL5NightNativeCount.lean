import E2EPortHL5NightNativeProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Night
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisE2E.PortH

private theorem prepare32_projection {R : Type} {inst : processor.PoolCpiRuntimeV1 R}
    {program : solana_pubkey.Pubkey} {accounts : Slice solana_account_info.AccountInfo}
    {inputs : pair_forest.TerminalInputsV1} {rent : solana_rent.Rent} {r next : R}
    {initial out : List (Entry32 R)}
    {answer : core.result.Result
      (pair_forest.PairForestSpendLayoutV1 × nullifier.PlannedPairForestNullifierMarkerV1 ×
        Option pair_forest.TerminalWithdrawalPlanV1 × Option pair_forest.TerminalWithdrawalPlanV1 ×
        Option Usize) solana_program_error.ProgramError}
    (h : prepareTrace32 inst program accounts inputs rent r initial = .ok ((answer, next), out)) :
    verifierProjection32 out = verifierProjection32 initial :=
  liftTrace30_no_verifier h fun _ ht => collectPool_projection ht

private theorem writes32_projection {R : Type}
    {accounts : Slice solana_account_info.AccountInfo} {layout : pair_forest.PairForestSpendLayoutV1}
    {lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1}
    {verified : pair_forest.TerminalVerifiedV1} {image : Array U8 208#usize}
    {created : Option Usize} {initial out : List (Entry32 R)}
    {answer : core.result.Result Unit solana_program_error.ProgramError}
    (h : terminalWrites32 accounts layout lane verified image created initial = .ok (answer, out)) :
    verifierProjection32 out = verifierProjection32 initial :=
  liftTrace30_no_verifier h fun _ ht => terminalWrites_projection _ _ _ _ _ _ _ _ _ ht

private theorem verify32_delta {R : Type} {sp : TerminalSpec} {program : solana_pubkey.Pubkey}
    {accounts : Slice solana_account_info.AccountInfo} {inputs : pair_forest.TerminalInputsV1}
    {layout : pair_forest.PairForestSpendLayoutV1} {slot : U64} {host after : Unit}
    {initial out : List (Entry32 R)}
    {answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError}
    (h : verifyTrace32S sp program accounts inputs layout slot host initial =
      .ok ((answer, after), out)) :
    ProjectedVerifyDelta sp (verifierProjection32 initial) (verifierProjection32 out) := by
  obtain ⟨log, ht, eq⟩ := liftTrace30_projection h
  have delta := projected_delta (verifyTrace_delta sp _ _ _ _ _ _ _ _ _ _ ht)
  rcases delta with empty | ⟨ix, infos, ret, actual, single⟩
  · exact Or.inl (by
      rw [eq, empty]
      exact List.append_nil _)
  · exact Or.inr ⟨ix, infos, ret, actual, by
      change verifierProjection log = [.invoke_for_return_data () () ix infos ret] at single
      rw [eq, single]⟩

theorem ProjectedVerifyDelta.transport {sp : TerminalSpec} {a b a' b' : List (VerifierRecord Unit)}
    (ha : a' = a) (hb : b' = b) (h : ProjectedVerifyDelta sp a b) :
    ProjectedVerifyDelta sp a' b' := by
  simpa only [ha, hb] using h

/-- Invert returned state binds and the branch decisions at the head of an extended trace. -/
macro "night_trace32_steps" h:ident : tactic => `(tactic|
  repeat' first
  | (fail_if_no_progress simp only [StateT.instMonad, Bind.bind, StateT.bind, StateT.pure,
      MonadLift.monadLift, liftM, MonadLiftT.monadLift, plain32,
      Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry] at $h:ident)
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_try $h
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | contradiction)

set_option maxHeartbeats 3000000 in
/-- Native transfers keep their own log records, including returned errors.
Every returned terminal result has at most one verifier call with exact arguments and result. -/
theorem terminalTrace32_projected_delta {R : Type} (sp : TerminalSpec)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime next : R) (host after : Unit)
    (initial out : List (Entry32 R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : terminalTrace32S sp inst program accounts data slot rent runtime host initial =
      .ok ((answer, next, after), out)) :
    ProjectedVerifyDelta sp (verifierProjection32 initial) (verifierProjection32 out) := by
  unfold terminalTrace32S at h
  repeat' (night_trace32_steps h; casesm _ × _)
  all_goals night_trace32_steps h
  all_goals
    try casesm* _ × _
    cases Result.ok_injective h
    repeat' first
    | exact Or.inl rfl
    | exact verify32_delta (by assumption)
    | refine ProjectedVerifyDelta.transport rfl (writes32_projection (by assumption)) ?_
    | refine ProjectedVerifyDelta.transport rfl (feeTrace32_projection (by assumption)) ?_
    | refine ProjectedVerifyDelta.transport rfl (settleTrace32_projection (by assumption)) ?_
    | refine ProjectedVerifyDelta.transport (prepare32_projection (by assumption)).symm rfl ?_

theorem run32_projected_delta {R : Type} (sp : TerminalSpec)
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime next : R)
    (initial out : List (Entry32 R)) (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : run32S sp inst program accounts data slot rent runtime initial = .ok ((answer, next), out)) :
    ProjectedVerifyDelta sp (verifierProjection32 initial) (verifierProjection32 out) := by
  unfold run32S at h
  simp only [Bind.bind, StateT.bind] at h
  obtain ⟨⟨⟨result, runtimeAfter, hostAfter⟩, middle⟩, ht, eq⟩ := bind_ok_inv _ _ _ h
  change Result.ok ((result, runtimeAfter), middle) = Result.ok ((answer, next), out) at eq
  cases Result.ok_injective eq
  exact terminalTrace32_projected_delta sp _ _ _ _ _ _ _ _ _ _ _ _ _ ht

#print axioms terminalTrace32_projected_delta
#print axioms run32_projected_delta

end AspisE2E.PortH.L5.Night
