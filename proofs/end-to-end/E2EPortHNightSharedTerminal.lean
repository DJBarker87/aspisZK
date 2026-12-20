import E2EPortHNightTerminalAppend
import E2EPortHNightSettlementProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

private abbrev PreparedFields :=
  pair_forest.PairForestSpendLayoutV1 × nullifier.PlannedPairForestNullifierMarkerV1 ×
    Option pair_forest.TerminalWithdrawalPlanV1 × Option pair_forest.TerminalWithdrawalPlanV1 ×
    Option Usize

private abbrev PreparedAt (R : Type) :=
  (core.result.Result PreparedFields solana_program_error.ProgramError × R) × List (Entry32 R)

private abbrev VerifiedAt (R : Type) :=
  (core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError × R × Unit) ×
    List (Entry32 R)

private abbrev TerminalResult (R : Type) :=
  core.result.Result Unit solana_program_error.ProgramError × R × Unit

/-- The suffix of the translated terminal trace following verification. -/
private def settleVerified {R : Type} (srd : Unit → Slice U8 → Result Unit) (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (prepared : PreparedFields)
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (runtime1 : R) (host1 : Unit) : Trace32 R (TerminalResult R) := do
  let (layout, ready_marker, withdrawal_plan, fee_plan, created_marker_data_len) := prepared
  match answer with
  | core.result.Result.Ok verified =>
    let ai ← Slice.index_usize accounts 0#usize
    let (r3, runtime2) ←
      settleTrace32 inst runtime1 accounts ai
        layout.token_start withdrawal_plan
    match r3 with
    | core.result.Result.Ok _ =>
      match fee_plan with
      | none =>
        let a ← nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready_marker
        let r4 ←
          terminalWrites32 accounts layout inputs.lane verified a created_marker_data_len
        match r4 with
        | core.result.Result.Ok _ =>
          let s ← lift (Array.to_slice verified.result_bytes)
          let host2 ←
            srd
              host1 s
          ok (core.result.Result.Ok (), runtime2, host2)
        | core.result.Result.Err _ => ok (r4, runtime2, host1)
      | some plan =>
        let (r4, runtime3) ←
          feeTrace32 inst runtime2 accounts ai
            layout.token_start inputs.withdrawal plan
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a ←
            nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready_marker
          let r5 ←
            terminalWrites32 accounts layout inputs.lane verified a created_marker_data_len
          match r5 with
          | core.result.Result.Ok _ =>
            let s ← lift (Array.to_slice verified.result_bytes)
            let host2 ←
              srd
                host1 s
            ok (core.result.Result.Ok (), runtime3, host2)
          | core.result.Result.Err _ => ok (r5, runtime3, host1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError) residual
          ok (r5, runtime3, host1)
    | core.result.Result.Err _ => ok (r3, runtime2, host1)
  | core.result.Result.Err err => ok (core.result.Result.Err err, runtime1, host1)

private def finishTerminal {R : Type} (srd : Unit → Slice U8 → Result Unit) (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (prepared : PreparedAt R) (verified : VerifiedAt R) :
    Result (TerminalResult R × List (Entry32 R)) :=
  let ((answer, runtime, host), log) := verified
  match prepared.1.1 with
  | .Err err => .ok ((.Err err, runtime, host), log)
  | .Ok fields => settleVerified srd inst accounts inputs fields answer runtime host log

private def verifyAt {R : Type} (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (host : Unit) (prepared : PreparedAt R) : Result (VerifiedAt R) :=
  match prepared.1.1 with
  | .Err err => .ok ((.Err err, prepared.1.2, host), prepared.2)
  | .Ok (layout, _, _, _, _) => do
    let ((answer, hostOut), log) ← verifyTrace32S sp pool accounts inputs layout slot host prepared.2
    .ok ((answer, prepared.1.2, hostOut), log)

/-- Interpret the explicitly observed Pool preparation SHA sites at the given
digest and the verifier at the supplied terminal host. The actual preparation
and verifier results control settlement, fees, writes, and the return-data call. -/
def terminalWithDigest {R : Type} (digest : Parts → Result DigestBytes) (sp : TerminalSpec)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) : Result (TerminalResult R × List (Entry32 R)) := do
  let loaded ← pair_forest.load_terminal_inputs_v1 pool accounts data
  match loaded with
  | .Err err => .ok ((.Err err, runtime, host), initial)
  | .Ok inputs =>
    let prepared ← outcome digest (prepareTrace32Reads inst pool accounts inputs rent runtime initial)
    let verified ← verifyAt sp pool accounts inputs slot host prepared
    finishTerminal sp.srd inst accounts inputs prepared verified

abbrev TerminalPrepared := PreparedAt
abbrev TerminalVerified := VerifiedAt

/-- The existing settlement continuation when return data is represented
by the shared-oracle host. -/
def finishPreparedTerminal {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (prepared : TerminalPrepared R) (verified : TerminalVerified R) :
    Result (TerminalResult R × List (Entry32 R)) :=
  finishTerminal (fun v _ => .ok v) inst accounts inputs prepared verified

theorem terminalWithDigest_loaded_compose {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (slot : U64) (rent : solana_rent.Rent)
    (runtime : R) (host : Unit) (initial : List (Entry32 R))
    (loaded : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) :
    terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
      inst pool accounts data slot rent runtime host initial = (do
      let prepared ← outcome (sharedDigest H)
        (prepareTrace32Reads inst pool accounts inputs rent runtime initial)
      let verified ← verifyPrepared dc lc pool accounts inputs slot host prepared H
      finishPreparedTerminal inst accounts inputs prepared verified) := by
  rw [terminalWithDigest, loaded, bind_ok]
  rfl

/-- Instantiating the digest with the pinned SDK SHA operation recovers the
full original terminal trace, including outer failure and divergence. -/
theorem terminalWithDigest_sdk {R : Type} (sp : TerminalSpec)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) :
    terminalWithDigest sdkDigest sp inst pool accounts data slot rent runtime host initial =
      terminalTrace32S sp inst pool accounts data slot rent runtime host initial := by
  unfold terminalWithDigest terminalTrace32S
  simp only [Bind.bind, StateT.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    plain32, Aeneas.Std.bind_assoc, bind_ok]
  apply congrArg (Aeneas.Std.bind (pair_forest.load_terminal_inputs_v1 pool accounts data))
  funext loaded
  cases loaded with
  | Err err => simp only [plain32, bind_ok]
  | Ok inputs =>
    dsimp only
    rw [prepareTrace32Reads_outcome]
    simp only [StateT.bind]
    apply congrArg (Aeneas.Std.bind (prepareTrace32 inst pool accounts inputs rent runtime initial))
    funext pre
    rcases pre with ⟨⟨status, preRuntime⟩, preLog⟩
    cases status with
    | Err err => simp only [verifyAt, finishTerminal, plain32, bind_ok]
    | Ok fields =>
      rcases fields with ⟨layout, marker, withdrawal, fee, created⟩
      simp only [verifyAt, Aeneas.Std.bind_assoc]
      apply congrArg (Aeneas.Std.bind (verifyTrace32S sp pool accounts inputs layout slot host preLog))
      funext result
      rcases result with ⟨⟨answer, newHost⟩, newLog⟩
      change Aeneas.Std.bind (Result.ok ((answer, preRuntime, newHost), newLog))
        (finishTerminal sp.srd inst accounts inputs
          ((.Ok (layout, marker, withdrawal, fee, created), preRuntime), preLog)) = _
      rw [bind_ok]
      cases answer with
      | Ok _ => rfl
      | Err _ =>
        simp only [finishTerminal, settleVerified, MonadLift.monadLift, liftM,
          MonadLiftT.monadLift, plain32, bind_ok]

private theorem settleVerified_appends {R : Type} (srd : Unit → Slice U8 → Result Unit)
    (inst : processor.PoolCpiRuntimeV1 R) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (prepared : PreparedFields)
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (runtime : R) (host : Unit) :
    TraceAppends (settleVerified srd inst accounts inputs prepared answer runtime host) := by
  rcases prepared with ⟨layout, marker, withdrawal, fee, created⟩
  unfold settleVerified
  dsimp only
  cases answer
  all_goals
    repeat' first
    | apply TraceAppends.settle
    | apply TraceAppends.fee
    | unfold terminalWrites32; apply TraceAppends.liftTrace
    | apply TraceAppends.bind <;> try intro value
    | apply TraceAppends.plain
    | split

private theorem finishTerminal_appends {R : Type} (srd : Unit → Slice U8 → Result Unit)
    (inst : processor.PoolCpiRuntimeV1 R) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (prepared : PreparedAt R) (verified : VerifiedAt R)
    (result : TerminalResult R) (out : List (Entry32 R))
    (run : finishTerminal srd inst accounts inputs prepared verified = .ok (result, out)) :
    ∃ suffix, out = verified.2 ++ suffix := by
  rcases verified with ⟨⟨answer, runtime, host⟩, log⟩
  unfold finishTerminal at run
  cases status : prepared.1.1 with
  | Err err =>
    rw [status] at run
    exact ⟨[], (congrArg Prod.snd (Result.ok_injective run)).symm.trans (List.append_nil _).symm⟩
  | Ok fields =>
    rw [status] at run
    exact settleVerified_appends _ _ _ _ _ _ _ _ _ _ _ run

private theorem settleVerified_preserves {R : Type} (srd : Unit → Slice U8 → Result Unit)
    (inst : processor.PoolCpiRuntimeV1 R) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (prepared : PreparedFields)
    (answer : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError)
    (runtime : R) (host : Unit) :
    PreservesVerifierLog (settleVerified srd inst accounts inputs prepared answer runtime host) := by
  rcases prepared with ⟨layout, marker, withdrawal, fee, created⟩
  unfold settleVerified
  dsimp only
  cases answer
  all_goals
    repeat' first
    | apply PreservesVerifierLog.settle
    | apply PreservesVerifierLog.fee
    | apply PreservesVerifierLog.writes
    | apply PreservesVerifierLog.bind <;> try intro value
    | apply PreservesVerifierLog.plain
    | split

/-- In a returned terminal, the log before verification extends the incoming
log, and the log after settlement extends the verified log. Both extensions
contain only non-verifier entries, even for a returned ProgramError. -/
theorem terminalWithDigest_loaded_returns {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (slot : U64) (rent : solana_rent.Rent)
    (runtime : R) (host : Unit) (initial out : List (Entry32 R)) (result : TerminalResult R)
    (loaded : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (run : terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
      inst pool accounts data slot rent runtime host initial = .ok (result, out)) :
    ∃ (prepared : PreparedAt R) (verified : VerifiedAt R),
      outcome (sharedDigest H) (prepareTrace32Reads inst pool accounts inputs rent runtime initial) =
        .ok prepared ∧
      verifyPrepared dc lc pool accounts inputs slot host prepared H = .ok verified ∧
      NoVerifierAppend initial prepared.2 ∧ NoVerifierAppend verified.2 out := by
  unfold terminalWithDigest at run
  rw [loaded, bind_ok] at run
  obtain ⟨prepared, prep, later⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  obtain ⟨verified, verify, final⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ later
  have clean := prepareTrace32Reads_preservesVerifierLog _ _ _ _ _ _ _ _ _ _ prep
  refine ⟨prepared, verified, prep, verify, clean, ?_⟩
  rcases verified with ⟨⟨answer, nextRuntime, nextHost⟩, log⟩
  unfold finishTerminal at final
  cases status : prepared.1.1 with
  | Err err =>
    rw [status] at final
    cases Result.ok_injective final
    exact NoVerifierAppend.refl _
  | Ok fields =>
    rw [status] at final
    exact settleVerified_preserves _ _ _ _ _ _ _ _ _ _ _ final

#print axioms terminalWithDigest_loaded_compose
#print axioms terminalWithDigest_loaded_returns

/-- In the loaded shared-oracle terminal, either verification leaves its
preparation log unchanged or its returned invocation survives at exactly the
preparation length, even when the final terminal result is a ProgramError. -/
theorem terminalLoaded_verifier_occurrence {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.TerminalInputsV1) (slot : U64) (rent : solana_rent.Rent)
    (runtime : R) (host : Unit) (initial out : List (Entry32 R)) (result : TerminalResult R)
    (loaded : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (run : terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
      inst pool accounts data slot rent runtime host initial = .ok (result, out)) :
    ∃ prepared : PreparedAt R,
      outcome (sharedDigest H) (prepareTrace32Reads inst pool accounts inputs rent runtime initial) =
        .ok prepared ∧
      ((∃ answer : VerifiedAt R, verifyPrepared dc lc pool accounts inputs slot host prepared H =
        .ok answer ∧ answer.2 = prepared.2 ∧ ∃ suffix, out = prepared.2 ++ suffix) ∨
      ∃ ix infos ret owned clock suffix,
        out = prepared.2 ++ [.verifier (.invoke_for_return_data () () ix infos ret)] ++ suffix ∧
        out[prepared.2.length]? = some (.verifier (.invoke_for_return_data () () ix infos ret)) ∧
        out.take prepared.2.length = prepared.2 ∧
        paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
        observedReply ix.program_id (Stage2.observed (dig H)
          ⟨ix.program_id, owned, ix.data.slice, clock⟩) = .ok (ret, ())) := by
  unfold terminalWithDigest at run
  rw [loaded, bind_ok] at run
  obtain ⟨prepared, prep, later⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ run
  obtain ⟨verified, verify, final⟩ := AspisE2E.PoolCostF.bind_ok_inv' _ _ _ later
  obtain ⟨suffix, post⟩ := finishTerminal_appends _ _ _ _ _ _ _ _ final
  have checked : verifyPrepared dc lc pool accounts inputs slot host prepared H = .ok verified :=
    verify
  refine ⟨prepared, prep, ?_⟩
  rcases prepared with ⟨⟨status, preRuntime⟩, preLog⟩
  cases status with
  | Err err =>
    have logEq : verified.2 = preLog := (congrArg Prod.snd (Result.ok_injective checked)).symm
    exact Or.inl ⟨verified, checked, logEq, suffix, by simpa only [logEq] using post⟩
  | Ok fields =>
    rcases fields with ⟨layout, marker, withdrawal, fee, created⟩
    unfold verifyPrepared at checked
    obtain ⟨⟨⟨answer, hostOut⟩, newLog⟩, stage, h⟩ :=
      AspisE2E.PoolCostF.bind_ok_inv' _ _ _ checked
    have hLog : verified.2 = newLog := (congrArg Prod.snd (Result.ok_injective h)).symm
    rw [hLog] at post
    rcases verifyTrace32_observed_delta dc lc H pool accounts inputs layout slot host hostOut
      preLog newLog answer stage with empty | ⟨ix, infos, ret, owned, clock, eq, _, snap, reply⟩
    · exact Or.inl ⟨verified, verify, hLog.trans empty, suffix, by simpa only [empty] using post⟩
    · rw [eq] at post
      refine Or.inr ⟨ix, infos, ret, owned, clock, suffix, post, ?_, ?_, snap, reply⟩
      · rw [post, List.append_assoc, List.getElem?_append_right (by rfl), Nat.sub_self]
        rfl
      · rw [post, List.append_assoc]
        simp

#print axioms terminalLoaded_verifier_occurrence

#print axioms terminalWithDigest_sdk

private theorem finish_keeps_reads {A B : Type} (p : ReadProgram A) (f : A → Result B)
    (H : Oracle) :
    (eval H (readBind p fun a => .done (f a))).1 = (eval H p).1 := by
  rw [readBind_eval]
  rcases eval H p with ⟨before, r⟩
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
  · exact List.append_nil before
  · rfl
  · rfl

private theorem readBind_keeps_history {A B C : Type} (p : ReadProgram A)
    (k : A → ReadProgram B) (l : A → ReadProgram C) (H : Oracle)
    (same : ∀ a, (eval H (k a)).1 = (eval H (l a)).1) :
    (eval H (readBind p k)).1 = (eval H (readBind p l)).1 := by
  rw [readBind_eval, readBind_eval]
  rcases eval H p with ⟨before, r⟩
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
  · change before ++ (eval H (k a)).1 = before ++ (eval H (l a)).1
    rw [same a]
  · rfl
  · rfl

/-- The causal prefix from preparation and verifier execution survives the
entire modeled terminal suffix byte for byte, including repeated requests
and reads preceding a rejection or outer error. -/
theorem terminalLoaded_program {R : Type} (dc : DataCells) (lc : LamportCells)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) :
    let prep := prepareTrace32Reads inst pool accounts inputs rent runtime initial
    ∃ (k : PreparedAt R → ReadProgram (VerifiedAt R))
      (p : ReadProgram (TerminalResult R × List (Entry32 R))),
      (∀ a, Realizes (k a) 1585 (verifyPrepared dc lc pool accounts inputs slot host a)) ∧
      Realizes p 1587 (fun H => do
        let a ← outcome (sharedDigest H) prep
        let v ← verifyAt (oracleSpec dc lc H) pool accounts inputs slot host a
        finishTerminal (oracleSpec dc lc H).srd inst accounts inputs a v) ∧
      (∀ H, (eval H p).1 = (eval H (readBind (oracleProgram prep) k)).1) ∧
      (∀ H, (eval H (oracleProgram prep)).1 =
        (eval (sharedDigest H) prep).1.map (fun row => (flatten row.1, H (flatten row.1)))) ∧
      (∀ a err, a.1.1 = .Err err → ∀ H, (eval H (k a)).1 = []) := by
  intro prep
  obtain ⟨k, verify, _, poolReads, rejected⟩ :=
    prepareVerify_program dc lc inst pool accounts inputs slot rent runtime host initial
  let finish := fun a => finishTerminal (fun hostOut _ => .ok hostOut) inst accounts inputs a
  let tail := fun a => readBind (k a) fun v => .done (finish a v)
  have hTail (a : PreparedAt R) : Realizes (tail a) 1585 (fun H => do
      let v ← verifyAt (oracleSpec dc lc H) pool accounts inputs slot host a
      finishTerminal (oracleSpec dc lc H).srd inst accounts inputs a v) :=
    realizes_bind (m := 0) (verify a) (fun v => fun _ => ⟨rfl, Nat.zero_le _⟩)
  have hPrep : Realizes (oracleProgram prep) 2 (fun H => outcome (sharedDigest H) prep) := by
    intro H
    rw [oracleProgram_eval, List.length_map]
    exact ⟨rfl, prepareTrace32Reads_count _ _ _ _ _ _ _ _⟩
  refine ⟨k, readBind (oracleProgram prep) tail, verify, realizes_bind hPrep hTail,
    fun H => readBind_keeps_history _ _ _ H (fun a => finish_keeps_reads (k a) (finish a) H),
    poolReads, rejected⟩

/-- One program for full terminal outcomes under the shared digest on
explicit Pool preparation reads and the oracle verifier runtime. Input
loading runs before either set of reads. -/
theorem terminalWithDigest_program {R : Type} (dc : DataCells) (lc : LamportCells)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R) (host : Unit)
    (initial : List (Entry32 R)) :
    ∃ p : ReadProgram (TerminalResult R × List (Entry32 R)),
      Realizes p 1587 (fun H =>
        terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
          inst pool accounts data slot rent runtime host initial) ∧
      (∀ H, (¬ ∃ inputs, pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs)) →
        (eval H p).1 = []) := by
  let load := pair_forest.load_terminal_inputs_v1 pool accounts data
  let tails := fun inputs =>
    terminalLoaded_program dc lc inst pool accounts inputs slot rent runtime host initial
  let tail (loaded : core.result.Result pair_forest.TerminalInputsV1 solana_program_error.ProgramError) :
      ReadProgram (TerminalResult R × List (Entry32 R)) :=
    match loaded with
    | .Err err => .done (.ok ((.Err err, runtime, host), initial))
    | .Ok inputs => Classical.choose (Classical.choose_spec (tails inputs))
  have hTail (loaded : core.result.Result pair_forest.TerminalInputsV1
      solana_program_error.ProgramError) :
      Realizes (tail loaded) 1587 (fun H =>
        match loaded with
        | .Err err => .ok ((.Err err, runtime, host), initial)
        | .Ok inputs => do
          let a ← outcome (sharedDigest H) (prepareTrace32Reads inst pool accounts inputs rent runtime initial)
          let v ← verifyAt (oracleSpec dc lc H) pool accounts inputs slot host a
          finishTerminal (oracleSpec dc lc H).srd inst accounts inputs a v) := by
    cases loaded with
    | Err err => exact fun _ => ⟨rfl, Nat.zero_le _⟩
    | Ok inputs => exact (Classical.choose_spec (Classical.choose_spec (tails inputs))).2.1
  refine ⟨readBind (.done load) tail, realizes_bind (n := 0) (fun _ => ⟨rfl, Nat.le_refl _⟩) hTail, ?_⟩
  intro H rejected
  rw [readBind_eval]
  dsimp only [eval]
  rcases AspisE2E.PoolCostF.result_trichotomy load with ⟨value, h⟩ | ⟨err, h⟩ | h
  · rw [h]
    cases value with
    | Err _ => rfl
    | Ok inputs => exact False.elim (rejected ⟨inputs, h⟩)
  · rw [h]
    rfl
  · rw [h]
    rfl

#print axioms terminalLoaded_program
#print axioms terminalWithDigest_program

end AspisE2E.PortH.Night.Sha
