import E2EHarvestNativeReceiptReplay
import E2EPortHNightVerifierOccurrence
import E2EHarvestReplyCell
import E2EPortHG1ReplayAlignment
import AspisPoolRequestWire

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.Logged28
open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS
open AspisE2E.PortH.G3 AspisE2E.PortH.G4
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.State.MarkerFold33.PortS
open AspisE2E.PortH AspisE2E.PortH.G1 AspisE2E.PortH.G4 AspisE2E.PortH.Accept AspisE2E.PortH.Night.Sha
open AspisE2E.OracleRow AspisE2E.LeafTreeCore.PortS AspisE2E.LeafTreeCore
open aspis_statement.pool_v1.pair_forest_terminal

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The emitted verifier instruction has the payment dispatch tag from
its actual encoded terminal request. -/
private theorem verification_append_payment {R : Type} {sp : TerminalSpec}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (verified : pair_forest.TerminalVerifiedV1) (host : Unit)
    (before after : List (Entry R))
    (run : verifyTraceS sp pool accounts inputs layout slot () before =
      .ok ((.Ok verified, host), after)) :
    ∃ ix infos ret, after = before ++ [.verifier (.invoke_for_return_data () () ix infos (.Ok ret))] ∧
      PaymentMagic ix.data.slice := by
  obtain ⟨ai, ai1, ai2, s, ai3, ai4, s1, h1, _, hostRun⟩ :=
    verifyTraceS_host_lane pool accounts inputs layout slot verified host before after run
  unfold hostVerifyS at hostRun
  obtain ⟨result, log, dispatch, hostRun⟩ := trace_bind_inv _ _ _ _ hostRun
  obtain ⟨same, logEq⟩ := trace_pure_ok_inv _ _ _ _ hostRun
  have resultEq : result = .Ok verified.authenticated := (Prod.mk.inj same).1
  subst resultEq
  subst log
  unfold dispatchTraceS at dispatch
  obtain ⟨planAnswer, planRun, dispatch⟩ := trace_lift_inv _ _ _ _ dispatch
  obtain ⟨branch, branchRun, dispatch⟩ := trace_lift_inv _ _ _ _ dispatch
  cases branch with
  | Break _ =>
    dsimp only at dispatch
    obtain ⟨answer, result, eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ dispatch
    have eqAnswer : answer = .Ok verified.authenticated := (Prod.mk.inj (Result.ok_injective eq)).1
    subst eqAnswer
    exact False.elim (from_residual_not_ok _ _ _ result)
  | Continue plan =>
    rw [try_branch_continue_inv planAnswer plan branchRun] at planRun
    dsimp only at dispatch
    obtain ⟨⟨verifiedResult, state⟩, log, called, done⟩ := trace_bind_inv _ _ _ _ dispatch
    obtain ⟨resultEq, logEq⟩ := trace_pure_ok_inv _ _ _ _ done
    change verifiedResult = .Ok verified.authenticated at resultEq
    subst verifiedResult
    subst log
    unfold verifierStageS at called
    obtain ⟨calls, logged, listEq⟩ :=
      collect_inv _ Entry.verifier before after (core.result.Result.Ok verified.authenticated) state called
    obtain ⟨ix, infos, program, bytes, _, exactCalls, _, _, dataEq⟩ :=
      verifier_readonly_log_plan metas sp.vr plan ai4 ai ai1 ai2 s ai3 s1
        () state [] calls verified.authenticated logged
    obtain ⟨wire, encoded, copied⟩ := plan_encodes_request (plan := plan) (h := planRun)
    obtain ⟨payment, _, wireEq⟩ := request_encode_layout inputs.request wire encoded
    have dataBytes : ix.data.slice.val = wire.val := by
      rw [dataEq]
      have copyBytes := congrArg Slice.val (byte_vector_copy _ _ copied)
      simpa only [Array.to_slice, Slice.from_val] using copyBytes
    refine ⟨ix, infos, some (program, bytes), ?_, ?_⟩
    · simpa only [exactCalls, List.nil_append, List.map_cons, List.map_nil] using listEq
    · unfold PaymentMagic
      rw [dataBytes, wireEq]
      simp only [requestWire, Array.from_val] <;> rfl

/-- The source wrapper's exact success and readback already carry the
concrete verifier execution when the request has the payment tag. -/
theorem concrete_of_payment_reply_cell {dc : DataCells} {lc : LamportCells}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {ret : InvocationReturnData}
    (tag : PaymentMagic ix.data.slice) (cell : ReplyCell dc lc ix infos ret) :
    ConcreteVerifierAccepts dc lc ix infos ret := by
  obtain ⟨outcome, readback⟩ := cell tag
  rw [(wrapperSetterReport_exact _ _ _).1] at outcome
  obtain ⟨bytes, adapter, _, report, _⟩ := payment_successful_wrapper_setter _ _ _ tag outcome
  obtain ⟨prior, visible, copied, rfl⟩ := readback bytes (by rw [report])
  rw [(payment_return_shape prior ix.program_id bytes visible copied).1]
  exact concrete_of_execution dc lc ix infos bytes visible adapter outcome copied

private theorem verifier_member {R : Type} {log : List (Entry32 R)} {call : VerifierRecord Unit}
    (member : .verifier call ∈ log) : call ∈ verifierRecords log :=
  List.mem_filterMap.mpr ⟨.verifier call, member, rfl⟩

private theorem verifierRecords_append {R : Type} (left right : List (Entry32 R)) :
    verifierRecords (left ++ right) = verifierRecords left ++ verifierRecords right :=
  List.filterMap_append

/-- The successful terminal log contains exactly the emitted payment
verifier record. Settle, fee and writes cannot substitute a different
record for the one built by the verifier stage. -/
theorem terminal_verifier_is_payment {sp : TerminalSpec} {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) (slot : U64)
    (rent : solana_rent.Rent) (r after : R) (host : Unit) (log : List (Entry32 R))
    (run : terminalTrace32S sp inst pool accounts data slot rent r () [] = .ok ((.Ok (), after, host), log))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) (ret : ReturnData)
    (member : .verifier (.invoke_for_return_data () () ix infos ret) ∈ log) :
    PaymentMagic ix.data.slice := by
  obtain ⟨inputs, layout, marker, plan, payment, created, r1, r2, verified, host1, master, image,
    prepared, verifiedLog, settled, paid, _, prep, verify, _, settle, fee, _, writes⟩ :=
    terminalTrace32_stagesS inst pool accounts data slot rent r after () host [] log run
  obtain ⟨log30, run30, liftEq⟩ := liftTrace30_inv _ prepared verifiedLog _ verify
  obtain ⟨actual, ai, returned, exactLog, isPayment⟩ :=
    verification_append_payment metas pool accounts inputs layout slot verified host1 [] log30 run30
  obtain ⟨prefixLog, prepEq, emptyPrep⟩ :=
    prepareTrace32_noVerifierAppend inst pool accounts inputs rent r r1 [] prepared _ prep
  have prepareNo : verifierRecords prepared = [] := by
    simpa only [prepEq, List.nil_append] using emptyPrep
  have feeNo : NoVerifierAppend settled paid := by
    cases payment with
    | none => exact fee.2 ▸ NoVerifierAppend.refl _
    | some p =>
      exact feeTrace32_noVerifierAppend inst r2 after accounts master layout.token_start
        inputs.withdrawal p settled paid fee
  obtain ⟨suffix, outEq, suffixNo⟩ :=
    (settleTrace32_noVerifierAppend inst r1 r2 accounts master layout.token_start plan
      verifiedLog settled settle).trans
        (feeNo.trans (terminalWrites32_noVerifierAppend accounts layout inputs verified image created paid log writes))
  have records := verifier_member member
  rw [outEq, verifierRecords_append, suffixNo, List.append_nil,
    liftEq, verifierRecords_append, prepareNo, List.nil_append, exactLog] at records
  change _ ∈ [VerifierRecord.invoke_for_return_data () () actual ai (.Ok returned)] at records
  have eq := List.mem_singleton.mp records
  cases eq
  exact isPayment

private theorem noVerifier_in_lift {R A : Type} {m : Trace R A} {value : A}
    {log : List (Entry R)} (none : NoNewVerifier m) (run : m [] = .ok (value, log))
    (record : VerifierRecord Unit) :
    .verifier record ∉ log.map liftEntry30 := by
  intro member
  obtain ⟨entry, atSource, same⟩ := List.mem_map.mp member
  cases entry with
  | pool _ => cases same
  | WRITE _ _ _ _ _ => cases same
  | verifier event =>
    exact List.not_mem_nil (none _ _ _ run event atSource)

/-- Any observed verifier callback in a successful dispatcher log is
the emitted terminal payment wrapper call. This proof needs no
campaign frame and covers all dispatcher branches. -/
theorem dispatched_verifier_is_payment {sp : TerminalSpec}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (run : processTraceAt7S sp env pool accounts data [] = .ok (.Ok (), log))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) (ret : ReturnData)
    (member : .verifier (.invoke_for_return_data () () ix infos ret) ∈ log) :
    PaymentMagic ix.data.slice := by
  cases processTraceAt7_casesS (sp := sp) env pool accounts data log run with
  | init _ _ _ logged logEq _ =>
    rw [logEq] at member
    exact False.elim (noVerifier_in_lift (initialize_no_verifier _ _ _ _ _ _) logged _ member)
  | checkpoint _ _ _ logged logEq _ =>
    rw [logEq] at member
    exact False.elim (noVerifier_in_lift (checkpoint_no_verifier _ _ _ _ _ _) logged _ member)
  | deposit _ _ _ logged logEq _ =>
    rw [logEq] at member
    exact False.elim (noVerifier_in_lift (deposit_no_verifier _ _ _ _ _ _) logged _ member)
  | terminal clock rent _ _ logged _ =>
    unfold run32S at logged
    change Aeneas.Std.bind (terminalTrace32S sp solana pool accounts data clock.slot rent () () []) _ = _
      at logged
    obtain ⟨⟨⟨answer, rt, host⟩, emitted⟩, trace, projected⟩ :=
      AspisRefine.Pool.bind_ok_inv _ _ _ logged
    change Result.ok ((answer, rt), emitted) = .ok ((.Ok (), ()), log) at projected
    cases Result.ok_injective projected
    exact terminal_verifier_is_payment metas solana pool accounts data clock.slot rent () () host log
      trace ix infos ret member

/-- At the real digest interpretation the SDK source alone supplies
the existing full-reply replay premise. The concrete ReplyCell rows
are associated with the actual payment request by the source proof. -/
theorem native_process_replay_real
    {dc : DataCells} {lc : LamportCells} {H : Oracle}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (run : processAt7V solanaSpec.host env pool accounts data = .ok (.Ok ()))
    (replyCells : ∀ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) →
      OnReplies log (ReplyCell dc lc)) :
    processAt7V (oracleSpec dc lc H).host env pool accounts data = .ok (.Ok ()) ∧
    ∃ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) ∧
      processTraceAt7S (oracleSpec dc lc H) env pool accounts data [] = .ok (.Ok (), log) := by
  apply processAt7V_oracle_replay solanaSpec dc lc H env pool accounts data (.Ok ()) run
  intro log source
  apply replyOn32_real dc lc H env pool accounts data log digest source
  intro ix infos ret member returned
  exact concrete_of_payment_reply_cell (dispatched_verifier_is_payment metas env pool accounts data log
    source ix infos (.Ok ret) member) (replyCells log source ix infos ret member returned)

/-- Retarget a committed root at a world where the adopted SDK digest
equation holds, using exactly the source and target logs. -/
theorem concrete_root_real_class
    {dc : DataCells} {lc : LamportCells} {H : Oracle} {pool : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {natives : List NativeVaultSpec}
    {create : SignedCopyOneSemantics} {u v : InvocationPostState} {s : SignedInvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {root : Execution21}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (source : ConcreteRoot dc lc pool cells lamports natives create u s v w lp root) :
    RootClassE2ENoG3 (oracleSpec dc lc H) pool cells lamports create u s v w lp root := by
  cases source with
  | nonPoolRoot ix infos sg before after ok body foreign all endpoints atom zero gate =>
    exact .nonPoolRoot ix infos sg before after ok body foreign all endpoints atom zero
      (nested_retarget pool body gate)
  | poolRoot env _ success entry _ _ attributed visible =>
    cases entry with
    | mk ix infos sg before after ok body eq prog proc faithful bounds owner bytes balance =>
      cases eq
      obtain ⟨target, log, src, dst⟩ := native_process_replay_real metas digest env pool infos ix.data.slice
        proc (attributed ix infos sg before after ok body rfl)
      have unique : ∀ other, processTraceAt7S (oracleSpec dc lc H) env pool infos ix.data.slice [] =
          .ok (.Ok (), other) → other = log := fun _ replay =>
        (Prod.mk.inj (Result.ok_injective (replay.symm.trans dst))).2
      exact .poolRoot env _ success
        (.mk ix infos sg before after ok body rfl prog target
          (fun hs other run => (unique other run).symm ▸ faithful hs log src)
          (fun other run => (unique other run).symm ▸ bounds log src)
          owner bytes balance) visible

theorem concrete_tx_real_class
    {dc : DataCells} {lc : LamportCells} {H : Oracle} {pool system : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {natives : List NativeVaultSpec}
    {create : SignedCopyOneSemantics} {u v : InvocationPostState} {s : SignedInvocationPostState}
    {w : WriteDataPostState} {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {tx : ObservedTransaction13}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (source : ConcreteTx dc lc pool system cells lamports natives create u s v w lp tx) :
    TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system cells lamports create u s v w lp tx := by
  unfold ConcreteTx at source
  cases committed : tx.1.committed with
  | false => exact .failed committed (by simpa only [committed, Bool.false_eq_true, ite_false] using source)
  | true =>
    simp only [committed, ite_true] at source
    exact .committed committed source.1 source.2.1
      (fun root member => concrete_root_real_class metas digest (source.2.2 root member))

/-- The real verifier digest law and the reached Pool digest comparison
have distinct source interpretations. Given the existing reached Pool
comparison at the actual dispatcher environment, the source produces
the pointwise returnedFrame with no selected driver occurrence. -/
theorem returned_frame_of_native_real
    {dc : DataCells} {lc : LamportCells} {H : Oracle}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (source : processAt7V solanaSpec.host env pool accounts data = .ok (.Ok ()))
    (replyCells : ∀ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) →
      OnReplies log (ReplyCell dc lc))
    (poolDigest : ∀ clock rent, env.clock = .ok (.Ok clock) → env.rent = .ok (.Ok rent) →
      reachedAgreement H pool accounts data rent) :
    returnedFrame dc lc H pool accounts data := by
  intro magic
  have process := (native_process_replay_real metas digest env pool accounts data source replyCells).1
  obtain ⟨clock, rent, rt, clockRun, rentRun, terminal⟩ :=
    processAt7V_terminal_of_magic (oracleSpec dc lc H).host env pool accounts data process magic
  unfold processTerminalV at terminal
  obtain ⟨⟨answer, _, _⟩, returned, eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ terminal
  have accepted : answer = .Ok () := congrArg Prod.fst (Result.ok_injective eq)
  subst answer
  have sim := terminalTrace32_simulationS (sp := oracleSpec dc lc H) solana pool accounts data
    clock.slot rent () () []
  unfold Projects at sim
  rw [returned] at sim
  obtain ⟨⟨output, log⟩, logged, outputEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ sim
  have equal : output = (.Ok (), (), ()) := Result.ok_injective outputEq
  subst output
  obtain ⟨inputs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, load, _⟩ :=
    terminalTrace32_stagesS solana pool accounts data clock.slot rent () () () () [] log logged
  let c := terminalInput pool accounts data clock.slot rent
  exact ⟨clock.slot, rent, log, (c.run_eq_sdk_of_reached dc lc H inputs load
    (poolDigest clock rent clockRun rentRun inputs load)).trans logged⟩

#print axioms verification_append_payment
#print axioms concrete_of_payment_reply_cell
#print axioms native_process_replay_real
#print axioms concrete_tx_real_class
#print axioms returned_frame_of_native_real
end AspisE2E.PortH.RuntimeNP
