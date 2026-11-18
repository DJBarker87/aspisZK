import AspisStateRawPoolOld8
import AspisStateMarkerPost

noncomputable section
namespace AspisRefine.State.RawMarker8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.State.MarkerFold33 AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Retains the image projection omitted by the older stage statement. This
is an emitted computation equation, not an image-correctness hypothesis. -/
theorem source_image8 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (hostOut : Unit) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : terminalTrace solana pool accounts data slot rent r () [] = .ok ((.Ok (),a,hostOut),out)) :
    ∃ inputs layout ready plan created r1 verified host1 master image l1 l2 l3,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      prepareTrace solana pool accounts inputs rent r [] = .ok ((.Ok (layout,ready,plan,created),r1),l1) ∧
      verifyTrace pool accounts inputs layout slot () l1 = .ok ((.Ok verified,host1),l2) ∧
      settleTrace solana r1 accounts master layout.token_start plan l2 = .ok ((.Ok (),a),l3) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
      terminalWrites accounts layout inputs.lane verified image created l3 = .ok (.Ok (),out) := by
  unfold terminalTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,
      by assumption,(by first | assumption | rfl),by assumption⟩

theorem run_image8 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r a : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent r [] = .ok ((.Ok (),a),out)) :
    ∃ inputs layout ready plan created r1 verified host1 master image l1 l2 l3,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      prepareTrace solana pool accounts inputs rent r [] = .ok ((.Ok (layout,ready,plan,created),r1),l1) ∧
      verifyTrace pool accounts inputs layout slot () l1 = .ok ((.Ok verified,host1),l2) ∧
      settleTrace solana r1 accounts master layout.token_start plan l2 = .ok ((.Ok (),a),l3) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
      terminalWrites accounts layout inputs.lane verified image created l3 = .ok (.Ok (),out) := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    exact source_image8 pool accounts data slot rent r _ _ _ (by assumption)

/-- Two final records in the SAME ordered source log are the same record.
No source-log/raw-child equality or second observation carrier is used. -/
theorem same_last8 {α : Type} (p q : List α) (x y : α)
    (same : p ++ [x] = q ++ [y]) : x = y := by
  have last := congrArg List.getLast? same
  simpa only [List.getLast?_append,List.getLast?_singleton,Option.or,Option.some.injEq] using last

theorem writes_last8 {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    ∃ account prior, Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = prior ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] ∧
      account_write.write_account_data_v1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  unfold terminalWrites write emit at h
  simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,bind_ok] at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    exact ⟨_,_,by assumption,rfl,by assumption⟩

/-- Stronger source occurrence form of terminal_marker_last_write. It keeps
its source nullifier provenance while identifying the actual final log record
and the actual spend-layout planner. The older local-boundary theorem is
reused, not recompiled or treated as a raw occurrence linker. -/
theorem source_last8 (w : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent r [] = .ok ((.Ok (),a),out)) :
    ∃ inputs layout payload image account prior,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload = .ok (.Ok image) ∧
      out = prior ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] ∧
      account_write.write_account_data_v1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  have simulation := run_simulation solana pool accounts data slot rent r []
  unfold Projects at simulation
  rw [h] at simulation
  simp only [bind_ok] at simulation
  have plain : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent r = .ok (.Ok (),a) :=
    simulation.symm
  obtain ⟨inputs0,layout0,payload0,image0,account0,load0,null0,encode0,index0,write0,last0⟩ :=
    AspisRefine.State.terminal_marker_last_write w boundary pool accounts data slot rent r a plain
  obtain ⟨inputs,layout,ready,plan,created,r1,verified,host1,master,image,l1,l2,l3,
      load,prepare,verify,settle,projection,writes⟩ := run_image8 pool accounts data slot rent r a out h
  unfold prepareTrace at prepare
  obtain ⟨pre,hprep,logEq⟩ := collect_inv _ Entry.pool [] l1 _ r1 prepare
  obtain ⟨payload,hnull,hencode⟩ := AspisRefine.State.preparation_encodes_nullifier
    (logged solana) pool accounts inputs rent (r,[]) (r1,pre) layout ready plan created hprep
  have imageEq : ready.encoded_marker = image := Result.ok_injective projection
  rw [imageEq] at hencode
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (load0.symm.trans load))
  subst inputs0
  have nfEq : payload.nullifier = payload0.nullifier := Result.ok_injective (hnull.symm.trans null0)
  have actualNullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputs.request.public = .ok payload.nullifier := by rw [nfEq]; exact null0
  have layoutSource := prepare_layout_call (logged solana) pool accounts inputs rent (r,[]) (r1,pre)
    layout ready plan created hprep
  obtain ⟨ma,prior,hma,logLast,writeMarker⟩ := writes_last8 accounts layout inputs.lane verified image created l3 out writes
  exact ⟨inputs,layout,payload,image,ma,prior,load,layoutSource,hma,actualNullifier,hencode,logLast,writeMarker⟩

#print axioms source_image8
#print axioms run_image8
#print axioms same_last8
#print axioms writes_last8
#print axioms source_last8
end AspisRefine.State.RawMarker8
end
