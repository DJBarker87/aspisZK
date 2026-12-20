import E2EConditionalForgeryProof
import E2EConditionalLayoutBridge
import E2EConditionalDoubleSpend
import E2EPortHG1MorningProofTail
import E2EPortHNightVerifierOccurrence
import E2EHarvestNativeVerifierMagic
import E2EHarvestProposedRuntimeRows
import E2EWitnessV7Obstruction

/-!
# E2EConditionalForgery — Derived Real `"ASQ8"` Forgery Round (B10-5 / B11-2)

Connects the pure verifier forgery proof (`E2EConditionalForgeryProof.forgedProof55815`) to real
`"ASQ8"` Pool terminal calls constructed from `cWdr`:

1. **Proof-only replacement (`buildForgedCall`, `forged_call_rejected_all_oracles`)**:
   Replaces `cWdr.accounts[layoutWdr.proof_index]` with the 56,503-byte forged proof buffer whose
   tail `[688..56503]` is `forgedProof55815`. Even with `cWdr`'s pre-payout unoccupied marker,
   `forgedProof55815` passes `parse_packed_shape` and `canonical_scan` (with `VerifierSevenAllocsOK`
   derived from `cWdr`, zero completeness rows) and is rejected inside `verify_unobserved (dig H)`
   at the first sumcheck consistency check (`Error::Boundary 0`: `p_0(0) + p_0(1) = 0 ≠ 1`).
   This is an **oracle-independent protocol-consistency rejection**, not a cryptographic (hash-oracle)
   rejection.
2. **Audit B11-2 Repair (`buildForgedCallWithMarker`, `forged_call_with_marker_rejected_all_oracles_at`)**:
   In the 7-round devnet-ordered campaign, Round 6 (`cForged`) replaces **BOTH**:
   - `cWdr.accounts[layoutWdr.marker_index]` with the **current post-payout 208-byte occupied
     marker** from `step4.2` (defeating Audit B11 Probe D2 — no stale pre-payout marker!), AND
   - `cWdr.accounts[layoutWdr.proof_index]` with the uploaded 56,503-byte forged proof buffer from
     Round 3 (`step3.2`) carrying `forgedProof55815`.
   Proves that `cForged`:
   - carries the current post-payout 208-byte marker at `layoutWdr.marker_index` and the uploaded
     forged proof buffer at `layoutWdr.proof_index`,
   - passes `load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsWdr)`,
   - carries `forgedProof55815` (passing `parse_packed_shape` and `canonical_scan`, rejected by
     `verify_unobserved (dig H)` via protocol-consistency rejection at sumcheck round 0),
   - rejects under `oracleSpec dc lc H` for ALL oracles `H`, AND
   - **rejects under `processTraceAt7S solanaSpec`** for ALL environments `env` (`∀ env log,
     processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] ≠ .ok (.Ok (), log)`).

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

noncomputable section

namespace AspisE2E.ConditionalForgery

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisX2
open AspisRefine
open AspisRefine.Payment (DataCells LamportCells)
open AspisRefine.Pool.InvocationEnv7.PortS (processTraceAt7S)
open AspisRefine.Pool.Combined32 (Entry32)
open AspisRefine.Pool.Combined32.PortS (run32S)
open AspisE2E.NativeJoin
open AspisE2E.PortH
open AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1
open AspisE2E.PortH.CampaignTrace
open AspisE2E.PortH.ProposedRuntime (CpiReturnDataAttributionRow replyCell_of_cpiReturnDataAttributionRow)
open AspisE2E.ConditionalLayoutBridge
open AspisE2E.ValidWithdrawal (buildForgedCallWithMarker)
open AspisE2E.ConditionalDoubleSpend (occupied_208_marker_classify_rejects_past_len_guard)
open AspisE2E.WitnessV7Obstruction
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

private theorem prepareTrace32Reads_ok_implies_layout
    (H : Bytes → State) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan fp : Option pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize) (rt : Unit) (l1 : List (Entry32 Unit))
    (hp : outcome (sharedDigest H) (prepareTrace32Reads
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pool accounts inputs rent () []) = .ok ((.Ok (layout, ready, plan, fp, created), rt), l1)) :
    ∃ is_native,
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) := by
  unfold prepareTrace32Reads at hp
  rw [outcome_bind] at hp
  obtain ⟨⟨pAns, pAfter, pCalls⟩, hTerm, hTail⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hp
  simp only [outcome, Trace.lift, AspisV8R19.MemoizedProgramLaw.eval] at hTail
  have hAnsEq : pAns = .Ok (layout, ready, plan, fp, created) :=
    (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hTail)).1).1
  rw [hAnsEq] at hTerm
  obtain ⟨is_native, _, _, hNat, hLay, _, _⟩ :=
    prepareTerminal_ok_implies_layout_marker_classify (sharedDigest H)
      (AspisRefine.Pool.Logged28.logged AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
      pool accounts inputs rent ((), []) (pAfter, pCalls) layout ready plan fp created hTerm
  exact ⟨is_native, hNat, hLay⟩

private theorem stage2_finish_ok_implies_verify_unobserved
    (H : Bytes → State)
    (s : AspisRefine.Stage2.Statement) (pub : AspisRefine.Join.Public) (proof : Slice U8)
    (bytes : AspisRefine.Stage2.ResultBytes)
    (h : AspisRefine.Stage2.finish (dig H) s pub proof = .ok (.Ok bytes)) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (dig H) pub proof () = .ok (.Ok ()) := by
  unfold AspisRefine.Stage2.finish at h
  obtain ⟨r, hr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨w, hw, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨mapped, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hw
    have hwEq : w = .Err mapped := (Result.ok_injective hEq).symm
    subst hwEq
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_tc_eq, bind_ok, Result.ok.injEq, reduceCtorEq] at h
  | Ok u =>
    cases u
    exact hr

/-- From ANY successful `terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H) = true`
together with the adopted SDK borrow, deref, meta, and clone rows, extract the loaded terminal
inputs, spend layout, proof account at `layout.proof_index`, its 55,815-byte proof tail slice
`(cellBytes1 (dc proofAcc.data)).val.drop 688`, and the successful `verify_unobserved (dig H)`
execution on that exact proof slice. -/
theorem terminalCallSucceeded_extracts_proof_and_verify
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (c : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool c ((ShaCall.terminal c).run dc lc H) = true) :
    ∃ inputs is_native layout proofAcc pub proofSlice,
      AspisX2.pair_forest.load_terminal_inputs_v1 pool c.accounts c.data = .ok (.Ok inputs) ∧
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool c.accounts
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize c.accounts layout.proof_index = .ok proofAcc ∧
      (cellBytes1 (dc proofAcc.data)).val.length = 56503 ∧
      proofSlice.val = (cellBytes1 (dc proofAcc.data)).val.drop 688 ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (dig H) pub proofSlice () = .ok (.Ok ()) := by
  unfold terminalCallSucceeded at hSucc
  obtain ⟨hInst, hPool, hInit, hAns⟩ := of_decide_eq_true hSucc
  have hRun : ∃ out, (ShaCall.terminal c).run dc lc H = .ok ((.Ok (), (), ()), out) := by
    cases hOpt : AspisE2E.F16BoundCorollary.PortS.answer ((ShaCall.terminal c).run dc lc H) with
    | none => rw [hOpt] at hAns; cases hAns
    | some p =>
      rw [hOpt] at hAns
      rcases p with ⟨⟨res, rt, host⟩, out⟩
      cases res with
      | Err _ => cases hAns
      | Ok u =>
        cases u; cases rt; cases host
        exact ⟨out, (AspisE2E.F16BoundCorollary.PortS.answer_eq _ ((core.result.Result.Ok (), (), ()), out)).mp hOpt⟩
  obtain ⟨out, hRunEq⟩ := hRun
  change terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
      c.inst c.pool c.accounts c.data c.slot c.rent c.runtime c.host c.initial =
      .ok ((.Ok (), (), ()), out) at hRunEq
  rw [hInst, hPool, hInit] at hRunEq
  have trace : terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pool c.accounts c.data c.slot c.rent () () [] = .ok ((.Ok (), (), ()), out) := by
    cases c.runtime; cases c.host; exact hRunEq
  have raw := trace
  unfold terminalWithDigest at raw
  obtain ⟨loaded, hLoad, raw⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
  cases loaded with
  | Err err =>
    cases Result.ok_injective (show Result.ok ((.Err err, (), ()), ([] : List (Entry32 Unit))) =
      Result.ok ((core.result.Result.Ok (), (), ()), out) from raw)
  | Ok inputs =>
    obtain ⟨⟨⟨prep, rt⟩, l1⟩, hp, later⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ raw
    obtain ⟨⟨⟨status, rt', host⟩, l2⟩, hvp, final⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ later
    obtain ⟨prepared, checked, hp', hvp', _, _⟩ :=
      terminalWithDigest_loaded_returns dc lc H
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool c.accounts c.data inputs c.slot c.rent () () [] out _ hLoad trace
    have eqp := Result.ok_injective (hp'.symm.trans hp)
    subst prepared
    have eqv := Result.ok_injective (hvp'.symm.trans hvp)
    subst checked
    cases prep with
    | Err err =>
      change Result.ok ((core.result.Result.Err err, rt', host), l2) =
        Result.ok ((core.result.Result.Ok (), (), ()), out) at final
      cases Result.ok_injective final
    | Ok fields =>
      rcases fields with ⟨layout, ready, plan, fp, created⟩
      obtain ⟨is_native, hNat, hLay⟩ :=
        prepareTrace32Reads_ok_implies_layout H pool c.accounts inputs c.rent
          layout ready plan fp created rt l1 hp
      cases status with
      | Err err =>
        change AspisRefine.Pool.Combined32.plain32 (Result.ok (core.result.Result.Err err, rt', host)) l2 =
          Result.ok ((core.result.Result.Ok (), (), ()), out) at final
        simp only [AspisRefine.Pool.Combined32.plain32, Aeneas.Std.bind_ok] at final
        cases Result.ok_injective final
      | Ok verVal =>
        unfold verifyPrepared at hvp'
        dsimp only at hvp'
        obtain ⟨⟨⟨status', host'⟩, log'⟩, hVerTr, hRest⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hvp'
        have hStEq : status' = .Ok verVal := congrArg (fun x => x.1.1) (Result.ok_injective hRest)
        subst hStEq
        have hVerSim : pair_forest.verify_terminal_v1 (oracleSpec dc lc H).host
            pool c.accounts inputs layout c.slot () = .ok (.Ok verVal, host') := by
          obtain ⟨log30, hVer30, _⟩ := AspisRefine.Pool.Combined32.liftTrace30_inv _ l1 log' _ hVerTr
          have hs := AspisRefine.Pool.Combined30.PortS.verifyTrace_simulationS (sp := oracleSpec dc lc H) (R := Unit)
            pool c.accounts inputs layout c.slot () []
          unfold AspisRefine.Pool.Logged28.Projects at hs
          rw [hVer30, bind_ok] at hs
          exact hs.symm
        rw [oracleSpec_host] at hVerSim
        obtain ⟨master, checkpoint, lane, registry, verifier, proofAcc, verifierCheckpoint,
            authenticated, hProofInAccts, hHost⟩ :=
          verify_terminal_extracts_proof (oracleTerminalHost dc lc H)
            pool c.accounts inputs layout c.slot () host' verVal hVerSim
        dsimp only [oracleTerminalHost] at hHost
        obtain ⟨rPlan, _, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
        cases rPlan with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at hHost
        | Ok plan0 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hHost
          obtain ⟨⟨rInv, _⟩, hInv, hHost⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hHost
          have hInvEq : rInv = .Ok authenticated := congrArg Prod.fst (Result.ok_injective hHost)
          rw [hInvEq] at hInv
          obtain ⟨ix, cpiInfos, retProg, retBytes, hCpi0, hCall⟩ :=
            verifier_dispatch_cpi_proof0 metas clone (oracleVerifierRuntime dc lc H)
              plan0 proofAcc master checkpoint lane registry verifier verifierCheckpoint () () authenticated hInv
          unfold oracleVerifierRuntime at hCall
          obtain ⟨⟨owned, slot⟩, hOwnEntry, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
          obtain ⟨rStage, hStage, hCall⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hCall
          cases rStage with
          | Err _ =>
            simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hCall
          | Ok bytes =>
            obtain ⟨s, pub, proofSlice, hFin, hLen56503, hDrop688⟩ :=
              AspisE2E.PortH.G1.ProofLayout.forwardedProof_entry_success_tail
                dc lc cpiInfos proofAcc
                { program_id := ix.program_id, accounts := owned, data := ix.data.slice, current_slot := slot }
                cellBytes1 refBytes borrow deref hCpi0 hOwnEntry
                (AspisRefine.Stage2.finish (dig H)) bytes hStage
            have hVerUnobs := stage2_finish_ok_implies_verify_unobserved H s pub proofSlice bytes hFin
            exact ⟨inputs, is_native, layout, proofAcc, pub, proofSlice,
              hLoad, hNat, hLay, hProofInAccts, hLen56503, hDrop688, hVerUnobs⟩

/-- **B10-5 Proof-Only Forgery Rejection (protocol-consistency rejection)**: Given an accepting
withdrawal call `cWdr` at `H0`, replacing ONLY `cWdr.accounts[layoutWdr.proof_index]` with a
56,503-byte proof buffer whose tail `[688..56503]` equals `forgedProof55815` produces a real
`"ASQ8"` `TerminalCall Unit` (`cForged`) that passes `load_terminal_inputs_v1` (with `cWdr`'s exact
`inputsWdr`), carries `forgedProof55815` passing `parse_packed_shape`, `canonical_scan`, and
Variant::S2 tag `2#u8`, and fails `verify_unobserved (dig H)` at the round-0 sumcheck boundary check
(`0 + 0 ≠ 1`, an oracle-independent protocol-consistency rejection) for EVERY oracle `H`. -/
theorem forged_call_rejected_all_oracles
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (cWdr : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (forgedProofKey proofOwner : solana_pubkey.Pubkey)
    (forgedProofCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8)))
    (hForgedLen : (cellBytes1 (dc forgedProofCell)).val.length = 56503)
    (hForgedTail : (cellBytes1 (dc forgedProofCell)).val.drop 688 = forgedProof55815.val) :
    ∃ (inputsWdr : pair_forest.TerminalInputsV1)
      (layoutWdr : pair_forest.PairForestSpendLayoutV1)
      (proofAccWdr : solana_account_info.AccountInfo)
      (cForged : TerminalCall Unit),
      AspisX2.pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
      Slice.index_usize cWdr.accounts layoutWdr.proof_index = .ok proofAccWdr ∧
      cForged = { cWdr with
        accounts := setSliceAt cWdr.accounts layoutWdr.proof_index.val
          { proofAccWdr with key := forgedProofKey, owner := proofOwner, data := forgedProofCell } } ∧
      cForged.pool = pool ∧
      cForged.data = cWdr.data ∧
      AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsWdr) ∧
      forgedProof55815.val.length = 55815 ∧
      forgedProof55815.val[8]? = some 2#u8 ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
      AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) ∧
      (∀ (H : Bytes → State) (pub : AspisRefine.Join.Public),
        AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (dig H) pub forgedProof55815 () ≠ .ok (.Ok ())) ∧
      (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) := by
  obtain ⟨inputsWdr, is_nativeWdr, layoutWdr, proofAccWdr, _, _, hLoadWdr, hNatWdr, hLayWdr, hProofWdr, _, _, _⟩ :=
    terminalCallSucceeded_extracts_proof_and_verify dc lc H0 cellBytes1 refBytes borrow deref metas clone
      pool cWdr hSucc
  have hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK :=
    terminalCallSucceeded_implies_sevenAllocsOK D d ContractAny ContractReserve dc lc H0 pool cWdr hSucc
  obtain ⟨hParse, hScan⟩ := forgedProof55815_parse_and_scan ContractReserve hAlloc
  have hProofIdxGe10 : 10 ≤ layoutWdr.proof_index.val := by
    rcases spend_layout_proof_index_eq pool cWdr.accounts inputsWdr.lane inputsWdr.withdrawal
      inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr hLayWdr with ⟨_, h10⟩ | ⟨_, h11⟩
    · rw [h10]; decide
    · rw [h11]; decide
  have hProofLt : layoutWdr.proof_index.val < cWdr.accounts.val.length :=
    AspisE2E.PortH.G1.ProofLayout.spend_layout_proof_index pool cWdr.accounts inputsWdr.lane
      inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr hLayWdr
  let forgedProofAcc : solana_account_info.AccountInfo :=
    { proofAccWdr with key := forgedProofKey, owner := proofOwner, data := forgedProofCell }
  let cForged : TerminalCall Unit :=
    { cWdr with accounts := setSliceAt cWdr.accounts layoutWdr.proof_index.val forgedProofAcc }
  have hLoadForged : AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data =
      .ok (.Ok inputsWdr) := by
    rw [load_terminal_inputs_v1_congr pool cForged.accounts cWdr.accounts cWdr.data
      (setSliceAt_len cWdr.accounts _ _)
      (setSliceAt_index_ne cWdr.accounts _ 0#usize _ (by change layoutWdr.proof_index.val ≠ 0; omega))
      (setSliceAt_index_ne cWdr.accounts _ 1#usize _ (by change layoutWdr.proof_index.val ≠ 1; omega))
      (setSliceAt_index_ne cWdr.accounts _ 2#usize _ (by change layoutWdr.proof_index.val ≠ 2; omega))]
    exact hLoadWdr
  have hPoolEq : cWdr.pool = pool := by
    unfold terminalCallSucceeded at hSucc
    exact (of_decide_eq_true hSucc).2.1
  have hRejAll : ∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false := by
    intro H
    by_contra hNotF
    have hTrue : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = true := by
      cases hb : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) with
      | true => rfl
      | false => exact absurd hb hNotF
    obtain ⟨inputsF, is_nativeF, layoutF, proofAccF, pubF, proofSliceF,
        hLoadF, hNatF, hLayF, hProofF, _, hDropF, hVerF⟩ :=
      terminalCallSucceeded_extracts_proof_and_verify dc lc H cellBytes1 refBytes borrow deref metas clone
        pool cForged hTrue
    have hInpEq : inputsF = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoadF.symm.trans hLoadForged))
    subst inputsF
    have hNatEq : is_nativeF = is_nativeWdr :=
      Result.ok_injective (hNatF.symm.trans hNatWdr)
    subst is_nativeF
    have hIdx3 : Slice.index_usize cWdr.accounts 3#usize = Slice.index_usize cForged.accounts 3#usize :=
      (setSliceAt_index_ne cWdr.accounts layoutWdr.proof_index.val 3#usize forgedProofAcc
        (by change layoutWdr.proof_index.val ≠ 3; omega)).symm
    have hProofIdxEq : layoutF.proof_index = layoutWdr.proof_index :=
      spend_layout_proof_index_det pool cWdr.accounts cForged.accounts inputsWdr.lane
        inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr layoutF
        hLayWdr hLayF hIdx3
    rw [hProofIdxEq] at hProofF
    have hAtForged : Slice.index_usize cForged.accounts layoutWdr.proof_index = .ok forgedProofAcc :=
      setSliceAt_index_eq cWdr.accounts layoutWdr.proof_index forgedProofAcc hProofLt
    have hAccEq : proofAccF = forgedProofAcc := Result.ok_injective (hProofF.symm.trans hAtForged)
    subst hAccEq
    have hSliceVal : proofSliceF.val = forgedProof55815.val := by
      rw [hDropF]; exact hForgedTail
    have hSliceEq : proofSliceF = forgedProof55815 := (Slice.eq_iff _ _).mpr hSliceVal
    rw [hSliceEq] at hVerF
    exact forgedProof55815_verify_never_ok H pubF hVerF
  exact ⟨inputsWdr, layoutWdr, proofAccWdr, cForged,
    hLoadWdr, hProofWdr, rfl, hPoolEq, rfl, hLoadForged,
    forgedProof55815_len, forgedProof55815_tag, hParse, hScan,
    forgedProof55815_verify_never_ok, hRejAll⟩

/-- Proof-only `"ASQ8"` forgery call built from `cWdr` by replacing ONLY `cWdr.accounts[proofIdx]`
with the 56,503-byte forged proof account (for testing isolated verifier protocol-consistency
rejection with an unoccupied marker). For the Round-6 post-payout campaign call carrying the current
post-payout 208-byte marker state, see `buildForgedCallWithMarker` and
`forged_call_with_marker_rejected_all_oracles_at`. -/
def buildForgedCall
    (cWdr : TerminalCall Unit)
    (proofIdx : Usize)
    (proofAccWdr : solana_account_info.AccountInfo)
    (forgedProofKey proofOwner : solana_pubkey.Pubkey)
    (forgedProofCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8))) :
    TerminalCall Unit :=
  { cWdr with
    accounts := setSliceAt cWdr.accounts proofIdx.val
      { proofAccWdr with key := forgedProofKey, owner := proofOwner, data := forgedProofCell } }

/-- **Proof-Only Forgery Rejection at explicit layout (protocol-consistency rejection)**:
Given an accepting withdrawal `cWdr` at `H0` with extracted `(inputsWdr, is_nativeWdr, layoutWdr,
proofAccWdr)`, `cForged := buildForgedCall ...` loads the exact same `inputsWdr`, carries
`forgedProof55815` (55,815 B, Variant::S2 tag `2#u8`, passing `parse_packed_shape` and
`canonical_scan`), and fails `verify_unobserved (dig H)` at sumcheck round 0 (`0 + 0 ≠ 1`,
oracle-independent protocol-consistency rejection) for EVERY oracle `H`. -/
theorem forged_call_rejected_all_oracles_at
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (cWdr : TerminalCall Unit)
    (hSucc : terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (inputsWdr : pair_forest.TerminalInputsV1)
    (is_nativeWdr : Bool)
    (layoutWdr : pair_forest.PairForestSpendLayoutV1)
    (proofAccWdr : solana_account_info.AccountInfo)
    (hLoadWdr : AspisX2.pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr))
    (hNatWdr : AspisX2.vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr)
    (hLayWdr : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr))
    (hProofWdr : Slice.index_usize cWdr.accounts layoutWdr.proof_index = .ok proofAccWdr)
    (forgedProofKey proofOwner : solana_pubkey.Pubkey)
    (forgedProofCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8)))
    (hForgedLen : (cellBytes1 (dc forgedProofCell)).val.length = 56503)
    (hForgedTail : (cellBytes1 (dc forgedProofCell)).val.drop 688 = forgedProof55815.val) :
    let cForged := buildForgedCall cWdr layoutWdr.proof_index proofAccWdr forgedProofKey proofOwner forgedProofCell
    cForged.pool = pool ∧
    cForged.data = cWdr.data ∧
    AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsWdr) ∧
    forgedProof55815.val.length = 55815 ∧
    forgedProof55815.val[8]? = some 2#u8 ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) ∧
    (∀ (H : Bytes → State) (pub : AspisRefine.Join.Public),
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (dig H) pub forgedProof55815 () ≠ .ok (.Ok ())) ∧
    (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) := by
  intro cForged
  have hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK :=
    terminalCallSucceeded_implies_sevenAllocsOK D d ContractAny ContractReserve dc lc H0 pool cWdr hSucc
  obtain ⟨hParse, hScan⟩ := forgedProof55815_parse_and_scan ContractReserve hAlloc
  have hProofIdxGe10 : 10 ≤ layoutWdr.proof_index.val := by
    rcases spend_layout_proof_index_eq pool cWdr.accounts inputsWdr.lane inputsWdr.withdrawal
      inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr hLayWdr with ⟨_, h10⟩ | ⟨_, h11⟩
    · rw [h10]; decide
    · rw [h11]; decide
  have hProofLt : layoutWdr.proof_index.val < cWdr.accounts.val.length :=
    AspisE2E.PortH.G1.ProofLayout.spend_layout_proof_index pool cWdr.accounts inputsWdr.lane
      inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr hLayWdr
  let forgedProofAcc : solana_account_info.AccountInfo :=
    { proofAccWdr with key := forgedProofKey, owner := proofOwner, data := forgedProofCell }
  have hLoadForged : AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data =
      .ok (.Ok inputsWdr) := by
    dsimp only [cForged, buildForgedCall]
    rw [load_terminal_inputs_v1_congr pool _ cWdr.accounts cWdr.data
      (setSliceAt_len cWdr.accounts _ _)
      (setSliceAt_index_ne cWdr.accounts _ 0#usize _ (by change layoutWdr.proof_index.val ≠ 0; omega))
      (setSliceAt_index_ne cWdr.accounts _ 1#usize _ (by change layoutWdr.proof_index.val ≠ 1; omega))
      (setSliceAt_index_ne cWdr.accounts _ 2#usize _ (by change layoutWdr.proof_index.val ≠ 2; omega))]
    exact hLoadWdr
  have hPoolEq : cWdr.pool = pool := by
    unfold terminalCallSucceeded at hSucc
    exact (of_decide_eq_true hSucc).2.1
  have hRejAll : ∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false := by
    intro H
    by_contra hNotF
    have hTrue : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = true := by
      cases hb : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) with
      | true => rfl
      | false => exact absurd hb hNotF
    obtain ⟨inputsF, is_nativeF, layoutF, proofAccF, pubF, proofSliceF,
        hLoadF, hNatF, hLayF, hProofF, _, hDropF, hVerF⟩ :=
      terminalCallSucceeded_extracts_proof_and_verify dc lc H cellBytes1 refBytes borrow deref metas clone
        pool cForged hTrue
    have hInpEq : inputsF = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoadF.symm.trans hLoadForged))
    subst inputsF
    have hNatEq : is_nativeF = is_nativeWdr :=
      Result.ok_injective (hNatF.symm.trans hNatWdr)
    subst is_nativeF
    have hIdx3 : Slice.index_usize cWdr.accounts 3#usize = Slice.index_usize cForged.accounts 3#usize :=
      (setSliceAt_index_ne cWdr.accounts layoutWdr.proof_index.val 3#usize forgedProofAcc
        (by change layoutWdr.proof_index.val ≠ 3; omega)).symm
    have hProofIdxEq : layoutF.proof_index = layoutWdr.proof_index :=
      spend_layout_proof_index_det pool cWdr.accounts cForged.accounts inputsWdr.lane
        inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr layoutF
        hLayWdr hLayF hIdx3
    rw [hProofIdxEq] at hProofF
    have hAtForged : Slice.index_usize cForged.accounts layoutWdr.proof_index = .ok forgedProofAcc :=
      setSliceAt_index_eq cWdr.accounts layoutWdr.proof_index forgedProofAcc hProofLt
    have hAccEq : proofAccF = forgedProofAcc := Result.ok_injective (hProofF.symm.trans hAtForged)
    subst hAccEq
    have hSliceVal : proofSliceF.val = forgedProof55815.val := by
      rw [hDropF]; exact hForgedTail
    have hSliceEq : proofSliceF = forgedProof55815 := (Slice.eq_iff _ _).mpr hSliceVal
    rw [hSliceEq] at hVerF
    exact forgedProof55815_verify_never_ok H pubF hVerF
  exact ⟨hPoolEq, rfl, hLoadForged, forgedProof55815_len, forgedProof55815_tag,
    hParse, hScan, forgedProof55815_verify_never_ok, hRejAll⟩

/-- **Audit B11-2 Repair — Round-6 Forgery Call With Current Post-Payout 208-Byte Marker**:
Constructs `cForged := buildForgedCallWithMarker ...` replacing **BOTH**:
- `cWdr.accounts[layoutWdr.marker_index]` with the current post-payout 208-byte occupied marker
  `postMarkerAcc` from `postWdrState` (defeating Audit B11 Probe D2), AND
- `cWdr.accounts[layoutWdr.proof_index]` with the uploaded 56,503-byte forged proof buffer
  `forgedProofAcc` whose tail `[688..56503]` equals `forgedProof55815`.

Proves ALL of:
1. `cForged.accounts[layoutWdr.marker_index] = .ok postMarkerAcc` (current post-payout marker state)
   and `cForged.accounts[layoutWdr.proof_index] = .ok forgedProofAcc` (uploaded forged proof buffer),
2. `load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsWdr)`,
3. `forgedProof55815` (55,815 B, Variant::S2 tag `2#u8`) passes `parse_packed_shape` and
   `canonical_scan` and fails `verify_unobserved (dig H)` via protocol-consistency rejection at
   sumcheck round 0 (`p_0(0) + p_0(1) = 0 ≠ 1`),
4. `∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false`, AND
5. **`∀ env log, processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] ≠ .ok (.Ok (), log)`**
   (proved directly under `solanaSpec` because `cForged` carries the current post-payout 208-byte
   occupied marker). -/
theorem forged_call_with_marker_rejected_all_oracles_at
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (hCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (cellBytes1 ∘ dc))
    (hEqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (pool : solana_pubkey.Pubkey) (cWdr : TerminalCall Unit)
    (hMagicWdr : AspisE2E.PortH.CampaignTrace.hasTerminalMagic cWdr.data)
    (hSucc : terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (inputsWdr : pair_forest.TerminalInputsV1)
    (is_nativeWdr : Bool)
    (layoutWdr : pair_forest.PairForestSpendLayoutV1)
    (maWdr proofAccWdr : solana_account_info.AccountInfo)
    (hLoadWdr : AspisX2.pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr))
    (hNatWdr : AspisX2.vault.is_native_sol_identity_v1 inputsWdr.master.identity = .ok is_nativeWdr)
    (hLayWdr : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool cWdr.accounts
      inputsWdr.lane inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints = .ok (.Ok layoutWdr))
    (hM45 : layoutWdr.marker_index.val = 4 ∨ layoutWdr.marker_index.val = 5)
    (hMarkerLt : layoutWdr.marker_index.val < cWdr.accounts.val.length)
    (hMaWdr : Slice.index_usize cWdr.accounts layoutWdr.marker_index = .ok maWdr)
    (hMaEx : maWdr.executable = false)
    (hMaSg : maWdr.is_signer = false)
    (hMaWr : maWdr.is_writable = true)
    (hProofWdr : Slice.index_usize cWdr.accounts layoutWdr.proof_index = .ok proofAccWdr)
    (postWdrState : PhysicalAccountState)
    (postMarkerCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8)))
    (hPostOwner : (postWdrState maWdr.key).copied_owner = pool)
    (hPostLen : (postWdrState maWdr.key).copied_data.deref.val.length = 208)
    (hPostNz : AspisX2.history.page_bytes_are_zero (postWdrState maWdr.key).copied_data.deref = .ok false)
    (hPostCellEq : (cellBytes1 ∘ dc) postMarkerCell = (postWdrState maWdr.key).copied_data.deref)
    (forgedProofKey proofOwner : solana_pubkey.Pubkey)
    (forgedProofCell : AspisX2.alloc.rc.Rc (AspisX2.core.cell.RefCell (Slice U8)))
    (hForgedLen : (cellBytes1 (dc forgedProofCell)).val.length = 56503)
    (hForgedTail : (cellBytes1 (dc forgedProofCell)).val.drop 688 = forgedProof55815.val) :
    let postMarkerAcc : solana_account_info.AccountInfo :=
      { maWdr with owner := (postWdrState maWdr.key).copied_owner, data := postMarkerCell }
    let forgedProofAcc : solana_account_info.AccountInfo :=
      { proofAccWdr with key := forgedProofKey, owner := proofOwner, data := forgedProofCell }
    let cForged := buildForgedCallWithMarker cWdr layoutWdr.marker_index maWdr postWdrState postMarkerCell
      layoutWdr.proof_index proofAccWdr forgedProofKey proofOwner forgedProofCell
    cForged.pool = pool ∧
    cForged.data = cWdr.data ∧
    AspisE2E.PortH.CampaignTrace.hasTerminalMagic cForged.data ∧
    Slice.index_usize cForged.accounts layoutWdr.marker_index = .ok postMarkerAcc ∧
    Slice.index_usize cForged.accounts layoutWdr.proof_index = .ok forgedProofAcc ∧
    AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsWdr) ∧
    forgedProof55815.val.length = 55815 ∧
    forgedProof55815.val[8]? = some 2#u8 ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) ∧
    (∀ (H : Bytes → State) (pub : AspisRefine.Join.Public),
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        (dig H) pub forgedProof55815 () ≠ .ok (.Ok ())) ∧
    (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
    (∀ env log, processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] ≠ .ok (.Ok (), log)) := by
  intro postMarkerAcc forgedProofAcc cForged
  have hInstPoolInit : cWdr.inst = AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 ∧
      cWdr.pool = pool ∧ cWdr.initial = [] := by
    unfold terminalCallSucceeded at hSucc
    obtain ⟨h1, h2, h3, _⟩ := of_decide_eq_true hSucc
    exact ⟨h1, h2, h3⟩
  rcases hInstPoolInit with ⟨hInst, hPoolEq, hInit⟩
  have hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK :=
    terminalCallSucceeded_implies_sevenAllocsOK D d ContractAny ContractReserve dc lc H0 pool cWdr hSucc
  obtain ⟨hParse, hScan⟩ := forgedProof55815_parse_and_scan ContractReserve hAlloc
  have hMarkGe4 : 4 ≤ layoutWdr.marker_index.val := by rcases hM45 with h4 | h5 <;> omega
  have hMarkLe5 : layoutWdr.marker_index.val ≤ 5 := by rcases hM45 with h4 | h5 <;> omega
  have hProofIdxGe10 : 10 ≤ layoutWdr.proof_index.val := by
    rcases spend_layout_proof_index_eq pool cWdr.accounts inputsWdr.lane inputsWdr.withdrawal
      inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr hLayWdr with ⟨_, h10⟩ | ⟨_, h11⟩
    · rw [h10]; decide
    · rw [h11]; decide
  have hProofLt : layoutWdr.proof_index.val < cWdr.accounts.val.length :=
    AspisE2E.PortH.G1.ProofLayout.spend_layout_proof_index pool cWdr.accounts inputsWdr.lane
      inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr hLayWdr
  let accts1 := setSliceAt cWdr.accounts layoutWdr.marker_index.val postMarkerAcc
  have hLen1 : accts1.val.length = cWdr.accounts.val.length := setSliceAt_len _ _ _
  have hLenForged : cForged.accounts.val.length = cWdr.accounts.val.length := by
    change (setSliceAt accts1 layoutWdr.proof_index.val forgedProofAcc).val.length = _
    rw [setSliceAt_len, hLen1]
  have hIdxNe4 : ∀ (i : Usize), i.val < 4 →
      Slice.index_usize cForged.accounts i = Slice.index_usize cWdr.accounts i := by
    intro i hi
    change Slice.index_usize (setSliceAt accts1 layoutWdr.proof_index.val forgedProofAcc) i = _
    rw [setSliceAt_index_ne accts1 layoutWdr.proof_index.val i forgedProofAcc (by omega)]
    exact setSliceAt_index_ne cWdr.accounts layoutWdr.marker_index.val i postMarkerAcc (by omega)
  have hLoadForged : AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data =
      .ok (.Ok inputsWdr) := by
    change AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cWdr.data = .ok (.Ok inputsWdr)
    rw [load_terminal_inputs_v1_congr pool cForged.accounts cWdr.accounts cWdr.data
      hLenForged (hIdxNe4 0#usize (by decide)) (hIdxNe4 1#usize (by decide)) (hIdxNe4 2#usize (by decide))]
    exact hLoadWdr
  have hAtMarker : Slice.index_usize cForged.accounts layoutWdr.marker_index = .ok postMarkerAcc := by
    change Slice.index_usize (setSliceAt accts1 layoutWdr.proof_index.val forgedProofAcc) layoutWdr.marker_index = _
    rw [setSliceAt_index_ne accts1 layoutWdr.proof_index.val layoutWdr.marker_index forgedProofAcc (by omega)]
    exact setSliceAt_index_eq cWdr.accounts layoutWdr.marker_index postMarkerAcc hMarkerLt
  have hAtProof : Slice.index_usize cForged.accounts layoutWdr.proof_index = .ok forgedProofAcc := by
    change Slice.index_usize (setSliceAt accts1 layoutWdr.proof_index.val forgedProofAcc) layoutWdr.proof_index = _
    exact setSliceAt_index_eq accts1 layoutWdr.proof_index forgedProofAcc (by rw [hLen1]; exact hProofLt)
  have hPostLenCell : ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 := by
    change ((cellBytes1 ∘ dc) postMarkerCell).val.length = 208
    rw [hPostCellEq]; exact hPostLen
  have hPostNzCell : AspisX2.history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false := by
    change AspisX2.history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerCell) = .ok false
    rw [hPostCellEq]; exact hPostNz
  obtain ⟨hClsNever, _, _⟩ :=
    occupied_208_marker_classify_rejects_past_len_guard (cellBytes1 ∘ dc) hCarried hEqRow pool postMarkerAcc
      hMaEx hMaSg hMaWr hPostOwner hPostLenCell hPostNzCell
  have hNeverDigest : ∀ (d0 : Parts → Result DigestBytes)
      (sp : AspisE2E.PortH.TerminalSpec)
      (slot : U64) (rent : AspisX2.solana_rent.Rent) (rtOut hOut : Unit) (log : List (Entry32 Unit)),
      terminalWithDigest d0 sp
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool cForged.accounts cForged.data slot rent () () [] ≠
        .ok ((.Ok (), rtOut, hOut), log) := by
    intro d0 sp slot rent rtOut hOut log hOk
    obtain ⟨inputs', is_native', layout', ma', prep', hLoad', hNat', hLay', hMa', hCls'⟩ :=
      terminalWithDigest_ok_implies_inputs_layout_marker_classify d0 sp
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool cForged.accounts cForged.data slot rent () rtOut () hOut [] log hOk
    have hInEq : inputs' = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoadForged))
    subst inputs'
    have hNatEq : is_native' = is_nativeWdr := Result.ok_injective (hNat'.symm.trans hNatWdr)
    subst is_native'
    have hMarkIdxEq : layout'.marker_index = layoutWdr.marker_index :=
      spend_layout_marker_index_det pool cWdr.accounts cForged.accounts inputsWdr.lane
        inputsWdr.withdrawal inputsWdr.has_fee is_nativeWdr inputsWdr.hints layoutWdr layout'
        hLayWdr hLay' (hIdxNe4 3#usize (by decide)).symm
    rw [hMarkIdxEq] at hMa'
    have hMaEq : ma' = postMarkerAcc := Result.ok_injective (hMa'.symm.trans hAtMarker)
    subst ma'
    exact hClsNever prep' hCls'
  have hRejAll : ∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false := by
    intro H
    by_contra hNotF
    have hTrue : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = true := by
      cases hb : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) with
      | true => rfl
      | false => exact absurd hb hNotF
    unfold terminalCallSucceeded at hTrue
    obtain ⟨_, _, _, hAns⟩ := of_decide_eq_true hTrue
    have hRun : ∃ out, (ShaCall.terminal cForged).run dc lc H = .ok ((.Ok (), (), ()), out) := by
      cases hOpt : AspisE2E.F16BoundCorollary.PortS.answer ((ShaCall.terminal cForged).run dc lc H) with
      | none => rw [hOpt] at hAns; cases hAns
      | some p =>
        rw [hOpt] at hAns
        rcases p with ⟨⟨res, rt, host⟩, out⟩
        cases res with
        | Err _ => cases hAns
        | Ok u =>
          cases u; cases rt; cases host
          exact ⟨out, (AspisE2E.F16BoundCorollary.PortS.answer_eq _ ((core.result.Result.Ok (), (), ()), out)).mp hOpt⟩
    obtain ⟨log, hRunEq⟩ := hRun
    change terminalWithDigest (sharedDigest H) (oracleSpec dc lc H)
        cForged.inst cForged.pool cForged.accounts cForged.data cForged.slot cForged.rent cForged.runtime cForged.host cForged.initial =
        .ok ((.Ok (), (), ()), log) at hRunEq
    have hInstF : cForged.inst = AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 := hInst
    have hPoolF : cForged.pool = pool := hPoolEq
    have hInitF : cForged.initial = [] := hInit
    rw [hInstF, hPoolF, hInitF] at hRunEq
    have hRt : cForged.runtime = () := by cases cForged.runtime; rfl
    have hHo : cForged.host = () := by cases cForged.host; rfl
    rw [hRt, hHo] at hRunEq
    exact hNeverDigest (sharedDigest H) (oracleSpec dc lc H) cForged.slot cForged.rent () () log hRunEq
  have hRejSolana : ∀ env log,
      processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] ≠ .ok (.Ok (), log) := by
    intro env log hOk
    have hDisp := AspisE2E.CheckpointRoots.PortS.processTraceAt7_with_magicS (sp := solanaSpec)
      env pool cForged.accounts cForged.data log hOk
    cases hDisp with
    | init _ _ hM _ _ _ =>
      unfold AspisE2E.PortH.CampaignTrace.hasTerminalMagic at hMagicWdr
      change cWdr.data.val.take 4 = _ at hM
      rw [hMagicWdr] at hM; exact absurd hM (by decide)
    | checkpoint _ _ hM _ _ _ =>
      unfold AspisE2E.PortH.CampaignTrace.hasTerminalMagic at hMagicWdr
      change cWdr.data.val.take 4 = _ at hM
      rw [hMagicWdr] at hM; exact absurd hM (by decide)
    | deposit _ _ hM _ _ _ =>
      unfold AspisE2E.PortH.CampaignTrace.hasTerminalMagic at hMagicWdr
      change cWdr.data.val.take 4 = _ at hM
      rw [hMagicWdr] at hM; exact absurd hM (by decide)
    | terminal clock rent _ _ _ hRun32 =>
      unfold run32S at hRun32
      simp only [Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hRun32
      obtain ⟨⟨⟨ans, sOut, hOut⟩, log'⟩, hTerm, hTail⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun32
      have hTailEq := Result.ok_injective hTail
      have hAnsEq : ans = .Ok () := (Prod.mk.inj (Prod.mk.inj hTailEq).1).1
      have hTerm2 : terminalWithDigest sdkDigest solanaSpec
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          pool cForged.accounts cForged.data clock.slot rent () () [] = .ok ((.Ok (), sOut, hOut), log') :=
        (terminalWithDigest_sdk solanaSpec
          AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          pool cForged.accounts cForged.data clock.slot rent () () []).trans
          (hAnsEq ▸ hTerm)
      exact hNeverDigest sdkDigest solanaSpec clock.slot rent sOut hOut log' hTerm2
  exact ⟨hPoolEq, rfl, hMagicWdr, hAtMarker, hAtProof, hLoadForged,
    forgedProof55815_len, forgedProof55815_tag, hParse, hScan,
    forgedProof55815_verify_never_ok, hRejAll, hRejSolana⟩

/-! ## Audit B12-2: Fresh-Marker Forgery Reaching Verifier CPI (`oracleSpec` and `solanaSpec`) -/

private theorem prepareTrace32Reads_ok_implies_layout_and_classify_any
    (d : Parts → Result DigestBytes) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan fp : Option pair_forest.TerminalWithdrawalPlanV1)
    (created : Option Usize) (rt : Unit) (l1 : List (Entry32 Unit))
    (hp : outcome d (prepareTrace32Reads
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pool accounts inputs rent () []) = .ok ((.Ok (layout, ready, plan, fp, created), rt), l1)) :
    ∃ is_native ma prep,
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts
        inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      AspisX2.nullifier.classify_nullifier_marker_account_v1 pool ma = .ok (.Ok prep) := by
  unfold prepareTrace32Reads at hp
  rw [outcome_bind] at hp
  obtain ⟨⟨pAns, pAfter, pCalls⟩, hTerm, hTail⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hp
  simp only [outcome, Trace.lift, AspisV8R19.MemoizedProgramLaw.eval] at hTail
  have hAnsEq : pAns = .Ok (layout, ready, plan, fp, created) :=
    (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hTail)).1).1
  rw [hAnsEq] at hTerm
  obtain ⟨is_native, ma, prep, hNat, hLay, hMa, hCls⟩ :=
    prepareTerminal_ok_implies_layout_marker_classify d
      (AspisRefine.Pool.Logged28.logged AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1)
      pool accounts inputs rent ((), []) (pAfter, pCalls) layout ready plan fp created hTerm
  exact ⟨is_native, ma, prep, hNat, hLay, hMa, hCls⟩

private theorem stage2_finish_ok_implies_verify_unobserved_any
    (d : AspisX1.aspis_core.digest.Digest32 Unit)
    (s : AspisRefine.Stage2.Statement) (pub : AspisRefine.Join.Public) (proof : Slice U8)
    (bytes : AspisRefine.Stage2.ResultBytes)
    (h : AspisRefine.Stage2.finish d s pub proof = .ok (.Ok bytes)) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      d pub proof () = .ok (.Ok ()) := by
  unfold AspisRefine.Stage2.finish at h
  obtain ⟨r, hr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨w, hw, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨mapped, _, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hw
    have hwEq : w = .Err mapped := (Result.ok_injective hEq).symm
    subst hwEq
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_tc_eq, bind_ok, Result.ok.injEq, reduceCtorEq] at h
  | Ok u =>
    cases u
    exact hr

/-- **B12-2 Direct `processTraceAt7S solanaSpec` Rejection via Verifier CPI**:
For ANY terminal call `cForged` carrying `forgedProof55815` in the tail `[688..56503]` of its proof
account at `layoutF.proof_index`, EVEN WHEN ITS MARKER ACCOUNT IS FRESH AND UNOCCUPIED (so
preparation succeeds and execution reaches the verifier CPI), `processTraceAt7S solanaSpec` CANNOT
accept under the owner-adopted `CpiReturnDataAttributionRow dc lc` row.
Proof route: `processTraceAt7_with_magicS` → `terminalTrace32Reads_verifier_call` →
`verifyTrace32_proof_cut` (with `spyHost` identifying the logged verifier CPI's slot-0 account with
`forgedProofAcc`) → `dispatched_verifier_is_payment` → `replyCell_of_cpiReturnDataAttributionRow` →
`concrete_of_payment_reply_cell` → `Stage2.entry_emitted` → `forwardedProof_entry_success_tail` →
`forgedProof55815_verify_never_ok_solana` (round-0 sumcheck boundary `0 + 0 ≠ 1`). -/
theorem forged_call_solanaSpec_rejected
    (dc : DataCells) (lc : LamportCells)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey)
    (cForged : TerminalCall Unit)
    (hMagicF : AspisE2E.PortH.CampaignTrace.hasTerminalMagic cForged.data)
    (inputsF : pair_forest.TerminalInputsV1)
    (is_nativeF : Bool)
    (layoutF : pair_forest.PairForestSpendLayoutV1)
    (forgedProofAcc : solana_account_info.AccountInfo)
    (hLoadF : AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF))
    (hNatF : AspisX2.vault.is_native_sol_identity_v1 inputsF.master.identity = .ok is_nativeF)
    (hLayF : AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool cForged.accounts
      inputsF.lane inputsF.withdrawal inputsF.has_fee is_nativeF inputsF.hints = .ok (.Ok layoutF))
    (hProofF : Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc)
    (hForgedLen : (cellBytes1 (dc forgedProofAcc.data)).val.length = 56503)
    (hForgedTail : (cellBytes1 (dc forgedProofAcc.data)).val.drop 688 = forgedProof55815.val)
    (env : AspisRefine.Pool.InvocationEnv7.InvocationSyscalls7)
    (log : List (Entry32 AspisX2.processor.SolanaPoolCpiRuntimeV1))
    (hRun : processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log))
    (hAttr : OnReplies log (CpiReturnDataAttributionRow dc lc)) :
    False := by
  have hDisp := AspisE2E.CheckpointRoots.PortS.processTraceAt7_with_magicS (sp := solanaSpec)
    env pool cForged.accounts cForged.data log hRun
  cases hDisp with
  | init _ _ hM _ _ _ =>
    unfold AspisE2E.PortH.CampaignTrace.hasTerminalMagic at hMagicF
    rw [hMagicF] at hM; exact absurd hM (by decide)
  | checkpoint _ _ hM _ _ _ =>
    unfold AspisE2E.PortH.CampaignTrace.hasTerminalMagic at hMagicF
    rw [hMagicF] at hM; exact absurd hM (by decide)
  | deposit _ _ hM _ _ _ =>
    unfold AspisE2E.PortH.CampaignTrace.hasTerminalMagic at hMagicF
    rw [hMagicF] at hM; exact absurd hM (by decide)
  | terminal clock rent _ _ _ hRun32 =>
    unfold run32S at hRun32
    simp only [Bind.bind, StateT.bind, Pure.pure, StateT.pure] at hRun32
    obtain ⟨⟨⟨ans, sOut, hOut⟩, log'⟩, hTerm, hTail⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hRun32
    have hTailEq := Result.ok_injective hTail
    have hAnsEq : ans = .Ok () := (Prod.mk.inj (Prod.mk.inj hTailEq).1).1
    have hLogEq : log' = log := (Prod.mk.inj hTailEq).2
    subst log'
    rw [hAnsEq] at hTerm
    have hTermReads : outcome sdkDigest (terminalTrace32Reads solanaSpec
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool cForged.accounts cForged.data clock.slot rent () () []) =
        .ok ((.Ok (), sOut, hOut), log) :=
      (terminalTrace32Reads_outcome solanaSpec
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool cForged.accounts cForged.data clock.slot rent () () []).trans hTerm
    obtain ⟨inputs', layout', marker', plan', fee', created', rt1', verified', host1', preparedLog,
        ix, cpiInfos, retProg, retBytes, hLoad', hPrepEval', hVer32, hVrCall, _, hLogIdx, _⟩ :=
      terminalTrace32Reads_verifier_call metas
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool cForged.accounts cForged.data clock.slot rent () sOut () hOut [] log hTermReads
    have hInpEq : inputs' = inputsF :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoadF))
    subst inputs'
    have hPrepOut : outcome sdkDigest (prepareTrace32Reads
        AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        pool cForged.accounts inputsF rent () []) =
        .ok ((.Ok (layout', marker', plan', fee', created'), rt1'), preparedLog) :=
      congrArg Prod.snd hPrepEval'
    obtain ⟨is_native', _, _, hNat', hLay', _, _⟩ :=
      prepareTrace32Reads_ok_implies_layout_and_classify_any sdkDigest pool cForged.accounts inputsF
        rent layout' marker' plan' fee' created' rt1' preparedLog hPrepOut
    have hNatEq : is_native' = is_nativeF := Result.ok_injective (hNat'.symm.trans hNatF)
    subst is_native'
    have hLayEq : layout' = layoutF :=
      core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLayF))
    subst layout'
    -- Identify cpiInfos[0] = forgedProofAcc via verifyTrace32_proof_cut + spyHost
    obtain ⟨cut, hCarries, hExact⟩ :=
      AspisE2E.PortH.G1.ProofLayout.verifyTrace32_proof_cut solanaSpec clone pool cForged.accounts
        inputsF layoutF clock.slot () preparedLog forgedProofAcc hProofF
    have hCpi0 : Slice.index_usize cpiInfos 0#usize = .ok forgedProofAcc := by
      cases cut with
      | stop r =>
        have hStopLog : preparedLog ++ [.verifier (.invoke_for_return_data () () ix cpiInfos
            (.Ok (some (retProg, retBytes))))] = preparedLog :=
          verifyTrace32_cut_stop_log solanaSpec pool cForged.accounts inputsF layoutF clock.slot ()
            host1' preparedLog _ (.Ok verified') (fun host =>
              (hExact host).symm.trans ((hExact solanaSpec.vr).trans hVer32))
        have hLenEq := congrArg List.length hStopLog
        simp at hLenEq
      | call ix' cpiInfos' next =>
        let spyHost : VerifierHost := ⟨fun _ i a =>
          if i = ix' ∧ a = cpiInfos' then solanaSpec.vr.invoke_for_return_data_v1 () i a else Result.div⟩
        have hSpyRun : AspisRefine.Pool.Combined32.PortS.verifyTrace32S { solanaSpec with vr := spyHost }
            pool cForged.accounts inputsF layoutF clock.slot () preparedLog =
            .ok ((.Ok verified', host1'),
              preparedLog ++ [.verifier (.invoke_for_return_data () () ix cpiInfos
                (.Ok (some (retProg, retBytes))))]) := by
          have hSpyEq := hExact spyHost
          have hSolEq := hExact solanaSpec.vr
          dsimp only at hSpyEq hSolEq
          rw [← hSpyEq]
          have hCutEq : (VerifierCut.call ix' cpiInfos' next).run spyHost =
              (VerifierCut.call ix' cpiInfos' next).run solanaSpec.vr := by
            simp [VerifierCut.run, spyHost]
          rw [hCutEq, hSolEq]
          exact hVer32
        obtain ⟨ix2, cpiInfos2, prog2, bytes2, hSpyCall, hLog2, _⟩ :=
          verifyTrace32S_call (sp := { solanaSpec with vr := spyHost }) metas pool cForged.accounts
            inputsF layoutF clock.slot () host1' verified' preparedLog _ hSpyRun
        have hPairEq : ix2 = ix' ∧ cpiInfos2 = cpiInfos' := by
          by_contra hNe
          change (if ix2 = ix' ∧ cpiInfos2 = cpiInfos' then _ else Result.div) = _ at hSpyCall
          rw [ite_eq_right hNe] at hSpyCall
          have hM := congrArg Result.match hSpyCall
          cases hM
        have hEntryEq : AspisRefine.Pool.Combined30.VerifierRecord.invoke_for_return_data () () ix cpiInfos (.Ok (some (retProg, retBytes))) =
            AspisRefine.Pool.Combined30.VerifierRecord.invoke_for_return_data () () ix2 cpiInfos2 (.Ok (some (prog2, bytes2))) := by
          have hSing := List.append_cancel_left hLog2
          have hEl := List.cons.inj hSing
          exact Entry32.verifier.inj hEl.1
        cases hEntryEq
        rw [hPairEq.2]
        exact hCarries
    have hMemLog : Entry32.verifier (.invoke_for_return_data () () ix cpiInfos
        (.Ok (some (retProg, retBytes)))) ∈ log :=
      List.mem_of_getElem? hLogIdx
    have hPayMagic : PaymentMagic ix.data.slice :=
      AspisE2E.PortH.RuntimeNP.dispatched_verifier_is_payment metas env pool cForged.accounts cForged.data log hRun
        ix cpiInfos (.Ok (some (retProg, retBytes))) hMemLog
    have hRow := hAttr ix cpiInfos (some (retProg, retBytes)) hMemLog hVrCall
    have hConc := AspisE2E.PortH.RuntimeNP.concrete_of_payment_reply_cell hPayMagic
      (replyCell_of_cpiReturnDataAttributionRow hRow)
    obtain ⟨owned, slot, bytes, _, hOwnEntry, hStage2Owned, _⟩ := hConc
    rw [← AspisRefine.Stage2.entry_emitted] at hStage2Owned
    obtain ⟨s, pub, proofSlice, hFin, _, hDrop688⟩ :=
      AspisE2E.PortH.G1.ProofLayout.forwardedProof_entry_success_tail
        dc lc cpiInfos forgedProofAcc
        { program_id := ix.program_id, accounts := owned, data := ix.data.slice, current_slot := slot }
        cellBytes1 refBytes borrow deref hCpi0 hOwnEntry
        (AspisRefine.Stage2.finish AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32) bytes hStage2Owned
    have hVerUnobs := stage2_finish_ok_implies_verify_unobserved_any
      AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 s pub proofSlice bytes hFin
    have hSliceEq : proofSlice = forgedProof55815 := (Slice.eq_iff _ _).mpr (hDrop688.trans hForgedTail)
    rw [hSliceEq] at hVerUnobs
    exact forgedProof55815_verify_never_ok_solana pub hVerUnobs

/-- **Audit B12-2 Primary Theorem — Round-6 Fresh-Marker Forgery Reaching Verifier CPI**:
Given a concrete Round-6 `"ASQ8"` call `cForged` for a **FRESH** nullifier (`nF ≠ nWdr`) and an
**UNOCCUPIED** System-owned 0-byte marker account (`freshMarkerAcc.key ≠ maWdr.key`) that **PASSES**
`prepareTrace32Reads` at `H0` (hence passes `classify_nullifier_marker_account_v1` — NOT
`NullifierAlreadyConsumed`) and carries the uploaded 56,503-byte forged proof buffer (`forgedProof55815`)
at `layoutF.proof_index`, proves ALL of:
1. `cForged` passes `load_terminal_inputs_v1` with fresh nullifier `nF ≠ nWdr`,
2. `freshMarkerAcc` is distinct from `maWdr`, unoccupied System-owned 0-byte at `postWdrState`,
   and **PASSES** `classify_nullifier_marker_account_v1` (proving Round 6 reaches the verifier CPI!),
3. `forgedProof55815` (55,815 B, Variant::S2 tag `2#u8`) passes `parse_packed_shape` and
   `canonical_scan`, and fails `verify_unobserved d` for EVERY `Digest32` (`dig H` and `SolanaDigest`)
   at sumcheck round 0 (`p_0(0) + p_0(1) = 0 ≠ 1`, oracle-independent protocol-consistency rejection),
4. `∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false`, AND
5. `∀ env log, processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
   OnReplies log (CpiReturnDataAttributionRow dc lc) → False`. -/
theorem forged_call_fresh_marker_reaches_cpi_and_rejected
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool system : solana_pubkey.Pubkey)
    (cWdr cForged : TerminalCall Unit)
    (hSuccWdr : terminalCallSucceeded pool cWdr ((ShaCall.terminal cWdr).run dc lc H0) = true)
    (hPoolF : cForged.pool = pool)
    (hMagicF : AspisE2E.PortH.CampaignTrace.hasTerminalMagic cForged.data)
    (inputsF : pair_forest.TerminalInputsV1)
    (layoutF : pair_forest.PairForestSpendLayoutV1)
    (readyF : nullifier.PlannedPairForestNullifierMarkerV1)
    (planF fpF : Option pair_forest.TerminalWithdrawalPlanV1)
    (createdF : Option Usize) (rtF : Unit) (lF : List (Entry32 Unit))
    (nWdr nF : AspisSequenceInvariants.PoolSeq58V3.NullifierWords)
    (maWdr freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo)
    (postWdrState : PhysicalAccountState)
    (hLoadF : AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF))
    (hNullF : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputsF.request.public = .ok nF)
    (hNullFresh : nF ≠ nWdr)
    (hPrepF : outcome (sharedDigest H0) (prepareTrace32Reads
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pool cForged.accounts inputsF cForged.rent () []) =
      .ok ((.Ok (layoutF, readyF, planF, fpF, createdF), rtF), lF))
    (hMaF : Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc)
    (hFreshKeyNe : freshMarkerAcc.key ≠ maWdr.key)
    (hFreshOwner : (postWdrState freshMarkerAcc.key).copied_owner = system)
    (hFreshLen : (postWdrState freshMarkerAcc.key).copied_data.deref.val.length = 0)
    (hProofF : Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc)
    (hForgedLen : (cellBytes1 (dc forgedProofAcc.data)).val.length = 56503)
    (hForgedTail : (cellBytes1 (dc forgedProofAcc.data)).val.drop 688 = forgedProof55815.val) :
    cForged.pool = pool ∧
    AspisE2E.PortH.CampaignTrace.hasTerminalMagic cForged.data ∧
    AspisX2.pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
    (AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
      inputsF.request.public = .ok nF ∧ nF ≠ nWdr) ∧
    (Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
      freshMarkerAcc.key ≠ maWdr.key ∧
      (postWdrState freshMarkerAcc.key).copied_owner = system ∧
      (postWdrState freshMarkerAcc.key).copied_data.deref.val.length = 0 ∧
      ∃ prepF, AspisX2.nullifier.classify_nullifier_marker_account_v1 pool freshMarkerAcc = .ok (.Ok prepF)) ∧
    Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
    forgedProof55815.val.length = 55815 ∧
    forgedProof55815.val[8]? = some 2#u8 ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) ∧
    (∀ (dDig : AspisX1.aspis_core.digest.Digest32 Unit) (pub : AspisRefine.Join.Public),
      AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        dDig pub forgedProof55815 () ≠ .ok (.Ok ())) ∧
    (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
    (∀ env log,
      processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc) → False) := by
  have hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK :=
    terminalCallSucceeded_implies_sevenAllocsOK D d ContractAny ContractReserve dc lc H0 pool cWdr hSuccWdr
  obtain ⟨hParse, hScan⟩ := forgedProof55815_parse_and_scan ContractReserve hAlloc
  obtain ⟨is_native0, ma0, prepF, hNat0, hLay0, hMa0, hClsF⟩ :=
    prepareTrace32Reads_ok_implies_layout_and_classify_any (sharedDigest H0) pool cForged.accounts
      inputsF cForged.rent layoutF readyF planF fpF createdF rtF lF hPrepF
  have hMaEq : ma0 = freshMarkerAcc := Result.ok_injective (hMa0.symm.trans hMaF)
  subst ma0
  have hRejAll : ∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false := by
    intro H
    by_contra hNotF
    have hTrue : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = true := by
      cases hb : terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) with
      | true => rfl
      | false => exact absurd hb hNotF
    obtain ⟨inputs', is_native', layout', proofAcc', pub', proofSlice',
        hLoad', hNat', hLay', hProof', _, hDrop', hVer'⟩ :=
      terminalCallSucceeded_extracts_proof_and_verify dc lc H cellBytes1 refBytes borrow deref metas clone
        pool cForged hTrue
    have hInpEq : inputs' = inputsF :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoadF))
    subst inputs'
    have hNatEq : is_native' = is_native0 :=
      Result.ok_injective (hNat'.symm.trans hNat0)
    subst is_native'
    have hLayEq : layout' = layoutF :=
      core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLay0))
    subst layout'
    have hAccEq : proofAcc' = forgedProofAcc := Result.ok_injective (hProof'.symm.trans hProofF)
    subst proofAcc'
    have hSliceEq : proofSlice' = forgedProof55815 := (Slice.eq_iff _ _).mpr (hDrop'.trans hForgedTail)
    rw [hSliceEq] at hVer'
    exact forgedProof55815_verify_never_ok H pub' hVer'
  have hRejSolana : ∀ env log,
      processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
      OnReplies log (CpiReturnDataAttributionRow dc lc) → False :=
    fun env log hRun hAttr =>
      forged_call_solanaSpec_rejected dc lc cellBytes1 refBytes borrow deref metas clone pool cForged
        hMagicF inputsF is_native0 layoutF forgedProofAcc hLoadF hNat0 hLay0 hProofF
        hForgedLen hForgedTail env log hRun hAttr
  exact ⟨hPoolF, hMagicF, hLoadF, ⟨hNullF, hNullFresh⟩,
    ⟨hMaF, hFreshKeyNe, hFreshOwner, hFreshLen, prepF, hClsF⟩,
    hProofF, forgedProof55815_len, forgedProof55815_tag, hParse, hScan,
    forgedProof55815_verify_never_ok_any_digest, hRejAll, hRejSolana⟩

#print axioms terminalCallSucceeded_extracts_proof_and_verify
#print axioms forged_call_rejected_all_oracles
#print axioms forged_call_rejected_all_oracles_at
#print axioms forged_call_with_marker_rejected_all_oracles_at
#print axioms forged_call_solanaSpec_rejected
#print axioms forged_call_fresh_marker_reaches_cpi_and_rejected

end AspisE2E.ConditionalForgery
