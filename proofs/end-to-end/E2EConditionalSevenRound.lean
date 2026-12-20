import E2EConditionalDriverSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.TheoremB6ConditionalNonVacuity

open Classical
open scoped BigOperators
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open ProverAspis PVQM31
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.NativeSol AspisRefine.BorrowFix43
open AspisRefine.BorrowFix12 (Lane12)
open AspisRefine.State.Log5 AspisRefine.State.MarkerFold33.PortS
open AspisSequenceInvariants.PoolSeq4 AspisSequenceInvariants.PoolSeq4.PortS
open AspisSequenceInvariants.PoolSeq58V3 (NullifierWords)
open AspisR1 OraclePortStoredExperimentC4 SpendRelation AspisWideTower CompPoly
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustNV (nvData nvEmittedPub)
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
open AspisE2E.ForestBase (HasNonzeroByte)
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.Assembly.DS AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP
open AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4
open AspisE2E.PortH.L5
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime AspisE2E.PortH.NonVacuity
open AspisE2E.DriverReplay (project)
open AspisE2E.Bounded
open AspisE2E.Adopted20261219
open AspisE2E.TheoremA
open AspisE2E.TheoremB2Repair
open AspisE2E.TheoremB3 (toHonestProg toV8Prog callReceiptContext extractedPoolCalls)
open AspisE2E.TheoremB3.UnifiedAdversary (lookupShaHist)
open AspisE2E.TheoremB4
open AspisE2E.TheoremB5
open AspisE2E.TheoremB6
open AspisE2E.TheoremB6AbortCapped
open AspisE2E.TheoremB5.RealCompile
open AspisE2E.PoolExecWitness
open AspisE2E.TheoremA4WitnessV6
open AspisE2E.TheoremB5WitnessV6
open AspisE2E.PreGenesisWitnessV7
open AspisE2E.TheoremB6WitnessV7
open AspisE2E.PayoutWitnessV9
open AspisE2E.ValidWithdrawal
open AspisE2E.ConditionalLayoutBridge
open AspisE2E.ConditionalDoubleSpend
open AspisE2E.ConditionalForgery
open AspisE2E.TheoremA5ConditionalNonVacuity
  (devnetExecRunner_nonTerminal_after_indep postUploadStateCond postWdrStateCond
   derived208DblCallCond devnetExecRunner_sourceStartClean_cond)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (KDFRandomOracle realKDF)
open AspisE2E.F2Keyed
open AspisE2E.F2Fac (wordsOf typed erase mask)
open AspisE2E.F2Night (traceInputKey traceInputSalt)
open AspisE2E.F2Morning (traceMaskSalts PreparedWalletPlan)
open AspisE2E.F2Morning.Driver (OwnDriver)
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsHKDFKeyIndep epsSha256Prf idealKeyProduct pushLaw)
open AspisE2E.F2Average AspisE2E.F2Morning.Probe
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure PTOP.R2L.FixWrap
open PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.R2L.Inhab3 (StdRows3)
open PTOP.Satisfier (F E walletMu walletNu wallet_product)
open PTOP.AspisPrivacyCertificate50P (PC50)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRREnv AspisRROwnFree AspisRRIdxGame AspisRRIdxFinal
open AspisRRPage AspisRRFastDec AspisRRPageOut AspisRRPageOut2Call AspisRRPageOut3Call AspisRRPageOut3Final7

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal compiledRow
  compactProofVecOfPublication Finset.univ Fintype.card Finset.biUnion idxTableCarrier
  realModelEarlyGuard realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck
  MultiTable.provider MultiRpl.provider restoreView witnessPacket
  campaignEscapes Law.sigmaD AspisE2E.HKDFKeyIndep.uniformKeys idealKeyProduct pushLaw
  observeTheftPkProbeQAlg5 observeTheftCollisionStrategy5 observeCommonLaw
  realisticOwnQ9 realisticB6Work9 realisticB6T9 realisticB6QHkdf9

/-! ## 4. Shared 7-Round Core Proof for Theorems B5 & B6 -/

theorem b6_sevenRound_core_cond
    (std : StdRows3) (salt0 : Key)
    (dc : DataCells) (lc : LamportCells)
    (H0 : Bytes → State)
    (D : LiteralByteProtocol.Decoder) (d0 : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (rows : DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (req0 : ManySpend.Request)
    (rngCap : Nat → Nat)
    (hValid : ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let cDbl := derived208DblCallCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged hValid
    let sched := witnessSched6 std salt0
    let preSelect : WitnessI6 → Nat → ShaHistory → AspisV8R19.MemoizedProgramLaw.Program Bytes State (ShaCall Unit) :=
      fun _ s _ => match s with
        | 0 => .done (.terminal cInit)
        | 1 => .done (.terminal cDep)
        | 2 => .done (.terminal cCkpt)
        | _ => .done (uploadProofsCall infra)
    let preStep : WitnessI6 → Nat → (c : ShaCall Unit) → c.Answer → Nat := fun _ s _ _ => s + 1
    let ownDrv : List TypedPublic → Unit → Nat → Unit → AspisRR.Public → Unit →
        AspisE2E.F2Morning.Driver.Script Bytes State (Reply WireI) := fun _ _ _ _ _ _ => .done none
    let uadv : List TypedPublic → Unit → UnifiedAdversary4 Unit := fun _ _ => witnessUadvCond req0 cWdr cDbl cForged
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let base : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let program : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let select := fun (i : WitnessI6) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50) =>
      UnifiedAdversary4.select4 (sched i) (witnessSched6_pos std salt0 i) rngCap (aCap fullAttemptAvail5)
        (fun _ => true) (fun _ => ()) (base i) (program i) seeds rc
        (own (publicSchedule (sched i)) ()) system ()
        (UnifiedAdversary4.withPreHistory (preSelect i) (preStep i) 4 0 []
          (uadv (publicSchedule (sched i)) ()))
    let driver := fun (i : WitnessI6) (seeds : Fin 1 → Fin 8 → Seed32) (rc : Fin 1 → PC50) =>
      canonicalShaCampaign dc lc (select i seeds rc) UnifiedAdversary4.step4 (4 + 3) [] []
    let runner0 := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
    let runner : WitnessI6 → CampaignValidatorRunner pool := fun _ => runner0
    let rootEnv : WitnessI6 → (Bytes → State) → Execution21 → InvocationSyscalls7 :=
      fun _ _ => rootEnvOf6 (envOf H0)
    let deployState := s0_devnetDeploy ks infra
    let natives := [trackedVault ks.vault]
    let fullTs := fun i seeds rc H =>
      visibleTransactions (campaignTxLog pool (runner i) deployState) (eval H (driver i seeds rc)).2
    let Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- 1. `AgaveExecutesPoolEntrypointRow` proved across all 7 rounds and ALL oracles `H`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) ∧
    -- 2. `hNatInit` proved across ALL `i, seeds, rc, H` (from Conjunct 11 + gated Round-3 vault preservation):
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      let initSt := campaignFinalState pool (runner i) deployState
        (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take 4)
      NativeVaultShape pool (initSt nv.vaultKey) ∧ nv.rentMin ≤ (initSt nv.vaultKey).copied_lamports.val) ∧
    -- 3. Full 7-round devnet-ordered history at `H0`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc,
      ∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
        fullTs i seeds rc H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
        txInit.1.committed = true ∧
        (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] =
            .ok (.Ok (), logInit) ∧
          txInit.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee deployState ks.payer 5000) logInit) ∧
        txDep.1.committed = true ∧
        (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] =
            .ok (.Ok (), logDep) ∧
          2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
          txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txInit.1.after ks.payer 5000) logDep) ∧
        txCkpt.1.committed = true ∧
        (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] =
            .ok (.Ok (), logCkpt) ∧
          txCkpt.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txDep.1.after ks.payer 5000) logCkpt) ∧
        txUpload.1.committed = true ∧
        txUpload.1.after ks.vault = txCkpt.1.after ks.vault ∧
        (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
        (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
        txWdr.1.committed = true ∧
        (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wplan : vault.NativeWithdrawalTransferPlanV1),
          processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] =
            .ok (.Ok (), logWdr) ∧
          4 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧ verifierRecords logWdr ≠ [] ∧
          pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
          pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputsWdr.request.public = .ok nWdr ∧
          txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txUpload.1.after ks.payer 5000) logWdr ∧
          nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master
            (fullTs i seeds rc H0) ∧
          0 < wplan.amount.val ∧
          (txWdr.1.after ks.vault).copied_lamports.val + wplan.amount.val = (txUpload.1.after ks.vault).copied_lamports.val ∧
          (txWdr.1.after ks.vault).copied_lamports.val < (txUpload.1.after ks.vault).copied_lamports.val) ∧
        (∃ postMarkerAcc,
          postMarkerAcc.owner = pool ∧
          ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
          history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
          (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep)) ∧
          (∀ ref rel s decoded,
            solana_account_info.AccountInfo.try_borrow_data postMarkerAcc = .ok (.Ok ref, rel) →
            core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s →
            aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker s = .ok (.Ok decoded) →
            nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc =
              (do
                let pe ← core.convert.IntoFrom.into
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  error.PoolV1ProgramError.NullifierAlreadyConsumed
                ok (core.result.Result.Err pe)))) ∧
        (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
        (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
        txDbl.1.committed = false ∧
        (txDbl.1.after ks.vault).copied_lamports = (txWdr.1.after ks.vault).copied_lamports ∧
        hasTerminalMagic cForged.data ∧
        (∃ (inputsF : pair_forest.TerminalInputsV1) (nWdr nF : NullifierWords)
           (layoutF : pair_forest.PairForestSpendLayoutV1)
           (maWdr freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo),
          pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputsF.request.public = .ok nF ∧
          nF ≠ nWdr ∧
          Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
          freshMarkerAcc.key ≠ maWdr.key ∧
          (txWdr.1.after freshMarkerAcc.key).copied_owner = system ∧
          (txWdr.1.after freshMarkerAcc.key).copied_data.deref.val.length = 0 ∧
          (∃ prepF, nullifier.classify_nullifier_marker_account_v1 pool freshMarkerAcc = .ok (.Ok prepF)) ∧
          Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
          forgedProofAcc.key = infra.forgedProofKey) ∧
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
          OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
        txForged.1.committed = false ∧
        (txForged.1.after ks.vault).copied_lamports = (txDbl.1.after ks.vault).copied_lamports) := by
  intro ks cDbl sched preSelect preStep ownDrv uadv own base program
    select driver runner0 runner rootEnv deployState natives fullTs Phi_ideal
    hAdoptedTx hCopyVis
  have hInitPool := hValid.1
  have hInitMagic := hValid.2.1
  have hInitExec := hValid.2.2.2.1
  have hDepPool := hValid.2.2.2.2.1
  have hDepMagic := hValid.2.2.2.2.2.1
  have hDepExec := hValid.2.2.2.2.2.2.1
  have hCkptPool := hValid.2.2.2.2.2.2.2.1
  have hCkptMagic := hValid.2.2.2.2.2.2.2.2.1
  have hCkptExec := hValid.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hVaultShapeCkpt, hVaultRentCkpt, hProofOwnPre, hProofDataPre, hForgedOwnPre, hForgedDataPre⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.1
  have hWdrPool := hValid.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrMagic := hValid.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨mWdrAcc, hWdrIdx0, hWdrMaster⟩ := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrNative := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrExec := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrCommitH0 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Unpack Conjunct 18 (exact witnesses used by `derived208DblCallCond`; ZERO `ProgReadsBounded`)
  let h18 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inputsWdr0 := Classical.choose h18
  let h18_1 := Classical.choose_spec h18
  let is_nativeWdr0 := Classical.choose h18_1
  let h18_2 := Classical.choose_spec h18_1
  let layoutWdr0 := Classical.choose h18_2
  let h18_3 := Classical.choose_spec h18_2
  let maWdr0 := Classical.choose h18_3
  let h18_4 := Classical.choose_spec h18_3
  let postMarkerCell0 := Classical.choose h18_4
  obtain ⟨hLoadWdr0, hNatWdr0, hLayWdr0, hMaWdr0, hPostMarkerEntry0⟩ :=
    Classical.choose_spec h18_4
  -- Unpack Conjunct 19 (B12-2 fresh-nullifier / unoccupied-marker Round-6 `cForged`)
  obtain ⟨hForgedPool, hForgedMagic,
      inputsWdr1, nWdr1, is_nativeWdr1, layoutWdr1, maWdr1,
      inputsF0, nF0, is_nativeF0, layoutF0, freshMarkerAcc0, forgedProofAcc0,
      readyF0, wpF0, fpF0, crF0, rtF0, lF0,
      hLoadWdr1, hNullWdr1, hNatWdr1, hLayWdr1, hMaWdr1,
      hLoadF0, hNullF0, hNullFresh0, hNatF0, hLayF0, hMaF0,
      hFreshKeyNe0, hFreshOwn0, hFreshData0, hFreshCell0, hPrepF0,
      hProofF0, hForgedAccKey0, hForgedAccOwn0, hForgedProofEntry0⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, inputsE, is_nativeE, layoutE, maE,
      hLoadE, hNatE, hLayE, hM45_E, hLt_E, hMaE, hMaExE, hMaSgE, hMaWrE⟩ :=
    withdrawal_extracts_marker dc lc H0 pool cWdr hWdrCommitH0
  have hInpEq0 : inputsE = inputsWdr0 :=
    core.result.Result.Ok.inj (Result.ok_injective (hLoadE.symm.trans hLoadWdr0))
  subst inputsE
  have hNatEq0 : is_nativeE = is_nativeWdr0 := Result.ok_injective (hNatE.symm.trans hNatWdr0)
  subst is_nativeE
  have hLayEq0 : layoutE = layoutWdr0 :=
    core.result.Result.Ok.inj (Result.ok_injective (hLayE.symm.trans hLayWdr0))
  subst layoutE
  have hMaEq0 : maE = maWdr0 := Result.ok_injective (hMaE.symm.trans hMaWdr0)
  subst maE
  have hVis7 : ∀ i seeds rc H, ∃ own0 own1 own2 own3 own4 own5 own6,
      (eval H (driver i seeds rc)).2.map ShaFrame.visible =
      [ ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩,
        ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, own2⟩,
        ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, own3⟩,
        ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own4⟩,
        ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, own5⟩,
        ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, own6⟩ ] := fun i seeds rc H =>
    driver_sevenRoundCond_visible infra dc lc (sched i) (witnessSched6_pos std salt0 i) rngCap
      (aCap fullAttemptAvail5) (base i) (program i) seeds rc
      (own (publicSchedule (sched i)) ()) system req0 cInit cDep cCkpt cWdr cDbl cForged H
  -- Canonical H0 empty-own steps (matching `ValidWithdrawalExecutes` & `postWdrStateCond`)
  let step0C := stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1C := stepTx pool runner0 step0C.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2C := stepTx pool runner0 step1C.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3C := stepTx pool runner0 step2C.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
  -- Pick one index `i0 ∈ Phi_ideal.weights.map Prod.fst` to derive the 208-byte post-payout marker
  have hPhiNonempty : ∃ i0, i0 ∈ Phi_ideal.weights.map Prod.fst := by
    cases hW : Phi_ideal.weights with
    | nil => have hNorm := Phi_ideal.normalized; rw [hW] at hNorm; simp at hNorm
    | cons p _ => exact ⟨p.1, List.mem_cons_self⟩
  obtain ⟨i0, hi0⟩ := hPhiNonempty
  let seeds0 : Fin 1 → Fin 8 → Seed32 := fun _ _ => fun _ => 0
  let rc0 : Fin 1 → PC50 := fun _ => Classical.choice (show Nonempty PC50 from by
    have hL := (PublicCampaign.walletLaw walletMu walletNu wallet_product).normalized
    cases hW : (PublicCampaign.walletLaw walletMu walletNu wallet_product).weights with
    | nil => rw [hW] at hL; simp at hL
    | cons p _ => exact ⟨p.1⟩)
  obtain ⟨own0_0, own1_0, own2_0, own3_0, own4_0, own5_0, own6_0, hV0⟩ := hVis7 i0 seeds0 rc0 H0
  let step0_0 := stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, own0_0⟩
  let step1_0 := stepTx pool runner0 step0_0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, own1_0⟩
  let step2_0 := stepTx pool runner0 step1_0.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, own2_0⟩
  let step3_0 := stepTx pool runner0 step2_0.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, own3_0⟩
  let step4_0 := stepTx pool runner0 step3_0.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, own4_0⟩
  have hMem4_0 : step4_0.1 ∈ fullTs i0 seeds0 rc0 H0 := by
    have hSh : fullTs i0 seeds0 rc0 H0 = [step0_0.1, step1_0.1, step2_0.1, step3_0.1, step4_0.1,
      (stepTx pool runner0 step4_0.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H0, own5_0⟩).1,
      (stepTx pool runner0
        (stepTx pool runner0 step4_0.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H0, own5_0⟩).2
        ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H0, own6_0⟩).1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV0]; rfl
    rw [hSh]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hRootsWdr0 : step4_0.1.1.committed = true → ∀ r ∈ step4_0.1.1.instructions,
      AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i0 H0 r) r := by
    intro hCom
    have hAd := hAdoptedTx i0 hi0 seeds0 rc0 H0 _ hMem4_0
    unfold AdoptedTxRows at hAd
    rw [ite_eq_left hCom] at hAd
    exact hAd.2
  have hReadWdr0 : step4_0.1.1.committed = true → ∀ r ∈ step4_0.1.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i0 H0 r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log :=
    fun hCom r hr => hCopyVis i0 hi0 seeds0 rc0 H0 _ hMem4_0 hCom r hr
  obtain ⟨hPostOwn, _, hPostLen208, hPostNz, _⟩ :=
    txWdr_leaves_occupied_208_marker dc lc H0 cellBytes1 ks infra cellLamports rows (envOf H0) metasOf bodyOf
      step3_0.2 cWdr own4_0 hWdrPool hWdrMagic hWdrExec hWdrCommitH0
      inputsWdr0 is_nativeWdr0 layoutWdr0 maWdr0 hLoadWdr0 hNatWdr0 hLayWdr0 hMaWdr0
      hRootsWdr0 hReadWdr0
  have hSt0Eq : step0C.2 = step0_0.2 :=
    devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf deployState (.terminal cInit) _ [] own0_0
  have hSt1Eq : step1C.2 = step1_0.2 := by
    change (stepTx pool runner0 step0C.2 _).2 = _
    rw [hSt0Eq]
    exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step0_0.2 (.terminal cDep) _ [] own1_0
  have hSt2Eq : step2C.2 = step2_0.2 := by
    change (stepTx pool runner0 step1C.2 _).2 = _
    rw [hSt1Eq]
    exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step1_0.2 (.terminal cCkpt) _ [] own2_0
  have hSt3Eq : step3C.2 = step3_0.2 := by
    change (stepTx pool runner0 step2C.2 _).2 = _
    rw [hSt2Eq]
    exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step2_0.2 (uploadProofsCall infra) _ [] own3_0
  have hPostStEq : postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr = step4_0.2 := by
    change (stepTx pool runner0 step3C.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩).2 = step4_0.2
    rw [hSt3Eq]
    exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step3_0.2 (.terminal cWdr) _ [] own4_0
  change (step4_0.2 maWdr0.key).copied_owner = pool at hPostOwn
  change (step4_0.2 maWdr0.key).copied_data.deref.val.length = 208 at hPostLen208
  change history.page_bytes_are_zero (step4_0.2 maWdr0.key).copied_data.deref = .ok false at hPostNz
  rw [← hPostStEq] at hPostOwn hPostLen208 hPostNz
  -- Derive Round-5 (`cDbl`) 208-byte occupied-marker double-spend rejection
  have hDblAll :=
    occupied_208_double_spend_from_withdrawal (cellBytes1 ∘ dc) rows.hBorrowCarried rows.eqRow
      dc lc H0 pool cWdr hWdrMagic hWdrCommitH0
      inputsWdr0 is_nativeWdr0 layoutWdr0 maWdr0 hLoadWdr0 hNatWdr0 hLayWdr0 hM45_E hLt_E hMaWdr0
      hMaExE hMaSgE hMaWrE
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      postMarkerCell0 hPostOwn hPostLen208 hPostNz hPostMarkerEntry0
  obtain ⟨_, hDblPool, _, _, hDblMagic, hLoadDbl0,
    hPMOwn, _, _, _, hPMLen208, hPMNz, hPMClsNever, _, hPMAlreadyConsumed,
    hDblNeverH, hDblNeverSolana⟩ := hDblAll
  -- Derive Round-3 (`uploadProofsCall`) gated forged proof buffer bytes (B12-5)
  obtain ⟨_, _, _, _, hUpForgedC⟩ :=
    devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step2C.2 ((uploadProofsCall infra).run dc lc H0) []
      ⟨hProofOwnPre, hProofDataPre⟩ ⟨hForgedOwnPre, hForgedDataPre⟩
  have hForgedCellLen : (cellBytes1 (dc forgedProofAcc0.data)).val.length = 56503 := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.length = 56503
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner0 step2C.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.length = 56503
    rw [hUpForgedC]
    simpa [alloc.vec.Vec.deref] using infra.hForgedProofLen
  have hForgedCellTail : (cellBytes1 (dc forgedProofAcc0.data)).val.drop 688 = forgedProof55815.val := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.drop 688 = forgedProof55815.val
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner0 step2C.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.drop 688 = forgedProof55815.val
    rw [hUpForgedC]
    exact infra.hForgedProofTail
  have hFreshLen0 : (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr freshMarkerAcc0.key).copied_data.deref.val.length = 0 := by
    change ((stepTx pool runner0 step3C.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩).2
      freshMarkerAcc0.key).copied_data.deref.val.length = 0
    rw [hFreshData0]; rfl
  -- Derive Round-6 (`cForged`) B12-2 fresh-marker CPI-reaching rejection (`oracleSpec` & `solanaSpec`)
  obtain ⟨_, _, _, _, ⟨_, _, _, _, prepF0, hClsFreshF0⟩, _,
      hFLen55815, hFTag2, hFParse, hFScan, hFVerNeverAny, hForgedNeverH, hForgedNeverSolana⟩ :=
    forged_call_fresh_marker_reaches_cpi_and_rejected D d0 ContractAny ContractReserve dc lc H0
      cellBytes1 refBytes borrow deref rows.metas rows.clone pool system cWdr cForged hWdrCommitH0
      hForgedPool hForgedMagic inputsF0 layoutF0 readyF0 wpF0 fpF0 crF0 rtF0 lF0 nWdr1 nF0
      maWdr1 freshMarkerAcc0 forgedProofAcc0
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      hLoadF0 hNullF0 hNullFresh0 hPrepF0 hMaF0 hFreshKeyNe0 hFreshOwn0 hFreshLen0
      hProofF0 hForgedCellLen hForgedCellTail
  -- 1. `AgaveExecutesPoolEntrypointRow` proved across ALL 7 rounds and ALL oracles `H`!
  have hPoolExec : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r := by
    intro i _ seeds rc H tx htx hc r hr
    obtain ⟨own0, own1, own2, own3, own4, own5, own6, hV⟩ := hVis7 i seeds rc H
    let step0 := stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩
    let step1 := stepTx pool runner0 step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩
    let step2 := stepTx pool runner0 step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, own2⟩
    let step3 := stepTx pool runner0 step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, own3⟩
    let step4 := stepTx pool runner0 step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own4⟩
    let step5 := stepTx pool runner0 step4.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, own5⟩
    let step6 := stepTx pool runner0 step5.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, own6⟩
    have hShape : fullTs i seeds rc H = [step0.1, step1.1, step2.1, step3.1, step4.1, step5.1, step6.1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; rfl
    rw [hShape] at htx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htx
    rcases htx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact devnetExecRunner_agaveExec_nonTerminal infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        deployState cInit _ own0 (not_hasTerminalMagic_of_init cInit.data hInitMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step0.2 cDep _ own1 (not_hasTerminalMagic_of_deposit cDep.data hDepMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step1.2 cCkpt _ own2 (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic) hc r hr
    · exact devnetExecRunner_agaveExec_upload infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step2.2 _ own3 hc r hr
    · exact devnetExecRunner_agaveExec_terminal_of_solanaSpec infra
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
        step3.2 cWdr _ own4 hWdrExec hc r hr
    · have hDblF : step5.1.1.committed = false := by
        dsimp only [step5, stepTx]
        rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]
        exact hDblNeverH H
      exact absurd hc (by rw [hDblF]; decide)
    · have hForgedF : step6.1.1.committed = false := by
        dsimp only [step6, stepTx]
        rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]
        exact hForgedNeverH H
      exact absurd hc (by rw [hForgedF]; decide)
  -- 2. `hNatInit` proved across ALL `i, seeds, rc, H` directly from Conjunct 11 + Round-3 vault preservation
  --    (ZERO `hFeePayer` on pre-rounds needed — B11-5 repair!):
  have hNatInit : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      let initSt := campaignFinalState pool (runner i) deployState
        (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take 4)
      NativeVaultShape pool (initSt nv.vaultKey) ∧ nv.rentMin ≤ (initSt nv.vaultKey).copied_lamports.val := by
    intro i _ seeds rc nv hnv H
    simp only [natives, List.mem_singleton] at hnv; subst hnv
    obtain ⟨own0, own1, own2, own3, own4, own5, own6, hV⟩ := hVis7 i seeds rc H
    let ev0 : VisibleCall := ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩
    let ev1 : VisibleCall := ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩
    let ev2 : VisibleCall := ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, own2⟩
    let ev3 : VisibleCall := ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, own3⟩
    dsimp only; rw [hV]
    let step0 := stepTx pool runner0 deployState ev0
    let step1 := stepTx pool runner0 step0.2 ev1
    let step2 := stepTx pool runner0 step1.2 ev2
    let step3 := stepTx pool runner0 step2.2 ev3
    have hS0 : step0.2 = step0C.2 :=
      devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ _ own0 []
        (not_hasTerminalMagic_of_init cInit.data hInitMagic)
    have hS1 : step1.2 = step1C.2 := by
      change (stepTx pool runner0 step0.2 ev1).2 = _
      rw [hS0]
      exact devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step0C.2 cDep _ _ own1 []
        (not_hasTerminalMagic_of_deposit cDep.data hDepMagic)
    have hS2 : step2.2 = step2C.2 := by
      change (stepTx pool runner0 step1.2 ev2).2 = _
      rw [hS1]
      exact devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step1C.2 cCkpt _ _ own2 []
        (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic)
    have hUpVaultH : step3.2 ks.vault = step2.2 ks.vault := by
      have hUp := devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step2.2 ((uploadProofsCall infra).run dc lc H) own3
        ⟨hS2 ▸ hProofOwnPre, hS2 ▸ hProofDataPre⟩ ⟨hS2 ▸ hForgedOwnPre, hS2 ▸ hForgedDataPre⟩
      exact hUp.2.2.1
    change NativeVaultShape pool (step3.2 ks.vault) ∧ 890880 ≤ (step3.2 ks.vault).copied_lamports.val
    rw [hUpVaultH, hS2]
    exact ⟨hVaultShapeCkpt, hVaultRentCkpt⟩
  -- 3. Concrete 7-round devnet-ordered history at `H0`:
  have hSevenRoundH0 : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc,
      ∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
        fullTs i seeds rc H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
        txInit.1.committed = true ∧
        (∃ logInit, processTraceAt7S solanaSpec (envOf H0 cInit.data) pool cInit.accounts cInit.data [] =
            .ok (.Ok (), logInit) ∧
          txInit.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee deployState ks.payer 5000) logInit) ∧
        txDep.1.committed = true ∧
        (∃ logDep, processTraceAt7S solanaSpec (envOf H0 cDep.data) pool cDep.accounts cDep.data [] =
            .ok (.Ok (), logDep) ∧
          2 ≤ logDep.length ∧ (∀ e, logDep ≠ [e]) ∧
          txDep.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txInit.1.after ks.payer 5000) logDep) ∧
        txCkpt.1.committed = true ∧
        (∃ logCkpt, processTraceAt7S solanaSpec (envOf H0 cCkpt.data) pool cCkpt.accounts cCkpt.data [] =
            .ok (.Ok (), logCkpt) ∧
          txCkpt.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txDep.1.after ks.payer 5000) logCkpt) ∧
        txUpload.1.committed = true ∧
        txUpload.1.after ks.vault = txCkpt.1.after ks.vault ∧
        (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
        (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
        txWdr.1.committed = true ∧
        (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wplan : vault.NativeWithdrawalTransferPlanV1),
          processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] =
            .ok (.Ok (), logWdr) ∧
          4 ≤ logWdr.length ∧ (∀ e, logWdr ≠ [e]) ∧ verifierRecords logWdr ≠ [] ∧
          pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
          pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputsWdr.request.public = .ok nWdr ∧
          txWdr.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost
            (debitFee txUpload.1.after ks.payer 5000) logWdr ∧
          nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master
            (fullTs i seeds rc H0) ∧
          0 < wplan.amount.val ∧
          (txWdr.1.after ks.vault).copied_lamports.val + wplan.amount.val = (txUpload.1.after ks.vault).copied_lamports.val ∧
          (txWdr.1.after ks.vault).copied_lamports.val < (txUpload.1.after ks.vault).copied_lamports.val) ∧
        (∃ postMarkerAcc,
          postMarkerAcc.owner = pool ∧
          ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
          history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
          (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep)) ∧
          (∀ ref rel s decoded,
            solana_account_info.AccountInfo.try_borrow_data postMarkerAcc = .ok (.Ok ref, rel) →
            core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s →
            aspis_statement.pool_v1.nullifier_marker.decode_pool_v1_nullifier_marker s = .ok (.Ok decoded) →
            nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc =
              (do
                let pe ← core.convert.IntoFrom.into
                  solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError
                  error.PoolV1ProgramError.NullifierAlreadyConsumed
                ok (core.result.Result.Err pe)))) ∧
        (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
        (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
        txDbl.1.committed = false ∧
        (txDbl.1.after ks.vault).copied_lamports = (txWdr.1.after ks.vault).copied_lamports ∧
        hasTerminalMagic cForged.data ∧
        (∃ (inputsF : pair_forest.TerminalInputsV1) (nWdr nF : NullifierWords)
           (layoutF : pair_forest.PairForestSpendLayoutV1)
           (maWdr freshMarkerAcc forgedProofAcc : solana_account_info.AccountInfo),
          pair_forest.load_terminal_inputs_v1 pool cForged.accounts cForged.data = .ok (.Ok inputsF) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputsF.request.public = .ok nF ∧
          nF ≠ nWdr ∧
          Slice.index_usize cForged.accounts layoutF.marker_index = .ok freshMarkerAcc ∧
          freshMarkerAcc.key ≠ maWdr.key ∧
          (txWdr.1.after freshMarkerAcc.key).copied_owner = system ∧
          (txWdr.1.after freshMarkerAcc.key).copied_data.deref.val.length = 0 ∧
          (∃ prepF, nullifier.classify_nullifier_marker_account_v1 pool freshMarkerAcc = .ok (.Ok prepF)) ∧
          Slice.index_usize cForged.accounts layoutF.proof_index = .ok forgedProofAcc ∧
          forgedProofAcc.key = infra.forgedProofKey) ∧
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
          OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
        txForged.1.committed = false ∧
        (txForged.1.after ks.vault).copied_lamports = (txDbl.1.after ks.vault).copied_lamports := by
    intro i hi seeds rc
    obtain ⟨own0, own1, own2, own3, own4, own5, own6, hV⟩ := hVis7 i seeds rc H0
    let step0 := stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, own0⟩
    let step1 := stepTx pool runner0 step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, own1⟩
    let step2 := stepTx pool runner0 step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, own2⟩
    let step3 := stepTx pool runner0 step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, own3⟩
    let step4 := stepTx pool runner0 step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, own4⟩
    let step5 := stepTx pool runner0 step4.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H0, own5⟩
    let step6 := stepTx pool runner0 step5.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H0, own6⟩
    have hFullEq : fullTs i seeds rc H0 = [step0.1, step1.1, step2.1, step3.1, step4.1, step5.1, step6.1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; rfl
    have hMem4 : step4.1 ∈ fullTs i seeds rc H0 := by
      rw [hFullEq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hStep0EqC : step0.2 = step0C.2 :=
      devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf deployState (.terminal cInit) _ own0 []
    have hStep1EqC : step1.2 = step1C.2 := by
      change (stepTx pool runner0 step0.2 _).2 = _
      rw [hStep0EqC]
      exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step0C.2 (.terminal cDep) _ own1 []
    have hStep2EqC : step2.2 = step2C.2 := by
      change (stepTx pool runner0 step1.2 _).2 = _
      rw [hStep1EqC]
      exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step1C.2 (.terminal cCkpt) _ own2 []
    have hStep3EqC : step3.2 = step3C.2 := by
      change (stepTx pool runner0 step2.2 _).2 = _
      rw [hStep2EqC]
      exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step2C.2 (uploadProofsCall infra) _ own3 []
    have hStep4EqPost : step4.2 = postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr := by
      change (stepTx pool runner0 step3.2 _).2 = _
      rw [hStep3EqC]
      exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step3C.2 (.terminal cWdr) _ own4 []
    obtain ⟨hInitCom, logInit, _, hTrInit, _, _, _, _, hInitAfter⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ own0
        hInitPool hInitMagic hInitExec
    obtain ⟨hDepCom, logDep, _, hTrDep, hDepGe2, hDepNeSing, _, _, _, _, hDepAfter⟩ :=
      devnetExecRunner_dep_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step0.2 cDep _ own1
        hDepPool hDepMagic hDepExec
    obtain ⟨hCkptCom, logCkpt, _, hTrCkpt, _, _, _, _, hCkptAfter⟩ :=
      devnetExecRunner_ckpt_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step1.2 cCkpt _ own2
        hCkptPool hCkptMagic hCkptExec
    obtain ⟨hUpCom, _, hUpVault, hUpProof, hUpForged⟩ :=
      devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step2.2 ((uploadProofsCall infra).run dc lc H0) own3
        ⟨hStep2EqC ▸ hProofOwnPre, hStep2EqC ▸ hProofDataPre⟩
        ⟨hStep2EqC ▸ hForgedOwnPre, hStep2EqC ▸ hForgedDataPre⟩
    have hStep3After : step3.1.1.after = step3.2 := by
      have hNePool : infra.proofOwner ≠ pool := infra.hProofOwnNePool
      dsimp only [step3, stepTx, uploadProofsCall, uploadProofsIx]
      rw [ite_eq_right hNePool]
    have hUpVaultEq : step3.1.1.after ks.vault = step2.1.1.after ks.vault := by
      rw [hStep3After]; exact hUpVault
    have hUpProofData : (step3.1.1.after infra.proofKey).copied_data = infra.proofData := by
      rw [hStep3After]
      change ((stepTx ks.pool runner0 step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, own3⟩).2
        infra.proofKey).copied_data = infra.proofData
      rw [hUpProof]
    have hUpForgedData : (step3.1.1.after infra.forgedProofKey).copied_data = infra.forgedProofData := by
      rw [hStep3After]
      change ((stepTx ks.pool runner0 step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, own3⟩).2
        infra.forgedProofKey).copied_data = infra.forgedProofData
      rw [hUpForged]
    have hRootsWdr : step4.1.1.committed = true → ∀ r ∈ step4.1.1.instructions,
        AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports natives
          rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H0 r) r := by
      intro hCom
      have hAd := hAdoptedTx i hi seeds rc H0 _ hMem4
      unfold AdoptedTxRows at hAd
      rw [ite_eq_left hCom] at hAd
      exact hAd.2
    obtain ⟨hWdrCom, logWdr, _, inputsWdr, nWdr, wplan, hTrWdr, hWdrGe4, hWdrNeSing, hVerNe,
      hLoadWdr, hNullWdr, _, _, _, _, hWdrAfter, hSingle, hWplanPos, hDebitEq, hDebitLt⟩ :=
      devnetExecRunner_wdr_commits_at_H0_and_debits_vault dc lc H0 cellBytes1 ks cellLamports rows infra
        (envOf H0) metasOf bodyOf step3.2 cWdr own4 mWdrAcc hWdrPool hWdrMagic hWdrIdx0 hWdrMaster
        hWdrNative hWdrExec hWdrCommitH0 hRootsWdr
    have hInputsEq0 : inputsWdr0 = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoadWdr0.symm.trans hLoadWdr))
    rw [hInputsEq0] at hLoadDbl0
    have hNullMem : nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master
        (fullTs i seeds rc H0) := by
      rw [hFullEq]
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
      right; right; right; right; left
      unfold AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster
        AspisSequenceInvariants.Multi.committedNullifiersMulti at hSingle
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hSingle
      exact hSingle ▸ List.mem_cons_self
    have hWdrAfter' : step4.1.1.after = fold32 rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (debitFee step3.1.1.after ks.payer 5000) logWdr := by
      rw [hStep3After]; exact hWdrAfter
    have hDebitEq' : (step4.1.1.after ks.vault).copied_lamports.val + wplan.amount.val =
        (step3.1.1.after ks.vault).copied_lamports.val := by
      rw [hStep3After]; exact hDebitEq
    have hDebitLt' : (step4.1.1.after ks.vault).copied_lamports.val <
        (step3.1.1.after ks.vault).copied_lamports.val := by
      rw [hStep3After]; exact hDebitLt
    have hFreshOwnAfter : (step4.1.1.after freshMarkerAcc0.key).copied_owner = system := by
      change (step4.2 freshMarkerAcc0.key).copied_owner = system
      rw [hStep4EqPost]; exact hFreshOwn0
    have hFreshLenAfter : (step4.1.1.after freshMarkerAcc0.key).copied_data.deref.val.length = 0 := by
      change (step4.2 freshMarkerAcc0.key).copied_data.deref.val.length = 0
      rw [hStep4EqPost]; exact hFreshLen0
    have hDblCom : step5.1.1.committed = false := by
      dsimp only [step5, stepTx]
      rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]
      exact hDblNeverH H0
    have hDblVaultEq : (step5.1.1.after ks.vault).copied_lamports = (step4.1.1.after ks.vault).copied_lamports := by
      change (step5.1.1.after ks.vault).copied_lamports = (step4.2 ks.vault).copied_lamports
      unfold Transaction21.after
      rw [hDblCom]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step5, stepTx, runner0, devnetExecRunner, debitFee, FeeRollback43]
      rw [ite_eq_right ks.hPV.symm]
    have hForgedCom : step6.1.1.committed = false := by
      dsimp only [step6, stepTx]
      rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]
      exact hForgedNeverH H0
    have hForgedVaultEq : (step6.1.1.after ks.vault).copied_lamports = (step5.1.1.after ks.vault).copied_lamports := by
      change (step6.1.1.after ks.vault).copied_lamports = (step5.2 ks.vault).copied_lamports
      unfold Transaction21.after
      rw [hForgedCom]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step6, stepTx, runner0, devnetExecRunner, debitFee, FeeRollback43]
      rw [ite_eq_right ks.hPV.symm]
    exact ⟨step0.1, step1.1, step2.1, step3.1, step4.1, step5.1, step6.1, hFullEq,
      hInitCom, ⟨logInit, hTrInit, hInitAfter⟩,
      hDepCom, ⟨logDep, hTrDep, hDepGe2, hDepNeSing, hDepAfter⟩,
      hCkptCom, ⟨logCkpt, hTrCkpt, hCkptAfter⟩,
      hUpCom, hUpVaultEq, hUpProofData, hUpForgedData,
      hWdrCom, ⟨logWdr, inputsWdr, nWdr, wplan, hTrWdr, hWdrGe4, hWdrNeSing, hVerNe,
        hLoadWdr, hLoadDbl0, hNullWdr, hWdrAfter', hNullMem, hWplanPos, hDebitEq', hDebitLt'⟩,
      ⟨_, hPMOwn, hPMLen208, hPMNz, hPMClsNever, hPMAlreadyConsumed⟩,
      hDblNeverH, hDblNeverSolana, hDblCom, hDblVaultEq,
      hForgedMagic,
      ⟨inputsF0, nWdr1, nF0, layoutF0, maWdr1, freshMarkerAcc0, forgedProofAcc0,
        hLoadF0, hNullF0, hNullFresh0, hMaF0, hFreshKeyNe0, hFreshOwnAfter, hFreshLenAfter,
        ⟨prepF0, hClsFreshF0⟩, hProofF0, hForgedAccKey0⟩,
      hFLen55815, hFTag2, hFParse, hFScan, hFVerNeverAny, hForgedNeverH, hForgedNeverSolana,
      hForgedCom, hForgedVaultEq⟩
  exact ⟨hPoolExec, hNatInit, hSevenRoundH0⟩

end AspisE2E.TheoremB6ConditionalNonVacuity
