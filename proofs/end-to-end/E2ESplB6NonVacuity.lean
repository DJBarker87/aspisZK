import E2ESplTheoremB6
import E2ESplNonVacuity
import E2EConditionalDriverSupport

/-!
# E2ESplB6NonVacuity — Conditional Non-Vacuity for Theorem B6-SPL (SPL-F4)

Proves `nonvacuity_theoremB6_SPL_conditional`, instantiating `theoremB6_SPL_inMemory` /
`theoremB6_SPL_unified` on the concrete 7-round legacy SPL Token history from genesis
(`s0_devnetDeploy ks infra`) driven by the single named concrete-history hypothesis
`ValidSplWithdrawalExecutes` (Owner 18 Dec 2026 rule; zero completeness rows, zero
`ProgReadsBounded`, zero universal quantifiers over oracles/keys/states), together with:
- the owner-adopted runtime/prover/cryptographic rows of `theoremB6_SPL_inMemory`,
- the explicit non-adopted prover allocation premise `hAlloc : HonestProverAllocSucceeds`,
- `std : StdRows3` (for headline `hreturned : I3.CompileReturn32`), and
- the five **ADOPTED (owner, 20 Dec 2026)** SPL runtime rows (`SPL-R1`..`SPL-R5`).

Model-choice note (`Phi_real := Phi_ideal`): setting `Phi_real := Phi_ideal` in this conditional
non-vacuity example makes `HKDFKeyIndependence` hold at distance `|p - p| = 0`; this is an example
modeling choice, not a claim or proof about HKDF-SHA256.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.Spl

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
open AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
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
  (devnetExecRunner_nonTerminal_after_indep postWdrStateCond
   devnetExecRunner_sourceStartClean_cond)
open AspisE2E.TheoremB6ConditionalNonVacuity
  (witnessUadvCond witnessUadvCondOf_ownCampBounded6 witnessUadvCondOf_within6
   driver_sevenRoundCond_visible uploadSeedLaw_H0_pos unifiedSeedMass_H0_pos)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2WitnessIdeal (KDFRandomOracle realKDF)
open AspisE2E.F2Keyed
open AspisE2E.F2Night (traceInputKey)
open AspisE2E.F2Morning (traceMaskSalts PreparedWalletPlan)
open AspisE2E.F2Morning.Driver (OwnDriver)
open AspisE2E.HKDFKeyIndep (HKDFKeyIndependence epsSha256Prf idealKeyProduct pushLaw)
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

/-! ## 1. Shared 7-Round SPL Core Lemma for Theorem B6-SPL -/

theorem b6_spl_sevenRound_core_cond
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
    (sv : SplVaultSpec)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (req0 : ManySpend.Request)
    (rngCap : Nat → Nat)
    (hValid : ValidSplWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 sv cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let cDbl := derived208DblCallSpl dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 sv cInit cDep cCkpt cWdr cForged hValid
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
    let spls := [sv]
    let fullTs := fun i seeds rc H =>
      visibleTransactions (campaignTxLog pool (runner i) deployState) (eval H (driver i seeds rc)).2
    let campTxs := fun i seeds rc H =>
      visibleTransactions (fun str => (campaignTxLog pool (runner i) deployState str).drop 4) (eval H (driver i seeds rc)).2
    let Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id
    -- Adopted 11/13 Dec 2026 Solana runtime rows (discharging SPL-R2(c) empty-data on `AS8I`):
    AspisE2E.PortH.L5.UnseededWritableRow →
    AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
    (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
    (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
    SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, NonPoolSplTokenCustodyRow pool token system r) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, RootPdaNonSignerRow pool token system r) →
    -- 1. `AgaveExecutesPoolEntrypointRow` proved across all 7 rounds and ALL oracles `H`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) ∧
    -- 2. `AS8I` pre-genesis witness across ALL `i, seeds, rc, sv', H`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ sv' ∈ spls, ∀ H,
      ∃ pre0 initTx mid0 ixInit infosInit sgInit bInit aInit okInit bodyInit masterAcc mintAcc vaultAcc aBump,
        (fullTs i seeds rc H).take 4 = pre0 ++ initTx :: mid0 ∧
        initTx.1.committed = true ∧
        initTx.1.instructions = [.call ixInit infosInit sgInit bInit aInit okInit bodyInit] ∧
        ixInit.program_id = pool ∧
        ixInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] ∧
        infosInit.val.length = 14 ∧
        Slice.index_usize infosInit 0#usize = .ok masterAcc ∧
        Slice.index_usize infosInit 9#usize = .ok mintAcc ∧
        Slice.index_usize infosInit 10#usize = .ok vaultAcc ∧
        mintAcc.key = sv'.mint ∧
        vaultAcc.key = sv'.vaultKey ∧
        sv'.initial = initTx.1.after sv'.vaultKey ∧
        vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (sv'.authority, aBump) ∧
        (initTx.1.before sv'.authority).copied_owner = system ∧
        sv'.authority ≠ system ∧
        (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv'.authority ≠ inc)) ∧
    -- 3. `SplVaultSpecValid` PROVED from `AS8I` genesis:
    SplVaultSpecValid pool token system sv ∧
    -- 4. `hSplInit` PROVED from `AS8I` across ALL `i, seeds, rc, H`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ sv' ∈ spls, ∀ H,
      SplVaultShape pool token system sv'
        (campaignFinalState pool (runner i) deployState
          (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take 4))) ∧
    -- 5. Full 7-round devnet-ordered SPL history at `H0`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc,
      ∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
        fullTs i seeds rc H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
        txInit.1.committed = true ∧
        SplVaultShape pool token system sv txInit.1.after ∧
        txDep.1.committed = true ∧
        splVaultAmount (txInit.1.after sv.vaultKey) < splVaultAmount (txDep.1.after sv.vaultKey) ∧
        txCkpt.1.committed = true ∧
        txUpload.1.committed = true ∧
        txUpload.1.after sv.vaultKey = txCkpt.1.after sv.vaultKey ∧
        (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
        (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
        txWdr.1.committed = true ∧
        (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wp : vault.LegacyWithdrawalTransferPlanV1),
          processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
          4 ≤ logWdr.length ∧ verifierRecords logWdr ≠ [] ∧
          pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
          pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputsWdr.request.public = .ok nWdr ∧
          nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master
            (fullTs i seeds rc H0) ∧
          SplVaultShape pool token system sv txWdr.1.after ∧
          0 < wp.amount.val ∧
          splVaultAmount (txWdr.1.after sv.vaultKey) < splVaultAmount (txUpload.1.after sv.vaultKey)) ∧
        (∃ postMarkerAcc,
          postMarkerAcc.owner = pool ∧
          ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
          history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
          (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep))) ∧
        (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
        (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
        txDbl.1.committed = false ∧
        splVaultAmount (txDbl.1.after sv.vaultKey) = splVaultAmount (txWdr.1.after sv.vaultKey) ∧
        (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
        (∀ env log,
          processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
          OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
        txForged.1.committed = false ∧
        splVaultAmount (txForged.1.after sv.vaultKey) = splVaultAmount (txDbl.1.after sv.vaultKey)) := by
  intro ks cDbl sched preSelect preStep ownDrv uadv own base program
    select driver runner0 runner rootEnv deployState spls fullTs campTxs Phi_ideal
    hUnseeded hCopyOA hDataEmpty hTransferPres
    hAdoptedTx hRetAttr hCopyVis hCopyTwoFull hTokOwner hSplCpi hNonPoolFull hNonSigFull
  have hSvKey := hValid.1
  obtain ⟨hInitLen14, hAuthDeploySys, hAuthNeSys, hAuthNeInc⟩ := hValid.2.1
  have hInitPool := hValid.2.2.1
  have hInitMagic := hValid.2.2.2.1
  obtain ⟨mInitAcc, mintInitAcc, vaultInitAcc, aBumpInit,
    hInitIdx0, hInitIdx9, hInitIdx10, hInitMaster, hInitMint, hInitVault, hInitAuthPda⟩ := hValid.2.2.2.2.1
  have hInitExec := hValid.2.2.2.2.2.1
  have hInitCopyBind := hValid.2.2.2.2.2.2.1
  have hDepPool := hValid.2.2.2.2.2.2.2.1
  have hDepMagic := hValid.2.2.2.2.2.2.2.2.1
  have hDepExec := hValid.2.2.2.2.2.2.2.2.2.1
  have hDepCredit := hValid.2.2.2.2.2.2.2.2.2.2.1
  have hCkptPool := hValid.2.2.2.2.2.2.2.2.2.2.2.1
  have hCkptMagic := hValid.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCkptExec := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hVaultPosCkpt, hProofOwnPre, hProofDataPre, hForgedOwnPre, hForgedDataPre⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrPool := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrMagic := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨mWdrAcc, hWdrIdx0, hWdrMaster⟩ := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrSpl := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrExec := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWdrCommitH0 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let h19 := hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let inputsWdr0 := Classical.choose h19
  let h19_1 := Classical.choose_spec h19
  let is_nativeWdr0 := Classical.choose h19_1
  let h19_2 := Classical.choose_spec h19_1
  let layoutWdr0 := Classical.choose h19_2
  let h19_3 := Classical.choose_spec h19_2
  let maWdr0 := Classical.choose h19_3
  let h19_4 := Classical.choose_spec h19_3
  let postMarkerCell0 := Classical.choose h19_4
  obtain ⟨hLoadWdr0, hNatWdr0, hLayWdr0, hMaWdr0, hPostMarkerEntry0⟩ := Classical.choose_spec h19_4
  obtain ⟨hForgedPool, hForgedMagic,
      inputsWdr1, nWdr1, is_nativeWdr1, layoutWdr1, maWdr1,
      inputsF0, nF0, is_nativeF0, layoutF0, freshMarkerAcc0, forgedProofAcc0,
      readyF0, wpF0, fpF0, crF0, rtF0, lF0,
      hLoadWdr1, hNullWdr1, hNatWdr1, hLayWdr1, hMaWdr1,
      hLoadF0, hNullF0, hNullFresh0, hNatF0, hLayF0, hMaF0,
      hFreshKeyNe0, hFreshOwn0, hFreshData0, hFreshCell0, hPrepF0,
      hProofF0, hForgedAccKey0, hForgedAccOwn0, hForgedProofEntry0⟩ :=
    hValid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, inputsE, is_nativeE, layoutE, maE,
      hLoadE, hNatE, hLayE, hM45_E, hLt_E, hMaE, hMaExE, hMaSgE, hMaWrE⟩ :=
    withdrawal_extracts_marker dc lc H0 pool cWdr hWdrCommitH0
  have hInpEq0 : inputsE = inputsWdr0 := core.result.Result.Ok.inj (Result.ok_injective (hLoadE.symm.trans hLoadWdr0))
  subst inputsE
  have hNatEq0 : is_nativeE = is_nativeWdr0 := Result.ok_injective (hNatE.symm.trans hNatWdr0)
  subst is_nativeE
  have hLayEq0 : layoutE = layoutWdr0 := core.result.Result.Ok.inj (Result.ok_injective (hLayE.symm.trans hLayWdr0))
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
  let step0C := stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, []⟩
  let step1C := stepTx pool runner0 step0C.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H0, []⟩
  let step2C := stepTx pool runner0 step1C.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H0, []⟩
  let step3C := stepTx pool runner0 step2C.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩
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
      AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i0 H0 r) r := by
    intro hCom; have hAd := hAdoptedTx i0 hi0 seeds0 rc0 H0 _ hMem4_0
    unfold AdoptedTxRows at hAd; rw [ite_eq_left hCom] at hAd; exact hAd.2
  have hReadWdr0 : step4_0.1.1.committed = true → ∀ r ∈ step4_0.1.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i0 H0 r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log :=
    fun hCom r hr => hCopyVis i0 hi0 seeds0 rc0 H0 _ hMem4_0 hCom r hr
  obtain ⟨hPostOwn, _, hPostLen208, hPostNz, _⟩ :=
    txWdr_leaves_occupied_208_marker_spl dc lc H0 cellBytes1 ks infra cellLamports rows (envOf H0) metasOf bodyOf
      step3_0.2 cWdr own4_0 hWdrPool hWdrMagic hWdrExec hWdrCommitH0
      inputsWdr0 is_nativeWdr0 layoutWdr0 maWdr0 hLoadWdr0 hNatWdr0 hLayWdr0 hMaWdr0
      hRootsWdr0 hReadWdr0
  have hSt0Eq : step0C.2 = step0_0.2 :=
    devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf deployState (.terminal cInit) _ [] own0_0
  have hSt1Eq : step1C.2 = step1_0.2 := by
    change (stepTx pool runner0 step0C.2 _).2 = _; rw [hSt0Eq]
    exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step0_0.2 (.terminal cDep) _ [] own1_0
  have hSt2Eq : step2C.2 = step2_0.2 := by
    change (stepTx pool runner0 step1C.2 _).2 = _; rw [hSt1Eq]
    exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step1_0.2 (.terminal cCkpt) _ [] own2_0
  have hSt3Eq : step3C.2 = step3_0.2 := by
    change (stepTx pool runner0 step2C.2 _).2 = _; rw [hSt2Eq]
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
  obtain ⟨_, hDblPool, _, _, hDblMagic, hLoadDbl0,
    hPMOwn, _, _, _, hPMLen208, hPMNz, hPMClsNever, _, _, hDblNeverH, hDblNeverSolana⟩ :=
    occupied_208_double_spend_from_withdrawal (cellBytes1 ∘ dc) rows.hBorrowCarried rows.eqRow
      dc lc H0 pool cWdr hWdrMagic hWdrCommitH0
      inputsWdr0 is_nativeWdr0 layoutWdr0 maWdr0 hLoadWdr0 hNatWdr0 hLayWdr0 hM45_E hLt_E hMaWdr0
      hMaExE hMaSgE hMaWrE
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      postMarkerCell0 hPostOwn hPostLen208 hPostNz hPostMarkerEntry0
  obtain ⟨_, _, _, _, hUpForgedC⟩ :=
    devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
      rows.lamportPost (envOf H0) metasOf bodyOf step2C.2 ((uploadProofsCall infra).run dc lc H0) []
      ⟨hProofOwnPre, hProofDataPre⟩ ⟨hForgedOwnPre, hForgedDataPre⟩
  have hForgedCellLen : (cellBytes1 (dc forgedProofAcc0.data)).val.length = 56503 := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.length = 56503
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner0 step2C.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.length = 56503
    rw [hUpForgedC]; simpa [alloc.vec.Vec.deref] using infra.hForgedProofLen
  have hForgedCellTail : (cellBytes1 (dc forgedProofAcc0.data)).val.drop 688 = forgedProof55815.val := by
    change ((cellBytes1 ∘ dc) forgedProofAcc0.data).val.drop 688 = forgedProof55815.val
    rw [hForgedProofEntry0]
    change ((stepTx ks.pool runner0 step2C.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H0, []⟩).2
      infra.forgedProofKey).copied_data.deref.val.drop 688 = forgedProof55815.val
    rw [hUpForgedC]; exact infra.hForgedProofTail
  have hFreshLen0 : (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr freshMarkerAcc0.key).copied_data.deref.val.length = 0 := by
    change ((stepTx pool runner0 step3C.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H0, []⟩).2
      freshMarkerAcc0.key).copied_data.deref.val.length = 0
    rw [hFreshData0]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hForgedNeverH, hForgedNeverSolana⟩ :=
    forged_call_fresh_marker_reaches_cpi_and_rejected D d0 ContractAny ContractReserve dc lc H0
      cellBytes1 refBytes borrow deref rows.metas rows.clone pool system cWdr cForged hWdrCommitH0
      hForgedPool hForgedMagic inputsF0 layoutF0 readyF0 wpF0 fpF0 crF0 rtF0 lF0 nWdr1 nF0
      maWdr1 freshMarkerAcc0 forgedProofAcc0
      (postWdrStateCond dc lc pool token system cellBytes1 cellLamports rows infra
        envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr)
      hLoadF0 hNullF0 hNullFresh0 hPrepF0 hMaF0 hFreshKeyNe0 hFreshOwn0 hFreshLen0
      hProofF0 hForgedCellLen hForgedCellTail
  -- 1. `AgaveExecutesPoolEntrypointRow` across ALL 7 rounds and ALL oracles `H`:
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
    · exact devnetExecRunner_agaveExec_nonTerminal infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ own0 (not_hasTerminalMagic_of_init cInit.data hInitMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step0.2 cDep _ own1 (not_hasTerminalMagic_of_deposit cDep.data hDepMagic) hc r hr
    · exact devnetExecRunner_agaveExec_nonTerminal infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step1.2 cCkpt _ own2 (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic) hc r hr
    · exact devnetExecRunner_agaveExec_upload infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step2.2 _ own3 hc r hr
    · exact devnetExecRunner_agaveExec_terminal_of_solanaSpec infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step3.2 cWdr _ own4 hWdrExec hc r hr
    · have hDblF : step5.1.1.committed = false := by
        dsimp only [step5, stepTx]; rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]; exact hDblNeverH H
      exact absurd hc (by rw [hDblF]; decide)
    · have hForgedF : step6.1.1.committed = false := by
        dsimp only [step6, stepTx]; rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]; exact hForgedNeverH H
      exact absurd hc (by rw [hForgedF]; decide)
  -- 2. `AS8I` pre-genesis witness across ALL `i, seeds, rc, sv', H`:
  have hDataTake4 : (vecOfSlice cInit.data).slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] := by
    rw [vecOfSlice_slice]; exact hInitMagic
  have hAs8iAt : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ sv' ∈ spls, ∀ H,
      ∃ pre0 initTx mid0 ixInit infosInit sgInit bInit aInit okInit bodyInit masterAcc mintAcc vaultAcc aBump,
        (fullTs i seeds rc H).take 4 = pre0 ++ initTx :: mid0 ∧
        initTx.1.committed = true ∧
        initTx.1.instructions = [.call ixInit infosInit sgInit bInit aInit okInit bodyInit] ∧
        ixInit.program_id = pool ∧
        ixInit.data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] ∧
        infosInit.val.length = 14 ∧
        Slice.index_usize infosInit 0#usize = .ok masterAcc ∧
        Slice.index_usize infosInit 9#usize = .ok mintAcc ∧
        Slice.index_usize infosInit 10#usize = .ok vaultAcc ∧
        mintAcc.key = sv'.mint ∧
        vaultAcc.key = sv'.vaultKey ∧
        sv'.initial = initTx.1.after sv'.vaultKey ∧
        vault.pool_v1_vault_authority_address pool masterAcc.key = .ok (sv'.authority, aBump) ∧
        (initTx.1.before sv'.authority).copied_owner = system ∧
        sv'.authority ≠ system ∧
        (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv'.authority ≠ inc) := by
    intro i _ seeds rc sv' hsv' H
    simp only [spls, List.mem_singleton] at hsv'; subst sv'
    obtain ⟨own0, own1, own2, own3, own4, own5, own6, hV⟩ := hVis7 i seeds rc H
    let step0 := stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩
    let step1 := stepTx pool runner0 step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩
    let step2 := stepTx pool runner0 step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, own2⟩
    let step3 := stepTx pool runner0 step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, own3⟩
    obtain ⟨hInitComH, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ own0 hInitPool hInitMagic hInitExec
    have hS0Eq : step0.2 = step0C.2 :=
      devnetExecRunner_nonTerminal_after_indep infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ _ own0 []
        (not_hasTerminalMagic_of_init cInit.data hInitMagic)
    have hTake4 : (fullTs i seeds rc H).take 4 = [] ++ step0.1 :: [step1.1, step2.1, step3.1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; rfl
    refine ⟨[], step0.1, [step1.1, step2.1, step3.1],
      { program_id := cInit.pool, accounts := metasOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
        data := vecOfSlice cInit.data },
      cInit.accounts, [ks.payer], debitFee deployState ks.payer 5000,
      runner0.postState deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩,
      step0.1.1.committed, (bodyOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩).toExec,
      mInitAcc, mintInitAcc, vaultInitAcc, aBumpInit,
      hTake4, hInitComH, rfl, hInitPool, hDataTake4, hInitLen14,
      hInitIdx0, hInitIdx9, hInitIdx10, hInitMint, hInitVault,
      by change sv.initial = step0.2 sv.vaultKey; rw [hS0Eq]; exact hInitCopyBind,
      hInitAuthPda, hAuthDeploySys, hAuthNeSys, hAuthNeInc⟩
  -- 3. Discharge `SplVaultSpecValid` and `SplVaultShape` at `step0C.2` from `AS8I` at `(i0, seeds0, rc0, H0)`:
  have hDischInit : SplVaultSpecValid pool token system sv ∧
      SplVaultShape pool token system sv step0C.2 := by
    obtain ⟨hInitCom0, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ own0_0 hInitPool hInitMagic hInitExec
    have hTake1 : (fullTs i0 seeds0 rc0 H0).take 1 = [] ++ step0_0.1 :: [] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV0]; rfl
    have hDisch1 := as8i_pre_genesis_discharges_vault_spec_and_shape dc lc cellBytes1
      (select i0 seeds0 rc0) UnifiedAdversary4.step4 1 6 []
      pool token system cellLamports rows deployState runner0 (rootEnv i0 H0) H0 sv
      hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
      (hAdoptedTx i0 hi0 seeds0 rc0 H0) (hPoolExec i0 hi0 seeds0 rc0 H0)
      (hRetAttr i0 hi0 seeds0 rc0 H0) (hCopyVis i0 hi0 seeds0 rc0 H0)
      (hCopyTwoFull i0 hi0 seeds0 rc0 H0) (hNonPoolFull i0 hi0 seeds0 rc0 H0) (hNonSigFull i0 hi0 seeds0 rc0 H0)
      ⟨[], step0_0.1, [],
       { program_id := cInit.pool, accounts := metasOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, own0_0⟩,
         data := vecOfSlice cInit.data },
       cInit.accounts, [ks.payer], debitFee deployState ks.payer 5000,
       runner0.postState deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, own0_0⟩,
       step0_0.1.1.committed, (bodyOf deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H0, own0_0⟩).toExec,
       mInitAcc, mintInitAcc, vaultInitAcc, aBumpInit,
       hTake1, hInitCom0, rfl, hInitPool, hDataTake4, hInitLen14,
       hInitIdx0, hInitIdx9, hInitIdx10, hInitMint, hInitVault,
       by change sv.initial = step0_0.2 sv.vaultKey; rw [← hSt0Eq]; exact hInitCopyBind,
       hInitAuthPda, hAuthDeploySys, hAuthNeSys, hAuthNeInc⟩
    have hInitStEq : campaignFinalState pool runner0 deployState
        (((eval H0 (driver i0 seeds0 rc0)).2.map ShaFrame.visible).take 1) = step0_0.2 := by
      rw [hV0]; rfl
    exact ⟨hDisch1.1, by rw [hSt0Eq, ← hInitStEq]; exact hDisch1.2⟩
  have hSvValid : SplVaultSpecValid pool token system sv := hDischInit.1
  have hInitShape : SplVaultShape pool token system sv step0C.2 := hDischInit.2
  -- 4. `hSplInit` PROVED from `AS8I` across ALL `i, seeds, rc, H`:
  have hSplInit : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ sv' ∈ spls, ∀ H,
      SplVaultShape pool token system sv'
        (campaignFinalState pool (runner i) deployState
          (((eval H (driver i seeds rc)).2.map ShaFrame.visible).take 4)) := fun i hi seeds rc sv' hsv' H =>
    (as8i_pre_genesis_discharges_vault_spec_and_shape dc lc cellBytes1
      (select i seeds rc) UnifiedAdversary4.step4 4 3 []
      pool token system cellLamports rows deployState (runner i) (rootEnv i H) H sv'
      hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
      (hAdoptedTx i hi seeds rc H) (hPoolExec i hi seeds rc H)
      (hRetAttr i hi seeds rc H) (hCopyVis i hi seeds rc H)
      (hCopyTwoFull i hi seeds rc H) (hNonPoolFull i hi seeds rc H) (hNonSigFull i hi seeds rc H)
      (hAs8iAt i hi seeds rc sv' hsv' H)).2
  -- 5. Concrete 7-round devnet-ordered SPL history at `H0`:
  have hSevenRoundH0 : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc,
      ∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
        fullTs i seeds rc H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
        txInit.1.committed = true ∧
        SplVaultShape pool token system sv txInit.1.after ∧
        txDep.1.committed = true ∧
        splVaultAmount (txInit.1.after sv.vaultKey) < splVaultAmount (txDep.1.after sv.vaultKey) ∧
        txCkpt.1.committed = true ∧
        txUpload.1.committed = true ∧
        txUpload.1.after sv.vaultKey = txCkpt.1.after sv.vaultKey ∧
        (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
        (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
        txWdr.1.committed = true ∧
        (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wp : vault.LegacyWithdrawalTransferPlanV1),
          processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
          4 ≤ logWdr.length ∧ verifierRecords logWdr ≠ [] ∧
          pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
          pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputsWdr.request.public = .ok nWdr ∧
          nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master
            (fullTs i seeds rc H0) ∧
          SplVaultShape pool token system sv txWdr.1.after ∧
          0 < wp.amount.val ∧
          splVaultAmount (txWdr.1.after sv.vaultKey) < splVaultAmount (txUpload.1.after sv.vaultKey)) ∧
        (∃ postMarkerAcc,
          postMarkerAcc.owner = pool ∧
          ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
          history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
          (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep))) ∧
        (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
        (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
        txDbl.1.committed = false ∧
        splVaultAmount (txDbl.1.after sv.vaultKey) = splVaultAmount (txWdr.1.after sv.vaultKey) ∧
        (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
        (∀ env log,
          processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
          OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
        txForged.1.committed = false ∧
        splVaultAmount (txForged.1.after sv.vaultKey) = splVaultAmount (txDbl.1.after sv.vaultKey) := by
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
    have hS0 : step0.2 = step0C.2 :=
      devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf deployState (.terminal cInit) _ own0 []
    have hS1 : step1.2 = step1C.2 := by
      change (stepTx pool runner0 step0.2 _).2 = _; rw [hS0]
      exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step0C.2 (.terminal cDep) _ own1 []
    have hS2 : step2.2 = step2C.2 := by
      change (stepTx pool runner0 step1.2 _).2 = _; rw [hS1]
      exact devnetExecRunner_stepTx_snd_indep_own infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step1C.2 (.terminal cCkpt) _ own2 []
    obtain ⟨hInitCom, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_init_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf deployState cInit _ own0 hInitPool hInitMagic hInitExec
    obtain ⟨hDepCom, _, _, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_dep_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step0.2 cDep _ own1 hDepPool hDepMagic hDepExec
    obtain ⟨hCkptCom, _, _, _, _, _, _, _, _⟩ :=
      devnetExecRunner_ckpt_commits infra rows.unsigned rows.signed rows.verifier
        rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf step1.2 cCkpt _ own2 hCkptPool hCkptMagic hCkptExec
    obtain ⟨hUpCom, hUpState, hUpVault, hUpProof, hUpForged⟩ :=
      devnetExecRunner_upload_post infra rows.unsigned rows.signed rows.verifier rows.writePost
        rows.lamportPost (envOf H0) metasOf bodyOf step2.2 ((uploadProofsCall infra).run dc lc H0) own3
        ⟨hS2 ▸ hProofOwnPre, hS2 ▸ hProofDataPre⟩ ⟨hS2 ▸ hForgedOwnPre, hS2 ▸ hForgedDataPre⟩
    have hStep3Shape : SplVaultShape pool token system sv step3.2 := by
      have hSt3Eq : campaignFinalState pool (runner i) deployState
          (((eval H0 (driver i seeds rc)).2.map ShaFrame.visible).take 4) = step3.2 := by
        rw [hV]; rfl
      rw [← hSt3Eq]
      exact hSplInit i hi seeds rc sv List.mem_cons_self H0
    have hMem4 : step4.1 ∈ fullTs i seeds rc H0 := by
      rw [hFullEq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hRootsWdr : step4.1.1.committed = true → ∀ r ∈ step4.1.1.instructions,
        AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports []
          rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H0 r) r := by
      intro hCom; have hAd := hAdoptedTx i hi seeds rc H0 _ hMem4
      unfold AdoptedTxRows at hAd; rw [ite_eq_left hCom] at hAd; exact hAd.2
    have hCopyTwoWdr : step4.1.1.committed = true → ∀ r ∈ step4.1.1.instructions,
        ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
        ∀ log, processTraceAt7S solanaSpec (rootEnv i H0 r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
          SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
            rows.writePost rows.lamportPost r.pre log :=
      fun hCom r hr => hCopyTwoFull i hi seeds rc H0 _ hMem4 hCom r hr
    obtain ⟨hWdrCom, logWdr, inputsWdr, nWdr, wp, hTrWdr, hWdrGe4, _, hVerNe,
      hLoadWdr, hNullWdr, _, hSingle, hWdrShapePost, hWpPos, hDebitLt⟩ :=
      devnetExecRunner_spl_wdr_commits_and_debits dc lc H0 cellBytes1 ks cellLamports rows hTokOwner hSplCpi infra
        (envOf H0) metasOf bodyOf step3.2 sv cWdr own4 mWdrAcc hSvKey hSvValid hStep3Shape
        hWdrPool hWdrMagic hWdrIdx0 hWdrMaster hWdrSpl hWdrExec hWdrCommitH0 hRootsWdr hCopyTwoWdr
    have hInputsEq : inputsWdr0 = inputsWdr :=
      core.result.Result.Ok.inj (Result.ok_injective (hLoadWdr0.symm.trans hLoadWdr))
    rw [hInputsEq] at hLoadDbl0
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
    have hDblCom : step5.1.1.committed = false := by
      dsimp only [step5, stepTx]; rw [ite_eq_left ⟨hDblPool, hDblMagic⟩]; exact hDblNeverH H0
    have hDblVaultEq : splVaultAmount (step5.1.1.after sv.vaultKey) = splVaultAmount (step4.1.1.after sv.vaultKey) := by
      change splVaultAmount (step5.1.1.after sv.vaultKey) = splVaultAmount (step4.2 sv.vaultKey)
      unfold Transaction21.after; rw [hDblCom]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step5, stepTx, runner0, devnetExecRunner, debitFee, FeeRollback43]
      rw [hSvKey, ite_eq_right ks.hPV.symm]
    have hForgedCom : step6.1.1.committed = false := by
      dsimp only [step6, stepTx]; rw [ite_eq_left ⟨hForgedPool, hForgedMagic⟩]; exact hForgedNeverH H0
    have hForgedVaultEq : splVaultAmount (step6.1.1.after sv.vaultKey) = splVaultAmount (step5.1.1.after sv.vaultKey) := by
      change splVaultAmount (step6.1.1.after sv.vaultKey) = splVaultAmount (step5.2 sv.vaultKey)
      unfold Transaction21.after; rw [hForgedCom]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [step6, stepTx, runner0, devnetExecRunner, debitFee, FeeRollback43]
      rw [hSvKey, ite_eq_right ks.hPV.symm]
    have hStep0After : step0.1.1.after = step0.2 := rfl
    have hStep1After : step1.1.1.after = step1.2 := rfl
    have hStep2After : step2.1.1.after = step2.2 := rfl
    have hStep3After : step3.1.1.after = step3.2 := by
      have hNePool : infra.proofOwner ≠ pool := infra.hProofOwnNePool
      dsimp only [step3, stepTx, uploadProofsCall, uploadProofsIx]; rw [ite_eq_right hNePool]
    have hUpVaultEq : step3.1.1.after sv.vaultKey = step2.1.1.after sv.vaultKey := by
      rw [hStep3After, hStep2After, hSvKey]; exact hUpVault
    exact ⟨step0.1, step1.1, step2.1, step3.1, step4.1, step5.1, step6.1,
      hFullEq, hInitCom, by rw [hStep0After, hS0]; exact hInitShape,
      hDepCom, by rw [hStep0After, hStep1After, hS0, hS1]; exact hDepCredit,
      hCkptCom, hUpCom, hUpVaultEq,
      by rw [hStep3After]; exact congrArg account_write.AccountCopyV1.copied_data hUpProof,
      by rw [hStep3After]; exact congrArg account_write.AccountCopyV1.copied_data hUpForged,
      hWdrCom, ⟨logWdr, inputsWdr, nWdr, wp, hTrWdr, hWdrGe4, hVerNe, hLoadWdr, hLoadDbl0, hNullWdr,
        hNullMem, hWdrShapePost, hWpPos, by rw [hStep3After]; exact hDebitLt⟩,
      ⟨_, hPMOwn, hPMLen208, hPMNz, hPMClsNever⟩,
      hDblNeverH, hDblNeverSolana, hDblCom, hDblVaultEq,
      hForgedNeverH, hForgedNeverSolana, hForgedCom, hForgedVaultEq⟩
  exact ⟨hPoolExec, hAs8iAt, hSvValid, hSplInit, hSevenRoundH0⟩

/-! ## 2. Conditional Non-Vacuity for `theoremB6_SPL_inMemory` (SPL-F4) -/

/-- **Conditional Non-Vacuity for `theoremB6_SPL_inMemory` (`nonvacuity_theoremB6_SPL_conditional`)**:
Instantiates `theoremB6_SPL_inMemory` directly on a concrete 7-round legacy SPL Token history from
genesis (`s0_devnetDeploy ks infra`) driven by the single named concrete-history hypothesis
`ValidSplWithdrawalExecutes` (Owner 18 Dec 2026; zero `ProgReadsBounded`, zero completeness rows,
zero universal quantifiers), together with the adopted runtime/prover/cryptographic rows,
`std : StdRows3`, explicit `hAlloc : HonestProverAllocSucceeds`, and the five ADOPTED
(owner, 20 Dec 2026) SPL runtime rows (`SPL-R1`..`SPL-R5`).

Model-choice note: instantiating `Phi_real := Phi_ideal` makes `HKDFKeyIndependence` hold at
distance `|p - p| = 0`; this is a modeling choice for this example, not a claim about HKDF-SHA256. -/
theorem nonvacuity_theoremB6_SPL_conditional
    (std : StdRows3) (salt0 salt1 : Key)
    (dc : DataCells) (lc : LamportCells)
    (H0 : Bytes → State)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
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
    (hBox8 : StdBoxArrayFromVec8Preserve Lane12)
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (padding : EntryContext)
    (sv : SplVaultSpec)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (req0 : ManySpend.Request)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (zRow : ZeroizingArray32Row)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc : HonestProverAllocSucceeds)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : WitnessI6 → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (rest : ∀ i : WitnessI6, MultiCampaign.Rest (MultiTable.protocols (compiledRows (witnessSched6 std salt0 i))))
    -- THE ONE NAMED CONDITIONAL HYPOTHESIS (Owner 18 Dec 2026; zero universal quantifiers):
    (hValid : ValidSplWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 sv cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let masterBytes := concreteMasterBytes
    let cDbl := derived208DblCallSpl dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 sv cInit cDep cCkpt cWdr cForged hValid
    let b : Budget := { work := realisticB6Work9, submissions := 7, calls := 1,
                        total := realisticB6Work9 + 8, total_eq := rfl }
    let sched := witnessSched6 std salt0
    let restH0 : ∀ i : WitnessI6, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))) :=
      fun i => { rest i with outside := H0 }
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
    let fullAdv0 : UnifiedAdversary4 Unit :=
      UnifiedAdversary4.withPreHistory (preSelect ((), fun _ => 0)) (preStep ((), fun _ => 0)) 4 0 []
        (witnessUadvCond req0 cWdr cDbl cForged)
    let fullDrvFn : List TypedPublic → Unit → OwnDriver Unit EntryContext Unit :=
      fun _ _ => toOwnDriver6 dc lc padding fullAdv0
    let rngCap := rngCapOf5 avail
    let own := fun xs a o c x w => (ownDrv xs a o c x w).sha realKDF
    let base : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let program : WitnessI6 → Fin 1 → State := fun _ _ => defaultState6
    let select := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      UnifiedAdversary4.select4 (sched i) (witnessSched6_pos std salt0 i) rngCap (aCap fullAttemptAvail5)
        (fun _ => true) (fun _ => ()) (base i) (program i) seeds rc
        (own (publicSchedule (sched i)) ()) system ()
        (UnifiedAdversary4.withPreHistory (preSelect i) (preStep i) 4 0 []
          (uadv (publicSchedule (sched i)) ()))
    let driver := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      canonicalShaCampaign dc lc (select i seeds rc) UnifiedAdversary4.step4 (4 + 3) [] []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := fun (i : WitnessI6) (seeds : Fin b.calls → Fin 8 → Seed32) (rc : Fin b.calls → PC50) =>
      replayAdversary (project (driver i seeds rc) contexts) padding
    let runner0 := devnetExecRunner infra rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost (envOf H0) metasOf bodyOf
    let runner : WitnessI6 → CampaignValidatorRunner pool := fun _ => runner0
    let rootEnv : WitnessI6 → (Bytes → State) → Execution21 → InvocationSyscalls7 :=
      fun _ _ => rootEnvOf6 (envOf H0)
    let deployState := s0_devnetDeploy ks infra
    let spls := [sv]
    let fullTs := fun i seeds rc H =>
      visibleTransactions (campaignTxLog pool (runner i) deployState) (eval H (driver i seeds rc)).2
    let campTxs := fun i seeds rc H =>
      visibleTransactions (fun str => (campaignTxLog pool (runner i) deployState str).drop 4) (eval H (driver i seeds rc)).2
    let after := fun i seeds rc H =>
      campaignFinalState pool (runner i) deployState ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let calls := fun i seeds rc H =>
      extractedPoolCalls pool ((eval H (driver i seeds rc)).2.map ShaFrame.visible)
    let protectedKeys := fun i => ((List.finRange 2).map (witnessKey6 i), protectedInputs (sched i) (witnessExtra6 salt1 i))
    let Q : Nat := b.work + honestCallShaCap * b.calls
    let Q_P_f1 : Nat := poseidonBudgetF1B5 realisticB6QPAdv9 realisticB6QPHon9 4 3
    let Q_P_theft : Nat := poseidonBudgetTheftB5 realisticB6QPAdv9 realisticB6QPHon9 2 2 b.submissions
    let serialize := payloadSerializer compactProofVecOfPublication
    let initial := emptyModelStore5 initHist
    let simInitial := emptyModelStore5 simInitHist
    let domCarrier : Finset Bytes :=
      Finset.univ.biUnion fun i : WitnessI6 =>
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
        let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
          walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (restH0 i)
          (own (publicSchedule (sched i)) ()) (pageOutBudget b)
          (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
            rngCap (aCap fullAttemptAvail5) (fun _ => true) (fun _ => ())
            ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) 0 ())
    let rcSupp : Finset (Fin 1 → PC50) :=
      ((tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) 1).weights.map Prod.fst).toFinset
    let domF1 : Finset Bytes :=
      Finset.univ.biUnion fun i : WitnessI6 =>
        Finset.univ.biUnion fun seeds : Fin 1 → Fin 8 → Seed32 =>
          rcSupp.biUnion fun rc =>
            domV D d0 (adv i seeds rc) 7
    let dom : Finset Bytes := domCarrier ∪ domF1
    let outside : Bytes → State := H0
    let lawPage := fun i : WitnessI6 =>
      uploadLawInd (MultiTable.protocols (compiledRows (sched i))) dom 1 (restH0 i) (base i) (program i)
    let lawSeed := fun i : WitnessI6 =>
      uploadSeedLaw (MultiTable.protocols (compiledRows (sched i))) dom 1 (restH0 i) (base i) (program i)
    let f1Strat : WitnessI6 × ((Fin 1 → Fin 8 → Seed32) × (Fin 1 → PC50) × CampaignSample) →
        Bounded.Queries NotePreimage :=
      fun z => f1CollisionStrategy D d0 ContractAny (adv z.1 z.2.1 z.2.2.1) 7 dc lc
        cellBytes1 refBytes borrow deref pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs z.1 z.2.1 z.2.2.1) 4 3 z.2.2.2
    let Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id
    -- Adopted headline runtime rows of `theoremB6_SPL_inMemory` (`natives := []`, zero `PreprocessFeePayerOwnerRow`):
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports []
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted 11/13 Dec 2026 Solana runtime rows (discharging SPL-R2(c) empty-data on `AS8I`):
    AspisE2E.PortH.L5.UnseededWritableRow →
    AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed →
    (∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink (cellBytes1 ∘ dc) ac) →
    (∀ st (log : List (AspisRefine.Pool.Combined30.Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log) →
    -- ADOPTED (owner, 20 Dec 2026) SPL-R1..R5:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyTwoCpiReadbackRow32 rows.execute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed →
    SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, NonPoolSplTokenCustodyRow pool token system r) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions, RootPdaNonSignerRow pool token system r) →
    -- Adopted cryptographic assumptions of `theoremB6_SPL_inMemory`:
    Bounded.CollisionBound
      (fun E => unifiedSeedMass 1 Phi_ideal lawSeed
        (fun i x coins => E (i, (x.1, x.2.1, x.2.2.oracle, coins))))
      NotePreimage.commit 3 (realisticB6QPAdv9 + realisticB6QPHon9 + 64 * (4 + 3) + 8000 * (4 + 3))
      (f1CollisionAllowance 4 3) f1Strat →
    (∀ s c' u,
      KDFRandomOracle (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s))
        (fun z => witnessKey6 z.1 u)
        (fun z => ((witnessView6 u z.1, ()), z.2))
        (observeTheftPkProbeQAlg5 Phi_ideal sched (witnessSaltsOf6 salt0) (witnessPlanOf6 std salt0)
          (fun _ : List (State × State) => ()) (fun _ => true) (fun _ => ()) []
          fullAttemptAvail5 rngCap initial simInitial D d0 x0
          AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 ownDrv fullDrvFn b (Nat.le_refl 1)
          dom outside s c' realisticB6QA9)) →
    (∀ s c',
      Bounded.CollisionBound
        (Law.sigmaD Phi_ideal (fun _ => observeCommonLaw Phi_ideal sched dom b s)).mass
        nullifierPair 2 (realisticB6QPAdv9 + realisticB6QPHon9 + 8000 * b.submissions)
        (theftCollisionAllowance 2 2 b.submissions)
        (observeTheftCollisionStrategy5 Phi_ideal sched (witnessSched6_pos std salt0) witnessKey6
          (witnessExtra6 salt1) (fun _ => ()) (fun _ : List (State × State) => ()) (fun _ => true)
          (fun _ => ()) [] contents_exact htz fullAttemptAvail5 rngCap initial simInitial cost charges
          exposed D d0 x0 AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 restH0 ownDrv fullDrvFn
          b dom outside
          (fun i _ => witnessSched6_distinct std salt0 i)
          (fun i _ => witnessSched6_returned std salt0 i)
          (fun i _ => witnessSched6_wt std salt0 i)
          (fun i _ => witnessSched6_et std salt0 i)
          (fun i _ => witnessSched6_mu std salt0 i)
          (fun i _ => witnessSched6_nu std salt0 i) s c')) →
    let inSupp := fun i : WitnessI6 => i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_ideal.weights.map Prod.fst
    let poolTheftWin := fun (i : WitnessI6)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i)))) =>
      if hi : inSupp i then
        let rows_i := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
        let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
          (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
          walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
        E2EPoolHonestNoteTheft5 (protectedKeys i) (calls i x.1 x.2.1 x.2.2.oracle)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows_i => sd.realCoins)
            (Fwallet (sched i) fb inMemoryPairKeyStore avail (failure i) true)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) ()) (0, ([] : List (State × State))) ()
            ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) x.2.2)
      else False
    let unifiedBadSpl7 := fun (i : WitnessI6)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3BadSpl D d0 ContractAny (adv i x.1 x.2.1) b.submissions dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) spls x.2.2.oracle coins ∨
      poolTheftWin i x
    let badMassSpl7 : ℚ := unifiedSeedMass b.calls Phi_ideal lawSeed unifiedBadSpl7
    -- Conclusions (including PROVED `SplVaultSpecValid` & `SplVaultShape` from `AS8I` genesis):
    PreInitClean pool masterBytes deployState ∧
    (deployState sv.vaultKey).copied_owner = ks.system ∧
    (deployState sv.vaultKey).copied_data.deref.val.length = 0 ∧
    SplVaultSpecValid pool token system sv ∧
    0 < campaignMass dom H0 (fun H _ => H = H0) ∧
    (∀ i, 0 < (lawSeed i).mass (fun x => x.2.2.oracle = H0)) ∧
    0 < unifiedSeedMass 1 Phi_ideal lawSeed (fun _ x _ => x.2.2.oracle = H0) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) ∧
    (∀ E, HKDFKeyIndependence (Law.sigmaD Phi_ideal lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf 2 realisticB6T9 realisticB6QHkdf9 E) ∧
    -- Concrete 7-round devnet-ordered SPL history at `H0`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc,
      ∃ txInit txDep txCkpt txUpload txWdr txDbl txForged,
        fullTs i seeds rc H0 = [txInit, txDep, txCkpt, txUpload, txWdr, txDbl, txForged] ∧
        txInit.1.committed = true ∧
        SplVaultShape pool token system sv txInit.1.after ∧
        txDep.1.committed = true ∧
        splVaultAmount (txInit.1.after sv.vaultKey) < splVaultAmount (txDep.1.after sv.vaultKey) ∧
        txCkpt.1.committed = true ∧
        txUpload.1.committed = true ∧
        txUpload.1.after sv.vaultKey = txCkpt.1.after sv.vaultKey ∧
        (txUpload.1.after infra.proofKey).copied_data = infra.proofData ∧
        (txUpload.1.after infra.forgedProofKey).copied_data = infra.forgedProofData ∧
        txWdr.1.committed = true ∧
        (∃ (logWdr : _) (inputsWdr : _) (nWdr : _) (wp : vault.LegacyWithdrawalTransferPlanV1),
          processTraceAt7S solanaSpec (envOf H0 cWdr.data) pool cWdr.accounts cWdr.data [] = .ok (.Ok (), logWdr) ∧
          4 ≤ logWdr.length ∧ verifierRecords logWdr ≠ [] ∧
          pair_forest.load_terminal_inputs_v1 pool cWdr.accounts cWdr.data = .ok (.Ok inputsWdr) ∧
          pair_forest.load_terminal_inputs_v1 pool cDbl.accounts cDbl.data = .ok (.Ok inputsWdr) ∧
          aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputsWdr.request.public = .ok nWdr ∧
          nWdr ∈ AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool ks.master
            (fullTs i seeds rc H0) ∧
          SplVaultShape pool token system sv txWdr.1.after ∧
          0 < wp.amount.val ∧
          splVaultAmount (txWdr.1.after sv.vaultKey) < splVaultAmount (txUpload.1.after sv.vaultKey)) ∧
        (∃ postMarkerAcc,
          postMarkerAcc.owner = pool ∧
          ((cellBytes1 ∘ dc) postMarkerAcc.data).val.length = 208 ∧
          history.page_bytes_are_zero ((cellBytes1 ∘ dc) postMarkerAcc.data) = .ok false ∧
          (∀ prep, nullifier.classify_nullifier_marker_account_v1 pool postMarkerAcc ≠ .ok (.Ok prep))) ∧
        (∀ H, terminalCallSucceeded pool cDbl ((ShaCall.terminal cDbl).run dc lc H) = false) ∧
        (∀ env log, processTraceAt7S solanaSpec env pool cDbl.accounts cDbl.data [] ≠ .ok (.Ok (), log)) ∧
        txDbl.1.committed = false ∧
        splVaultAmount (txDbl.1.after sv.vaultKey) = splVaultAmount (txWdr.1.after sv.vaultKey) ∧
        (∀ H, terminalCallSucceeded pool cForged ((ShaCall.terminal cForged).run dc lc H) = false) ∧
        (∀ env log,
          processTraceAt7S solanaSpec env pool cForged.accounts cForged.data [] = .ok (.Ok (), log) →
          OnReplies log (CpiReturnDataAttributionRow dc lc) → False) ∧
        txForged.1.committed = false ∧
        splVaultAmount (txForged.1.after sv.vaultKey) = splVaultAmount (txDbl.1.after sv.vaultKey)) ∧
    -- Full `theoremB6_SPL_inMemory_from_as8i_genesis` conclusions across ALL oracles `H`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) 7 dc lc cellBytes1
            pool token system (cellBytes1 ∘ dc) cellLamports H //
          L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H m,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ sv' ∈ spls, ∀ H,
      SplVaultShape pool token system sv' (after i seeds rc H)) ∧
    badMassSpl7 ≤ b5ExactBound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b ∧
    badMassSpl7 ≤ b5D4Bound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9 b ∧
    badMassSpl7 ≤ b6SharpBound 2 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b := by
  intro ks masterBytes cDbl b sched restH0 preSelect preStep ownDrv uadv fullAdv0 fullDrvFn rngCap own base program
    select driver contexts adv runner0 runner rootEnv deployState spls fullTs campTxs after calls protectedKeys
    Q Q_P_f1 Q_P_theft serialize initial simInitial
    domCarrier rcSupp domF1 dom outside lawPage lawSeed f1Strat Phi_ideal
    hAdoptedTx hRetAttr hCopyVis hInitCopyVis
    hUnseeded hCopyOA hDataEmpty hTransferPres
    hCopyTwoFull hTokOwner hSplCpi hNonPoolFull hNonSigFull
    hF1CR hROM hCR inSupp poolTheftWin unifiedBadSpl7 badMassSpl7
  have hSvKey := hValid.1
  have hInitPool := hValid.2.2.1
  have hInitMagic := hValid.2.2.2.1
  obtain ⟨mInitAcc, _, _, _, hInitIdx0, _, _, hInitMaster, _, _, _⟩ := hValid.2.2.2.2.1
  have hInitExec := hValid.2.2.2.2.2.1
  have hDepMagic := hValid.2.2.2.2.2.2.2.2.1
  have hCkptMagic := hValid.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hPoolExec, hAs8iAt, hSvValid, hSplInit, hSevenRoundH0⟩ :=
    b6_spl_sevenRound_core_cond std salt0 dc lc H0 D d0 ContractAny ContractReserve cellBytes1 refBytes
      borrow deref pool token system cellLamports rows infra envOf metasOf bodyOf sv
      cInit cDep cCkpt cWdr cForged req0 rngCap hValid
      hUnseeded hCopyOA hDataEmpty hTransferPres
      hAdoptedTx hRetAttr hCopyVis hCopyTwoFull hTokOwner hSplCpi hNonPoolFull hNonSigFull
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
  have hInitStart : ∀ H own0,
      SourceStartClean pool ks.master masterBytes
        (stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩).1 :=
    fun H own0 => devnetExecRunner_sourceStartClean_cond dc lc pool token system cellBytes1
      cellLamports rows infra (envOf H0) metasOf bodyOf cInit ((ShaCall.terminal cInit).run dc lc H) own0 mInitAcc
      hInitPool hInitMagic hInitIdx0 hInitMaster hInitExec
  have hInitEx : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty (SourceStartClean pool ks.master masterBytes initTx) := by
    intro i _ seeds rc H
    obtain ⟨own0, own1, own2, own3, own4, own5, own6, hV⟩ := hVis7 i seeds rc H
    let step0 := stepTx pool runner0 deployState ⟨.terminal cInit, (ShaCall.terminal cInit).run dc lc H, own0⟩
    let step1 := stepTx pool runner0 step0.2 ⟨.terminal cDep, (ShaCall.terminal cDep).run dc lc H, own1⟩
    let step2 := stepTx pool runner0 step1.2 ⟨.terminal cCkpt, (ShaCall.terminal cCkpt).run dc lc H, own2⟩
    let step3 := stepTx pool runner0 step2.2 ⟨uploadProofsCall infra, (uploadProofsCall infra).run dc lc H, own3⟩
    let step4 := stepTx pool runner0 step3.2 ⟨.terminal cWdr, (ShaCall.terminal cWdr).run dc lc H, own4⟩
    let step5 := stepTx pool runner0 step4.2 ⟨.terminal cDbl, (ShaCall.terminal cDbl).run dc lc H, own5⟩
    let step6 := stepTx pool runner0 step5.2 ⟨.terminal cForged, (ShaCall.terminal cForged).run dc lc H, own6⟩
    have hFullEq : fullTs i seeds rc H = [] ++ step0.1 :: [step1.1, step2.1, step3.1, step4.1, step5.1, step6.1] := by
      dsimp only [fullTs, visibleTransactions]; rw [hV]; rfl
    exact ⟨[], step0.1, [step1.1, step2.1, step3.1, step4.1, step5.1, step6.1], hFullEq, ⟨hInitStart H own0⟩⟩
  have hSplValidAll : ∀ sv' ∈ spls, SplVaultSpecValid pool token system sv' := by
    intro sv' hsv'; simp only [spls, List.mem_singleton] at hsv'; subst hsv'; exact hSvValid
  have hNotesCap : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      (protectedInputs (sched i) (witnessExtra6 salt1 i)).length ≤ 2 := by
    intro i _; simp [protectedInputs, sched, witnessSched6, witnessExtra6]
  have hWorkLe : realisticOwnQ9 + 1587 + 1587 + 1587 ≤ realisticB6Work9 := by
    have hW := realisticBudgets9_valid.2.2.2.1
    unfold realisticOwnQ9 realisticB6Work9 honestCallShaCap at hW ⊢
    omega
  have hC : ∀ i, (i ∈ Phi_ideal.weights.map Prod.fst ∨ i ∈ Phi_ideal.weights.map Prod.fst) →
      OwnInClass (own (publicSchedule (sched i)) ()) b
        ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) := fun i _ =>
    witnessUadvCondOf_ownCampBounded6 infra dc lc padding (own (publicSchedule (sched i)) ())
      realisticOwnQ9 realisticB6QA9 realisticB6Work9 req0 cInit cDep cCkpt cWdr cDbl cForged
      (terminalCall_noLoad_readsBounded_zero6 dc lc cInit (not_hasTerminalMagic_of_init cInit.data hInitMagic))
      (terminalCall_noLoad_readsBounded_zero6 dc lc cDep (not_hasTerminalMagic_of_deposit cDep.data hDepMagic))
      (terminalCall_noLoad_readsBounded_zero6 dc lc cCkpt (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic))
      hWorkLe
  have hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      OwnDriver.Within (ownDrv (publicSchedule (sched i)) ())
        (fullDrvFn (publicSchedule (sched i)) ()) realisticB6QA9 := fun i _ =>
    witnessUadvCondOf_within6 infra dc lc padding (ownDrv (publicSchedule (sched i)) ())
      realisticOwnQ9 realisticB6QA9 req0 cInit cDep cCkpt cWdr cDbl cForged
  have hDomV : ∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) 1).weights.map Prod.fst,
      domV D d0 (adv i seeds rc) 7 ⊆ dom ∪ cwsSet (base i) (program i) seeds := by
    intro i _ seeds rc hrc x hx
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨seeds, Finset.mem_univ _, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨rc, List.mem_toFinset.mpr hrc, hx⟩
  have hdom : ∀ i (hi : i ∈ Phi_ideal.weights.map Prod.fst),
      let rows_i := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (witnessSched6_pos std salt0 i)
      let en := fixedEntry (sched i).length (witnessSched6_pos std salt0 i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (witnessSched6_distinct std salt0 i)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz
        (witnessSched6_returned std salt0 i) (witnessSched6_wt std salt0 i) (witnessSched6_et std salt0 i)
        walletMu walletNu (witnessSched6_mu std salt0 i) (witnessSched6_nu std salt0 i) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows_i fb en side0 initial simInitial cost charges serialize exposed
      idxTableCarrier rows_i fb en side0 initial simInitial cost charges serialize exposed D d0 pad (restH0 i)
        (own (publicSchedule (sched i)) ()) (pageOutBudget b)
        (pageOutMaskWrap2 walletPostProg7Map (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap fullAttemptAvail5) (fun _ => true) (fun _ => ())
          ((fullDrvFn (publicSchedule (sched i)) ()).project realKDF) 0 ()) ⊆ dom := by
    intro i _ rows_i fb en side0 RP x hx
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have hB6 :=
    theoremB6_SPL_inMemory_from_as8i_genesis 2 dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
      pool token system ks.master masterBytes cellLamports rows hBox8 deployState spls
      Phi_ideal witnessBaseLaw6 id sched (witnessSched6_pos std salt0)
      (witnessOwnerOf6 std salt0) witnessKey6 (witnessExtra6 salt1) 2
      witnessView6 (witnessSaltsOf6 salt0) (witnessPlanOf6 std salt0) (fun _ => ())
      preSelect preStep (fun _ => 0) 4 3 padding runner rootEnv
      contents_exact hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted
      zRow revBits wrap32 wrap64 row32 row64 hasref32 hAlloc
      avail failure true initHist simInitHist cost charges exposed x0
      AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 restH0
      ownDrv uadv b dom outside base program
      realisticB6T9 realisticB6QHkdf9 realisticB6QA9 realisticB6QPAdv9 realisticB6QPHon9
      (by decide) (by decide) rfl
      realisticBudgets9_valid.2.2.2.2.1 (le_two_pow_100_of_le6 7 (by decide))
      (le_trans (by decide : 1 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide))) (Nat.le_refl 1)
      hNotesCap fullDrvFn (fun _ _ => rfl) hDomV hAdoptedTx hPoolExec hRetAttr hCopyVis hInitCopyVis
      hUnseeded hCopyOA hDataEmpty hTransferPres
      hCopyTwoFull hTokOwner hSplCpi hNonPoolFull hNonSigFull
      hInitEx hAs8iAt hF1CR
      (fun i _ => witnessSched6_avail std salt0 i)
      (fun i _ => witnessSched6_distinct std salt0 i)
      (fun i _ => witnessSched6_returned std salt0 i)
      (fun i _ => witnessSched6_wt std salt0 i)
      (fun i _ => witnessSched6_et std salt0 i)
      (fun i _ => witnessSched6_mu std salt0 i)
      (fun i _ => witnessSched6_nu std salt0 i)
      (fun i _ => witnessSched6_guards std salt0 i)
      hC hdom hWithin
      (fun _ _ _ => rfl)
      (fun i _ row => by
        rcases row with ⟨r, hr⟩
        have hr0 : r = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hr)
        subst hr0
        exact realCompiledPayment_traceInputKey std (i.2 0) salt0)
      witness6_hViewIndep
      (fun u i _ => witness6_hPlanOf std salt0 u i)
      (fun u i _ => witness6_hSaltsOf std salt0 u i)
      (hkdf_ideal_holds_all_E _ 2 realisticB6T9 realisticB6QHkdf9 _)
      hROM hCR
  have hBad1 : badMassSpl7 ≤ b5ExactBound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b := by
    refine le_trans (le_of_eq ?_) hB6.2.2.2.1
    refine congrArg (unifiedSeedMass b.calls Phi_ideal lawSeed) ?_
    funext i x coins
    dsimp only [unifiedBadSpl7, poolTheftWin]
    apply congrArg (Or _)
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hBad2 : badMassSpl7 ≤ b5D4Bound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9 b := by
    refine le_trans (le_of_eq ?_) (hB6.2.2.2.2.1 (by decide) (by
      show poseidonBudgetTheftB5 realisticB6QPAdv9 realisticB6QPHon9 2 2 7 ≤ 2 ^ 114
      refine le_trans ?_ (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 21 ≤ 114))
      unfold poseidonBudgetTheftB5 theftCollisionAllowance realisticB6QPAdv9 realisticB6QPHon9
      decide))
    refine congrArg (unifiedSeedMass b.calls Phi_ideal lawSeed) ?_
    funext i x coins
    dsimp only [unifiedBadSpl7, poolTheftWin]
    apply congrArg (Or _)
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hBadSharp : badMassSpl7 ≤ b6SharpBound 2 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b := by
    refine le_trans (le_of_eq ?_) hB6.2.2.2.2.2.2.2
    refine congrArg (unifiedSeedMass b.calls Phi_ideal lawSeed) ?_
    funext i x coins
    dsimp only [unifiedBadSpl7, poolTheftWin]
    apply congrArg (Or _)
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hV0 := s0_devnetDeploy_at_vault ks infra
  have hV0Len : (deployState sv.vaultKey).copied_data.deref.val.length = 0 := by
    dsimp only [deployState]; rw [hSvKey, hV0]; rfl
  exact ⟨s0_devnetDeploy_preInitClean ks infra masterBytes,
    by dsimp only [deployState]; rw [hSvKey, hV0], hV0Len, hSvValid,
    (H0_in_campaignMass_support_cond dom H0).2,
    fun i => uploadSeedLaw_H0_pos (MultiTable.protocols (compiledRows (sched i))) dom 1 (restH0 i) (base i) (program i) H0 rfl,
    unifiedSeedMass_H0_pos (fun i => MultiTable.protocols (compiledRows (sched i))) dom 1 Phi_ideal restH0 base program H0 (fun _ => rfl),
    hPoolExec,
    fun E => hkdf_ideal_holds_all_E _ 2 realisticB6T9 realisticB6QHkdf9 E,
    hSevenRoundH0, hB6.2.2.2.2.2.1, hB6.1, hB6.2.1, hBad1, hBad2, hBadSharp⟩

#print axioms b6_spl_sevenRound_core_cond
#print axioms nonvacuity_theoremB6_SPL_conditional

end AspisE2E.Spl
