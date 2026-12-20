import E2EConditionalSevenRound

/-!
# E2ETheoremB6ConditionalNonVacuity — Conditional Non-Vacuity for Theorems B5 & B6 (Audit B12 Repairs)

Proves conditional non-vacuity for `theoremB5_inMemory` (`nonvacuity_theoremB5_conditional`) and
`theoremB6_inMemory` / `theoremB6_unified` (`nonvacuity_theoremB6_conditional`) from the single
named concrete-history hypothesis `ValidWithdrawalExecutes` (strictly zero universal quantifiers),
together with the owner-adopted runtime/prover/cryptographic rows and the explicitly documented
obstructed headline premises of `theoremB5_inMemory` / `theoremB6_*`:

- **B12-1 (Zero `ProgReadsBounded` in `ValidWithdrawalExecutes`; Explicit Headline-Premise Accounting)**:
  - `ValidWithdrawalExecutes` contains **zero** `ProgReadsBounded` clauses and **zero** universal
    quantifiers over oracles, keys, or states.
  - **`std : StdRows3`** (`iterAll`, `iterAny`, `chunks16` on opaque `ProverAspis` slice externals)
    is required to discharge **headline premise `hreturned`** (`E2ETheoremB6.lean:278-279`, `:562`)
    of `theoremB5_inMemory`, `theoremB6_unified`, and `theoremB6_inMemory` over all keys in
    `Phi_ideal`'s support (proved obstructed without them in `stdRows3_opaque_externals_obstruction`;
    `StdRows3.platform` is already discharged by `platformWord_holds`).
  - The B5 example retains three read-depth hypotheses. For B6 the capped driver
    preserves evaluation and bounds each loaded call by 1,587 reads. The example
    constructs `SourceStartClean` and assumes `HonestProverAllocSucceeds` explicitly.
- **B12-2 (Round-6 fresh-nullifier / unoccupied-marker forgery reaches verifier CPI)**:
  - Round 6 (`cForged`) uses a **fresh nullifier** (`nF ≠ nWdr`) and an **unoccupied** System-owned
    0-byte marker account (`freshMarkerAcc.key ≠ maWdr.key`), **passing** `prepareTrace32Reads` at
    `H0` and `classify_nullifier_marker_account_v1` (NOT `NullifierAlreadyConsumed`), while carrying
    the Round-3 uploaded 56,503-byte forged proof buffer (`forgedProof55815`).
  - Proves rejection via `verify_unobserved` (round-0 sumcheck boundary `0 + 0 ≠ 1`, honestly
    labelled as an oracle-independent protocol-consistency rejection) under **BOTH**
    `oracleSpec dc lc H` (for all `H`) **AND** `processTraceAt7S solanaSpec` + adopted
    `OnReplies log (CpiReturnDataAttributionRow dc lc)` (reaching the verifier CPI!).
- **B12-4 & B12-5 (Cross-field consistent V2 registry, gated `.direct` upload, `Phi_real := Phi_ideal`)**:
  - `mkConcreteVerifierInfraDeploy` passes the adapter's cross-field checks with non-zero proof and
    checkpoint data; `devnetExecRunner` gates `.direct` proof upload on `validProofUploadCall`.
  - **Model-choice note (`Phi_real := Phi_ideal`, B12-5)**: Setting `Phi_real := Phi_ideal` in
    `nonvacuity_theoremB5_conditional` and `nonvacuity_theoremB6_conditional` is a **modeling choice
    for these conditional non-vacuity examples** (so `HKDFKeyIndependence` holds at distance
    `|p - p| = 0`), **NOT a claim or proof about HKDF-SHA256**; real-vs-ideal HKDF-SHA256 PRF key
    independence remains an owner-adopted cryptographic assumption of `theoremB5` / `theoremB6`.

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

/-! ## 5. Conditional Non-Vacuity for Theorem B5 (`inMemory`, Honest B12-1 / B12-5 Accounting) -/

/-- **Conditional non-vacuity for `theoremB5_inMemory` (`nonvacuity_theoremB5_conditional`)**:
Takes `ValidWithdrawalExecutes` (strictly concrete-history at `H0`, zero universal quantifiers),
the owner-adopted runtime/prover/cryptographic rows of `theoremB5_inMemory`, plus the two
explicitly obstructed headline-premise inputs of `theoremB5_inMemory`:
1. `std : StdRows3` (for headline `hreturned : I3.CompileReturn32`, obstructed without opaque
   `ProverAspis` slice externals; see `stdRows3_opaque_externals_obstruction`);
2. `hWdrDepth`, `hDblDepth`, `hForgedDepth` (`ProgReadsBounded 1587` for headline `hC : OwnInClass`
   on frozen `loadedProgram`; see `loadedProgram_progReadsBounded_obstruction` and
   `prepareTrace32Reads_nodup_and_progReadsBounded_two`).
Note (B12-5): instantiating `Phi_real := Phi_ideal` here is a **modeling choice for the example**
(making `HKDFKeyIndependence` hold at distance `|p - p| = 0`), **NOT** a claim about HKDF-SHA256. -/
theorem nonvacuity_theoremB5_conditional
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
    (infra : VerifierInfraDeploy (mkPreGenesisKeys7 pool token system rows.bytesRow))
    (envOf : (Bytes → State) → Slice U8 → InvocationSyscalls7)
    (metasOf : PhysicalAccountState → VisibleCall → alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
    (bodyOf : PhysicalAccountState → VisibleCall → NonPoolBody pool)
    (padding : EntryContext)
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (req0 : ManySpend.Request)
    -- Standard prover-side Rust/SDK rows already used by `theoremB5_inMemory`:
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : WitnessI6 → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (rest : ∀ i : WitnessI6, MultiCampaign.Rest (MultiTable.protocols (compiledRows (witnessSched6 std salt0 i))))
    -- THE ONE NAMED CONDITIONAL HYPOTHESIS (Owner decision 18 Dec 2026; zero universal quantifiers):
    (hValid : ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let masterBytes := concreteMasterBytes
    let cDbl := derived208DblCallCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged hValid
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
      fun _ _ => fullAdv0.toOwnDriver4 dc lc padding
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
    let natives := [trackedVault ks.vault]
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
    -- Model choice for this non-vacuity example (`Phi_real := Phi_ideal`; B12-5):
    let Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id
    -- Headline-interface `ProgReadsBounded` premises of `theoremB5_inMemory`'s `hC : OwnInClass`
    -- on frozen `E2EPortHNightCanonicalCall.loadedProgram` (removed from `ValidWithdrawalExecutes`,
    -- proved obstructed in `loadedProgram_progReadsBounded_obstruction`):
    ProgReadsBounded 1587 (toHonestProg (cWdr.canonicalProgram dc lc)) →
    ProgReadsBounded 1587 (toHonestProg (cDbl.canonicalProgram dc lc)) →
    ProgReadsBounded 1587 (toHonestProg (cForged.canonicalProgram dc lc)) →
    -- Adopted headline runtime & crypto rows ALREADY used by `theoremB5_inMemory`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → PreprocessFeePayerOwnerRow system tx.1) →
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
    let unifiedBad7 := fun (i : WitnessI6)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3Bad D d0 ContractAny (adv i x.1 x.2.1) b.submissions dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) natives x.2.2.oracle coins ∨
      poolTheftWin i x
    let badMass7 : ℚ := unifiedSeedMass b.calls Phi_ideal lawSeed unifiedBad7
    -- Conclusions:
    PreInitClean pool masterBytes deployState ∧
    (deployState ks.vault).copied_owner = ks.system ∧
    (deployState ks.vault).copied_lamports.val = 0 ∧
    (deployState infra.proofKey).copied_owner = ks.system ∧
    (deployState infra.forgedProofKey).copied_owner = ks.system ∧
    0 < campaignMass dom H0 (fun H _ => H = H0) ∧
    (∀ i, 0 < (lawSeed i).mass (fun x => x.2.2.oracle = H0)) ∧
    0 < unifiedSeedMass 1 Phi_ideal lawSeed (fun _ x _ => x.2.2.oracle = H0) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) ∧
    (∀ E, HKDFKeyIndependence (Law.sigmaD Phi_ideal lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf 2 realisticB6T9 realisticB6QHkdf9 E) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H m,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      NativeVaultShape pool (after i seeds rc H nv.vaultKey) ∧
      nv.rentMin ≤ (after i seeds rc H nv.vaultKey).copied_lamports.val) ∧
    badMass7 ≤ b5ExactBound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b ∧
    badMass7 ≤ b5D4Bound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9 b := by
  intro ks masterBytes cDbl b sched restH0 preSelect preStep ownDrv uadv fullAdv0 fullDrvFn rngCap own base program
    select driver contexts adv runner0 runner rootEnv deployState natives fullTs campTxs after calls protectedKeys
    Q Q_P_f1 Q_P_theft serialize initial simInitial
    domCarrier rcSupp domF1 dom outside lawPage lawSeed f1Strat Phi_ideal
    hWdrDepth hDblDepth hForgedDepth
    hAdoptedTx hFeePayer hRetAttr hCopyVis hF1CR hROM hCR inSupp poolTheftWin unifiedBad7 badMass7
  have hInitMagic := hValid.2.1
  have hDepMagic := hValid.2.2.2.2.2.1
  have hCkptMagic := hValid.2.2.2.2.2.2.2.2.1
  obtain ⟨hPoolExec, hNatInit, _⟩ :=
    b6_sevenRound_core_cond std salt0 dc lc H0 D d0 ContractAny ContractReserve cellBytes1 refBytes borrow deref
      pool token system cellLamports rows infra envOf metasOf bodyOf cInit cDep cCkpt cWdr cForged req0 (rngCapOf5 avail)
      hValid hAdoptedTx hCopyVis
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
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
    witnessUadvCondOf_ownCampBounded infra dc lc padding (own (publicSchedule (sched i)) ())
      realisticOwnQ9 realisticB6QA9 realisticB6Work9 req0 cInit cDep cCkpt cWdr cDbl cForged
      (terminalCall_noLoad_readsBounded_zero6 dc lc cInit (not_hasTerminalMagic_of_init cInit.data hInitMagic))
      (terminalCall_noLoad_readsBounded_zero6 dc lc cDep (not_hasTerminalMagic_of_deposit cDep.data hDepMagic))
      (terminalCall_noLoad_readsBounded_zero6 dc lc cCkpt (not_hasTerminalMagic_of_ckpt cCkpt.data hCkptMagic))
      hWdrDepth hDblDepth hForgedDepth hWorkLe
  have hWithin : ∀ i ∈ Phi_ideal.weights.map Prod.fst,
      OwnDriver.Within (ownDrv (publicSchedule (sched i)) ())
        (fullDrvFn (publicSchedule (sched i)) ()) realisticB6QA9 := fun i _ =>
    witnessUadvCondOf_within infra dc lc padding (ownDrv (publicSchedule (sched i)) ())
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
  have hB5 :=
    theoremB5_inMemory 2 dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
      pool token system cellLamports rows deployState natives
      Phi_ideal witnessBaseLaw6 id sched (witnessSched6_pos std salt0)
      (witnessOwnerOf6 std salt0) witnessKey6 (witnessExtra6 salt1) 2
      witnessView6 (witnessSaltsOf6 salt0) (witnessPlanOf6 std salt0) (fun _ => ())
      preSelect preStep (fun _ => 0) 4 3 padding runner rootEnv
      contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
      zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
      avail failure true initHist simInitHist cost charges exposed x0
      AspisR1.GSConcreteInterpolation.initial witnessInterpOK6 restH0
      ownDrv uadv b dom outside base program
      realisticB6T9 realisticB6QHkdf9 realisticB6QA9 realisticB6QPAdv9 realisticB6QPHon9
      (by decide) (by decide) rfl
      realisticBudgets9_valid.2.2.2.2.1 (le_two_pow_100_of_le6 7 (by decide))
      (le_trans (by decide : 1 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two (by decide))) (Nat.le_refl 1)
      hNotesCap fullDrvFn (fun _ _ => rfl) hDomV hAdoptedTx hFeePayer hPoolExec hRetAttr hCopyVis
      hNatRent hNatInit hF1CR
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
  have hBad1 : badMass7 ≤ b5ExactBound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b := by
    refine le_trans (le_of_eq ?_) hB5.2.2.2.1
    refine congrArg (unifiedSeedMass b.calls Phi_ideal lawSeed) ?_
    funext i x coins
    dsimp only [unifiedBad7, poolTheftWin]
    apply congrArg (Or _)
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hBad2 : badMass7 ≤ b5D4Bound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9 b := by
    refine le_trans (le_of_eq ?_) (hB5.2.2.2.2 (by decide) (by
      show poseidonBudgetTheftB5 realisticB6QPAdv9 realisticB6QPHon9 2 2 7 ≤ 2 ^ 114
      refine le_trans ?_ (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 21 ≤ 114))
      unfold poseidonBudgetTheftB5 theftCollisionAllowance realisticB6QPAdv9 realisticB6QPHon9
      decide))
    refine congrArg (unifiedSeedMass b.calls Phi_ideal lawSeed) ?_
    funext i x coins
    dsimp only [unifiedBad7, poolTheftWin]
    apply congrArg (Or _)
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hV0 := s0_devnetDeploy_at_vault ks infra
  have hP0 := s0_devnetDeploy_at_proof_empty ks infra
  have hF0 := s0_devnetDeploy_at_forgedProof_empty ks infra
  exact ⟨s0_devnetDeploy_preInitClean ks infra masterBytes,
    by dsimp only [deployState]; rw [hV0], by dsimp only [deployState]; rw [hV0]; rfl,
    by dsimp only [deployState]; rw [hP0], by dsimp only [deployState]; rw [hF0],
    (H0_in_campaignMass_support_cond dom H0).2,
    fun i => uploadSeedLaw_H0_pos (MultiTable.protocols (compiledRows (sched i))) dom 1 (restH0 i) (base i) (program i) H0 rfl,
    unifiedSeedMass_H0_pos (fun i => MultiTable.protocols (compiledRows (sched i))) dom 1 Phi_ideal restH0 base program H0 (fun _ => rfl),
    hPoolExec,
    fun E => hkdf_ideal_holds_all_E _ 2 realisticB6T9 realisticB6QHkdf9 E,
    hB5.1, hB5.2.1, hBad1, hBad2⟩

/-! ## 6. Conditional Non-Vacuity for Theorem B6 (`inMemory` / `unified`, One Explicit Non-Adopted Premise, Zero Unadopted-Hidden Premises — 19 Dec 2026) -/

/-- **Conditional non-vacuity for `theoremB6_inMemory` (and `theoremB6_unified`, one explicit non-adopted premise `hAlloc : HonestProverAllocSucceeds`, zero unadopted-hidden premises)**:
Takes `ValidWithdrawalExecutes` (strictly concrete-history at `H0`, zero universal quantifiers),
the owner-adopted runtime/prover/std/cryptographic rows of `theoremB6_inMemory` (including
19 Dec 2026 adopted V1 `StdBoxArrayFromVec8Preserve Lane12` and V2 `SignedCopyOwnerAndAccountReadbackRow32`),
the explicit non-adopted premise `hAlloc : HonestProverAllocSucceeds`,
and witness-side `std : StdRows3` (to instantiate `hreturned` over `Phi_ideal`'s support).
**Removed / updated (owner 19 Dec 2026)**:
- `hWdrDepth`, `hDblDepth`, `hForgedDepth` removed (V7: constructively discharged via `toOwnDriver6` / `cappedCanonicalProgram`);
- `BoxArrayFromVec8 Lane12` and `hInitBody` removed (V1 & V2: replaced by adopted `hBox8`, `hInitCopyVis`, and `SourceStartClean`);
- Five redundant prover binders (`intoIter`, `htry_arr`, `guard2`, `hrev`, `hRevSpec`) remain replaced by the single adopted row `revBits`;
- V3–V6 become the single explicit named premise `hAlloc : HonestProverAllocSucceeds` (not adopted, owner 19 Dec 2026; the exact size requirements extend to 16 MiB); `FwalletAllocAbort` and `rngCapAllocAbort` are deleted so `nonvacuity_theoremB6_conditional` exercises `Fwallet` and `rngCapOf5` directly.
Note (B12-5): instantiating `Phi_real := Phi_ideal` here is a **modeling choice for the example**
(making `HKDFKeyIndependence` hold at distance `|p - p| = 0`), **NOT** a claim about HKDF-SHA256. -/
theorem nonvacuity_theoremB6_conditional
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
    (cInit cDep cCkpt cWdr cForged : TerminalCall Unit)
    (req0 : ManySpend.Request)
    -- Owner-adopted prover-side Rust/SDK rows already used by `theoremB6_inMemory`:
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
    -- Explicit premise, not adopted (owner 19 Dec 2026); exact finite prover allocations up to 16 MiB (16,777,216 B):
    (hAlloc : HonestProverAllocSucceeds)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : WitnessI6 → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (initHist simInitHist : AspisRR.History)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (x0 : AspisRR.Public)
    (rest : ∀ i : WitnessI6, MultiCampaign.Rest (MultiTable.protocols (compiledRows (witnessSched6 std salt0 i))))
    -- THE ONE NAMED CONDITIONAL HYPOTHESIS (Owner decision 18 Dec 2026; zero universal quantifiers):
    (hValid : ValidWithdrawalExecutes dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged) :
    let ks := mkPreGenesisKeys7 pool token system rows.bytesRow
    let masterBytes := concreteMasterBytes
    let cDbl := derived208DblCallCond dc lc pool token system cellBytes1 cellLamports rows infra
      envOf metasOf bodyOf H0 cInit cDep cCkpt cWdr cForged hValid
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
    let natives := [trackedVault ks.vault]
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
    -- Model choice for this non-vacuity example (`Phi_real := Phi_ideal`; B12-5):
    let Phi_ideal := pushLaw (idealKeyProduct witnessBaseLaw6 2) id
    -- Adopted headline runtime & toolchain rows ALREADY used by `theoremB6_inMemory` (ZERO `ProgReadsBounded`,
    -- ZERO `BoxArrayFromVec8`, ZERO `hInitBody`):
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv i H) tx) →
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ campTxs i seeds rc H,
      tx.1.committed = true → PreprocessFeePayerOwnerRow system tx.1) →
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
    -- Owner-adopted 19 Dec 2026 (V2): post-CPI owner/lamports/data readback for committed Pool `AS8I` root calls:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      ∀ ix infos sg b0 a0 ok body, r = .call ix infos sg b0 a0 ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv i H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    -- Adopted cryptographic assumptions of `theoremB6_inMemory` (modeling choice `Phi_real := Phi_ideal`
    -- yields `HKDFKeyIndependence` at distance `|p - p| = 0`; NOT a claim about HKDF-SHA256, B12-5):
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
    let unifiedBad7 := fun (i : WitnessI6)
        (x : UploadSeedSample b.calls (MultiTable.Seed (compiledRows (sched i))))
        (coins : GSConcreteByteDecoderBank.RawCoins) =>
      TheoremA3Bad D d0 ContractAny (adv i x.1 x.2.1) b.submissions dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports
        (fullTs i x.1 x.2.1) (campTxs i x.1 x.2.1) natives x.2.2.oracle coins ∨
      poolTheftWin i x
    let badMass7 : ℚ := unifiedSeedMass b.calls Phi_ideal lawSeed unifiedBad7
    -- Conclusions:
    PreInitClean pool masterBytes deployState ∧
    (deployState ks.vault).copied_owner = ks.system ∧
    (deployState ks.vault).copied_lamports.val = 0 ∧
    (deployState infra.proofKey).copied_owner = ks.system ∧
    (deployState infra.forgedProofKey).copied_owner = ks.system ∧
    ((deployState infra.registryKey).copied_data.deref.val.length = 128 ∨
     (deployState infra.registryKey).copied_data.deref.val.length = 256) ∧
    0 < campaignMass dom H0 (fun H _ => H = H0) ∧
    (∀ i, 0 < (lawSeed i).mass (fun x => x.2.2.oracle = H0)) ∧
    0 < unifiedSeedMass 1 Phi_ideal lawSeed (fun _ x _ => x.2.2.oracle = H0) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H, ∀ tx ∈ fullTs i seeds rc H,
      tx.1.committed = true → ∀ r ∈ tx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv i H r) r) ∧
    (∀ E, HKDFKeyIndependence (Law.sigmaD Phi_ideal lawPage) (Law.sigmaD Phi_ideal lawPage)
      epsSha256Prf 2 realisticB6T9 realisticB6QHkdf9 E) ∧
    -- Concrete 7-round devnet-ordered history at `H0`:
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
        (txForged.1.after ks.vault).copied_lamports = (txDbl.1.after ks.vault).copied_lamports) ∧
    -- Full `theoremB6_inMemory` / `theoremB6_unified` conclusions across ALL oracles `H`:
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H,
      ∃ pre initTx rest, fullTs i seeds rc H = pre ++ initTx :: rest ∧
        Nonempty { L : Reached.PathLedger D d0 (adv i seeds rc) 7 dc lc cellBytes1
            pool token system (cellBytes1 ∘ dc) cellLamports H //
          L.master = ks.master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest }) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc H m,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (fullTs i seeds rc H)).Nodup) ∧
    (∀ i ∈ Phi_ideal.weights.map Prod.fst, ∀ seeds rc, ∀ nv ∈ natives, ∀ H,
      NativeVaultShape pool (after i seeds rc H nv.vaultKey) ∧
      nv.rentMin ≤ (after i seeds rc H nv.vaultKey).copied_lamports.val) ∧
    badMass7 ≤ b5ExactBound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b ∧
    badMass7 ≤ b5D4Bound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9 b := by
  intro ks masterBytes cDbl b sched restH0 preSelect preStep ownDrv uadv fullAdv0 fullDrvFn rngCap own base program
    select driver contexts adv runner0 runner rootEnv deployState natives fullTs campTxs after calls protectedKeys
    Q Q_P_f1 Q_P_theft serialize initial simInitial
    domCarrier rcSupp domF1 dom outside lawPage lawSeed f1Strat Phi_ideal
    hAdoptedTx hFeePayer hRetAttr hCopyVis hInitCopyVis hF1CR hROM hCR inSupp poolTheftWin unifiedBad7 badMass7
  have hInitPool := hValid.1
  have hInitMagic := hValid.2.1
  obtain ⟨mInitAcc, hInitIdx0, hInitMaster⟩ := hValid.2.2.1
  have hInitExec := hValid.2.2.2.1
  have hDepMagic := hValid.2.2.2.2.2.1
  have hCkptMagic := hValid.2.2.2.2.2.2.2.2.1
  obtain ⟨hPoolExec, hNatInit, hSevenRoundH0⟩ :=
    b6_sevenRound_core_cond std salt0 dc lc H0 D d0 ContractAny ContractReserve cellBytes1 refBytes borrow deref
      pool token system cellLamports rows infra envOf metasOf bodyOf cInit cDep cCkpt cWdr cForged req0 rngCap
      hValid hAdoptedTx hCopyVis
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
  have hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin := by
    intro nv hnv; simp only [natives, List.mem_singleton] at hnv; subst hnv; change 0 < 890880; decide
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
    theoremB6_inMemory 2 dc lc D d0 pad ContractAny ContractReserve cellBytes1 refBytes borrow deref
      pool token system ks.master masterBytes cellLamports rows hBox8 deployState natives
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
      hNotesCap fullDrvFn (fun _ _ => rfl) hDomV hAdoptedTx hFeePayer hPoolExec hRetAttr hCopyVis hInitCopyVis
      hInitEx hNatRent hNatInit hF1CR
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
  have hBad1 : badMass7 ≤ b5ExactBound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9
      (pairStoreSeen ([] : List (State × State))).card b := by
    refine le_trans (le_of_eq ?_) hB6.2.2.2.1
    refine congrArg (unifiedSeedMass b.calls Phi_ideal lawSeed) ?_
    funext i x coins
    dsimp only [unifiedBad7, poolTheftWin]
    apply congrArg (Or _)
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hBad2 : badMass7 ≤ b5D4Bound 2 Q 7 Q_P_f1 realisticB6QA9 Q_P_theft realisticB6T9 realisticB6QHkdf9 b := by
    refine le_trans (le_of_eq ?_) (hB6.2.2.2.2.1 (by decide) (by
      show poseidonBudgetTheftB5 realisticB6QPAdv9 realisticB6QPHon9 2 2 7 ≤ 2 ^ 114
      refine le_trans ?_ (Nat.pow_le_pow_right Nat.zero_lt_two (by decide : 21 ≤ 114))
      unfold poseidonBudgetTheftB5 theftCollisionAllowance realisticB6QPAdv9 realisticB6QPHon9
      decide))
    refine congrArg (unifiedSeedMass b.calls Phi_ideal lawSeed) ?_
    funext i x coins
    dsimp only [unifiedBad7, poolTheftWin]
    apply congrArg (Or _)
    by_cases hi : inSupp i
    · rw [dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right hi, dite_eq_right hi]
  have hV0 := s0_devnetDeploy_at_vault ks infra
  have hP0 := s0_devnetDeploy_at_proof_empty ks infra
  have hF0 := s0_devnetDeploy_at_forgedProof_empty ks infra
  exact ⟨s0_devnetDeploy_preInitClean ks infra masterBytes,
    by dsimp only [deployState]; rw [hV0], by dsimp only [deployState]; rw [hV0]; rfl,
    by dsimp only [deployState]; rw [hP0], by dsimp only [deployState]; rw [hF0],
    (s0_devnetDeploy_has_registry_and_blocks_pool_only_sizes ks infra).1,
    (H0_in_campaignMass_support_cond dom H0).2,
    fun i => uploadSeedLaw_H0_pos (MultiTable.protocols (compiledRows (sched i))) dom 1 (restH0 i) (base i) (program i) H0 rfl,
    unifiedSeedMass_H0_pos (fun i => MultiTable.protocols (compiledRows (sched i))) dom 1 Phi_ideal restH0 base program H0 (fun _ => rfl),
    hPoolExec,
    fun E => hkdf_ideal_holds_all_E _ 2 realisticB6T9 realisticB6QHkdf9 E,
    hSevenRoundH0, hB6.2.2.2.2.2.1, hB6.1, hB6.2.1, hBad1, hBad2⟩

#print axioms uploadOracleLaw_H0_pos
#print axioms uploadSeedLaw_H0_pos
#print axioms unifiedSeedMass_H0_pos
#print axioms stdRows3_opaque_externals_obstruction
#print axioms witnessUadvCond_strict_query_lower_bounds
#print axioms driver_sevenRoundCond_visible
#print axioms nonvacuity_theoremB5_conditional
#print axioms nonvacuity_theoremB6_conditional
#print axioms AspisE2E.TheoremB6.theoremB6_inMemory
#print axioms AspisE2E.TheoremB6.theoremB6_unified

end AspisE2E.TheoremB6ConditionalNonVacuity
