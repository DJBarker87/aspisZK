import E2EHarvestLiveCampaign
import E2EHarvestSubmitTrace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.G3
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.State AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisSequenceInvariants.NativeBounds32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.ExtractionRestated AspisE2E.ExtractionCampaign
open AspisE2E.TerminalAppendRun AspisE2E.TerminalAppend AspisE2E.LaneCodec AspisE2E.AppendDischarge
open AspisE2E.LaneBytesCarried AspisE2E.F16HostParam
open AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore AspisE2E.F16BoundCorollary
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PoolLedgerRefinement AspisE2E.AsmGlue AspisE2E.AsmGlue.Class AspisE2E.AsmGlue.Custody
open AspisE2E.Assembly.DS AspisE2E.Assembly AspisE2E.Close
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.Accept
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS
open AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS AspisE2E.CheckpointRoots.PortS
open AspisE2E.LeafTreeCore.PortS AspisE2E.F16BoundCorollary.PortS AspisE2E.PoolLedgerRefinement.PortS
open AspisSequenceInvariants.PoolSeq4.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Class.PortS AspisE2E.AsmGlue.Custody.PortS AspisE2E.AsmGlue.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.Assembly.PortS AspisE2E.Close.PortS
open AspisE2E.PoolCostF.PortS

open AspisE2E.PortH.G4 AspisE2E.PortH.G2

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisE2E.PortH.L5
open AspisE2E.PortH.RuntimeNP

open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.G1.ProjectedDeposits
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.SharedRecovery AspisE2E.PortH.G1.NoteOwnerCollision
open AspisE2E.HarvestTransport (campaignProgram campaign_search point)
open AspisE2E.HarvestCache (found runP committedRoots)
attribute [local instance] Classical.propDecidable


open AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (project jointDomain winMass reserved_le_lazy driver_budget)

open AspisE2E.PortH.G1


open AspisE2E.Interactive AspisE2E.PortH.G1.ReplyCut

open AspisE2E.PortH.G1.DriverWork AspisE2E.PortH.G1.RootOrder
open AspisE2E.PortH.G1.ZeroRecovery (QueryProgram)
attribute [local irreducible] R0P.poseidonPermutation


theorem submission_bounds (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (fs : List (ShaFrame Unit)) (wire : List WireData) (Q B : Nat)
    (own : (fs.map (fun f => f.own.length)).sum ≤ Q)
    (paired : (loadedWires dc lc fs).Sublist wire) (cap : wire.length ≤ B) :
    (fs.map (ownAndPrep H)).sum ≤ Q + 2*B ∧ (fs.map (prompt dc lc H)).sum ≤ B := by
  obtain ⟨reads,prompts⟩ := loaded_accounting dc lc H fs
  have bound := paired.length_le.trans cap
  exact ⟨reads.trans (Nat.add_le_add own (Nat.mul_le_mul_left 2 bound)), prompts.trans bound⟩

theorem loaded_implies_layout_cap (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (fs : List (ShaFrame Unit)) (wire : List WireData) (B : Nat)
    (paired : (loadedWires dc lc fs).Sublist wire) (cap : wire.length ≤ B) :
    (layoutSlots dc lc fs).length ≤ B :=
  (slot_accounting dc lc H fs).2.2.trans (paired.length_le.trans cap)

theorem layout_bounds (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (fs : List (ShaFrame Unit)) (Q B : Nat)
    (own : (fs.map (fun f => f.own.length)).sum ≤ Q)
    (cap : (layoutSlots dc lc fs).length ≤ B) :
    (fs.map (ownAndPrep H)).sum ≤ Q + 2*B ∧ (fs.map (prompt dc lc H)).sum ≤ B := by
  obtain ⟨reads,prompts,_⟩ := slot_accounting dc lc H fs
  exact ⟨reads.trans (Nat.add_le_add own (Nat.mul_le_mul_left 2 cap)), prompts.trans cap⟩

/-- Charge Pool calls only after the layout planner selects the proof
position. Relating these occurrences to owner work is still required. -/
theorem wire_funds_D4 {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (choose : S → ShaHistory → Selection (ShaCall Unit))
    (update : S → (c : ShaCall Unit) → c.Answer → QueryProgram S)
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (Q B : Nat) (positive : 1 ≤ B)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) (Q_P : Nat) :
    let transactions := visibleTransactions projectTx
    let driver := canonicalShaCampaign dc lc (driverSelector choose) (driverUpdate update) n state []
    let K := recoveryWidth driver transactions pool B
    let contexts := receiptContexts (R := Unit) dc lc padding
    let prep := sourcePrep dc lc
    let flow := nextFlow prep (driverSelector choose) (driverUpdate update)
    let initial : S × ShaHistory := (state,[])
    let ticks := List.map (frameTick prep)
    let adv := live flow padding n initial (Q + 11*B)
    let ts := fun H => transactions (eval H driver).2
    let T := liveDomain flow padding n initial D d B (Q + 11*B) driver ticks
    let record := fun H => submitTrace dc lc R0P.poseidonPermutation choose update H n state []
    ∀
    (path : ∀ H, AbortPath dc lc (driverUpdate update) H state (eval H driver).2)
    (reads : ∀ H, (record H).reads.length ≤ Q)
    (accounts : ∀ H, (record H).slots.length ≤ B)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (source : ∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (segments : ∀ H,
      let stream := (eval H (shaCampaign dc lc (driverSelector choose) (driverUpdate update) n state [])).2.map ShaFrame.visible
      ∃ logs, List.Forall₂ (segmentOK system pool) (projectTx stream) logs ∧ logs.flatten = stream)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (indices : List (SourceIndex dc lc pool token system (cellBytes1 ∘ dc) cellLamports rows ts))
    (perms : ∀ H, (record H).perms.length ≤ Q_P),
    let identity := fun H => submission_projection dc lc choose update H n state
    let own := fun H => (identity H).1.trans_le (reads H)
    let cap := fun H => (congrArg List.length (identity H).2.1).trans_le
      ((List.length_map _).trans_le (accounts H))
    let charge := fun H => (identity H).2.2.trans_le (perms H)
    let bounds := fun H => layout_bounds dc lc H _ Q B (own H) (cap H)
    let shaCost := fun H => (bounds H).1.trans (show Q + 2*B ≤ Q + 11*B by omega)
    let prompts := fun H => (bounds H).2
    let proof := fun H => source_compile_aborts dc lc D d ContractAny H padding (driverSelector choose) (driverUpdate update) n state Q B B
      (path H) (shaCost H) (prompts H)
    let aligned := fun H => (proof H).1
    let cost := fun H => (proof H).2.1
    let lengths := fun H => (proof H).2.2.1
    let receipts := fun H => (proof H).2.2.2
    let kept := fun H => (receipts H).trans
      (live_entries flow padding n initial D d B (Q + 11*B) H _ (aligned H) (cost H) (lengths H)).sublist
    let link := fun H t ht => concrete_tx (rows H) (source H t ht)
      (frame_from_segments (driverSelector choose) (driverUpdate update) n state projectTx (segments H) t ht)
    let hShared := fun H t ht => (link H t ht).1
    let facts := fun H t ht => (link H t ht).2.1
    let identify : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions, ∀ env,
        RootCallIdentifiedAt dc lc H (campaignRunsV D d adv B H) env pool r := by
        intro H t ht hc r hr env
        apply identify_any_slot_live (H := H) (env := env) r (driverSelector choose) (driverUpdate update) n state padding (kept H)
        obtain ⟨logs, paired, flat⟩ := segments H
        have same := (canonicalShaCampaign_trace dc lc (driverSelector choose) (driverUpdate update) H n state []).1
        rw [← same] at paired flat
        have delivery := (segment_history paired).2.1
        rw [flat] at delivery
        exact ordered_success delivery ht hc hr
    let make := indexedLedger dc lc D d ContractAny cellBytes1 refBytes borrow deref adv B
      pool token system (cellBytes1 ∘ dc) cellLamports rows before after ts
      hSeq hShared facts identify
    let masters := indices.map (fun i => (make i).val)
    let p := localReport padding D d B Q_P driver ticks transactions pool (staticIDs masters)
    (∀ sample : CampaignSample,
      let run := eval sample.1 (countedCampaign dc lc R0P.poseidonPermutation choose update n state [])
      eval sample.1 driver = (run.1,run.2.1) ∧ run.2.2.length ≤ Q_P ∧
      let used := localWidth B pool (ts sample.1)
      used ≤ K ∧
      eval sample.1 (p sample.2) =
        eval sample.1 (liveReport padding D d B Q_P used driver ticks transactions
          pool (staticIDs masters) sample.2) ∧
      ∀ observed, physicalStack pool (ts sample.1) observed →
      liveWorkAt dc lc driver ticks transactions padding D d B Q_P used pool (staticIDs masters)
        sample (poolEnv pool (ts sample.1) observed) run.2.2.length) ∧
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H, ∀ L ∈ masters, ∀ first pre tail, ts H = pre ++ first :: tail →
      SourceStart dc lc H pool token system L.master L.masterBytes (cellBytes1 ∘ dc)
        cellLamports (rows H) first →
      ∃ x : MasterAt L H, x.first = first ∧ x.tail = tail ∧ x.initial = first.1.before ∧
        x.final = after H ∧ ∀ coins,
        (let events := fun _ : Bytes → State => worldEvents ContractAny borrow deref L H x
         utxoConservationBad events (extWOf D d adv B events) H coins) →
        anyMasterBad D d ContractAny adv B dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters H coins) ∧
    (∀ H coins,
      (E2EFundsBadNativeNoG3Z D d ContractAny adv B dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) H coins →
      (anyMasterBad D d ContractAny adv B dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) H coins) ∧
    (∀ H coins,
      (anyMasterBad D d ContractAny adv B dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) H coins →
      (BadExtractV D d adv B H coins ∨ reports p collisionIssued (H,coins)) ∨
        reports p zeroIssued (H,coins)) ∧
    (Poseidon2CR3Bound (campaignMassPair T g) (Q_P + 8064*K) epsP2Coll
        (reports p collisionIssued) →
     NoteCommitmentZeroPreimageBound (campaignMassPair T g) (Q_P + 8064*K) epsZeroPreimage
        (reports p zeroIssued) →
    let mass := campaignMass T g
      (anyMasterBad D d ContractAny adv B dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters)
    mass ≤ exactSoundCost (Q + 11*B) B + epsP2Coll (Q_P + 8064*K) +
      epsZeroPreimage (Q_P + 8064*K) ∧
    (permutationRoom (Q + Q_P + B) (Q_P + 8064*K) → mass ≤
      ((Q : ℚ) + (Q_P : ℚ) + (B : ℚ)) / (2 : ℚ)^100)) := by
  intro transactions driver K contexts prep flow initial ticks adv ts T record path reads accounts hSeq
    source segments hNatRent hNatInit indices perms identity own cap charge bounds shaCost prompts
  obtain ⟨width,paid,_⟩ := recoveryWidth_spec driver transactions pool B
  exact interactive_funds_D4 dc lc D d ContractAny ContractReserve cellBytes1 refBytes borrow deref
    choose update n state padding projectTx B Q B positive (le_refl _) g pool token system
    cellLamports hChunks rows before after natives Q_P K width path shaCost prompts hSeq
    source segments hNatRent hNatInit indices (fun H => (paid H).1) charge

#print axioms submission_bounds
#print axioms layout_bounds
#print axioms loaded_implies_layout_cap
#print axioms wire_funds_D4
end AspisE2E.PortH.G3
