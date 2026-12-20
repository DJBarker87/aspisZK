import E2EHarvestMasterAt
import E2EHarvestLiveWork
import E2EPortHG1MorningRootOrder
import E2EHarvestCountedCampaign
import E2EHarvestAbortAccounts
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

/-- Compile a chronological driver into the capped adaptive adversary.
The proof submission budget B and the recovery width K are distinct. -/
theorem interactive_funds_D4 {S : Type}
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
    (kV Q B : Nat) (positive : 1 ≤ B) (count : kV ≤ B)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) (Q_P K : Nat) (hkV : kV ≤ K) :
    let transactions := visibleTransactions projectTx
    let driver := canonicalShaCampaign dc lc (driverSelector choose) (driverUpdate update) n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let prep := sourcePrep dc lc
    let flow := nextFlow prep (driverSelector choose) (driverUpdate update)
    let initial : S × ShaHistory := (state,[])
    let ticks := List.map (frameTick prep)
    let adv := live flow padding n initial (Q + 11*B)
    let ts := fun H => transactions (eval H driver).2
    let T := liveDomain flow padding n initial D d kV (Q + 11*B) driver ticks
    ∀
    (path : ∀ H, AbortPath dc lc (driverUpdate update) H state (eval H driver).2)
    (shaCost : ∀ H, ((eval H driver).2.map (ownAndPrep H)).sum ≤ Q + 11*B)
    (prompts : ∀ H, ((eval H driver).2.map (prompt dc lc H)).sum ≤ kV)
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
    (topBound : ∀ H, (topPool pool (ts H)).length ≤ K)
    (charge : ∀ H, ownCharge dc lc choose update n state H ≤ Q_P),
    let proof := fun H => source_compile_aborts dc lc D d ContractAny H padding (driverSelector choose) (driverUpdate update) n state Q B kV
      (path H) (shaCost H) (prompts H)
    let aligned := fun H => (proof H).1
    let cost := fun H => (proof H).2.1
    let lengths := fun H => (proof H).2.2.1
    let receipts := fun H => (proof H).2.2.2
    let kept := fun H => (receipts H).trans
      (live_entries flow padding n initial D d kV (Q + 11*B) H _ (aligned H) (cost H) (lengths H)).sublist
    let link := fun H t ht => concrete_tx (rows H) (source H t ht)
      (frame_from_segments (driverSelector choose) (driverUpdate update) n state projectTx (segments H) t ht)
    let hShared := fun H t ht => (link H t ht).1
    let facts := fun H t ht => (link H t ht).2.1
    let identify : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions, ∀ env,
        RootCallIdentifiedAt dc lc H (campaignRunsV D d adv kV H) env pool r := by
        intro H t ht hc r hr env
        apply identify_any_slot_live (H := H) (env := env) r (driverSelector choose) (driverUpdate update) n state padding (kept H)
        obtain ⟨logs, paired, flat⟩ := segments H
        have same := (canonicalShaCampaign_trace dc lc (driverSelector choose) (driverUpdate update) H n state []).1
        rw [← same] at paired flat
        have delivery := (segment_history paired).2.1
        rw [flat] at delivery
        exact ordered_success delivery ht hc hr
    let make := indexedLedger dc lc D d ContractAny cellBytes1 refBytes borrow deref adv kV
      pool token system (cellBytes1 ∘ dc) cellLamports rows before after ts
      hSeq hShared facts identify
    let masters := indices.map (fun i => (make i).val)
    let p := localReport padding D d kV Q_P driver ticks transactions pool (staticIDs masters)
    (∀ sample : CampaignSample,
      let run := eval sample.1 (countedCampaign dc lc R0P.poseidonPermutation choose update n state [])
      eval sample.1 driver = (run.1,run.2.1) ∧ run.2.2.length ≤ Q_P ∧
      let used := localWidth kV pool (ts sample.1)
      used ≤ K ∧
      eval sample.1 (p sample.2) =
        eval sample.1 (liveReport padding D d kV Q_P used driver ticks transactions
          pool (staticIDs masters) sample.2) ∧
      ∀ observed, physicalStack pool (ts sample.1) observed →
      liveWorkAt dc lc driver ticks transactions padding D d kV Q_P used pool (staticIDs masters)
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
         utxoConservationBad events (extWOf D d adv kV events) H coins) →
        anyMasterBad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
          pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters H coins) ∧
    (∀ H coins,
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) H coins →
      (anyMasterBad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) H coins) ∧
    (∀ H coins,
      (anyMasterBad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) H coins →
      (BadExtractV D d adv kV H coins ∨ reports p collisionIssued (H,coins)) ∨
        reports p zeroIssued (H,coins)) ∧
    (Poseidon2CR3Bound (campaignMassPair T g) (Q_P + 8064*K) epsP2Coll
        (reports p collisionIssued) →
     NoteCommitmentZeroPreimageBound (campaignMassPair T g) (Q_P + 8064*K) epsZeroPreimage
        (reports p zeroIssued) →
    let mass := campaignMass T g
      (anyMasterBad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters)
    mass ≤ exactSoundCost (Q + 11*B) kV + epsP2Coll (Q_P + 8064*K) +
      epsZeroPreimage (Q_P + 8064*K) ∧
    (permutationRoom (Q + Q_P + B) (Q_P + 8064*K) → mass ≤
      ((Q : ℚ) + (Q_P : ℚ) + (B : ℚ)) / (2 : ℚ)^100)) := by
  intro transactions driver contexts prep flow initial ticks adv ts T path shaCost prompts hSeq source segments
    hNatRent hNatInit indices topBound charge proof aligned cost lengths receipts kept link hShared facts identify make masters p
  let useAt := fun H => localWidth kV pool (ts H)
  have paid : ∀ H, (topPool pool (ts H)).length ≤ useAt H ∧
      (committedPoolRoots pool (ts H)).length ≤ useAt H := fun H =>
    ⟨le_max_right _ _, (marker_account pool _).2.2.length_le.trans (le_max_right _ _)⟩
  have floor : ∀ H, kV ≤ useAt H := fun _ => le_max_left _ _
  have cert : ∀ L ∈ masters, (∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H)) ∧
      L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref) := by
    intro L hL
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
    exact (make i).property

  obtain ⟨nd, solv⟩ := live_solvency dc lc D d cellBytes1 (driverSelector choose) (driverUpdate update) n state
    padding projectTx adv kV pool token system cellLamports rows before after natives
    kept hSeq source segments hNatRent hNatInit
  have hNatCov : ∀ H coins, NativePayoutBad D d adv kV pool ts before after natives H coins →
      BadExtractV D d adv kV H coins := by
    rintro H coins ⟨nv, hnv, hB⟩
    by_contra hNo
    apply hB
    obtain ⟨ixDs, hCls, hShape, hRent, hMap, hFlat⟩ := solv nv hnv H
    exact ⟨ixDs, hCls, hShape, hRent, hMap, hFlat,
      AspisE2E.FaithfulJoin.multiIx33_flatten_debits_backed ContractAny
        (fun r hr => shadow_reply_eq' _ _ adv H kV [] [] [] r hr) hNo hCls⟩


  let q := Q + 11*B
  have budget := fun H V => live_budget flow padding n initial kV q H V
  let bad := anyMasterBad D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
    pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters
  have cover : ∀ H coins, bad H coins →
      (BadExtractV D d adv kV H coins ∨ reports p collisionIssued (H,coins)) ∨
        reports p zeroIssued (H,coins) := by
    intro H coins lost
    by_cases hx : BadExtractV D d adv kV H coins
    · exact .inl (.inl hx)
    unfold bad at lost
    rcases lost with nat | ⟨L,hl,suffix,fail⟩
    · exact .inl (.inl (hNatCov H coins nat))
    have roots := (paid H).2
    have find := trace_cover_any ContractAny borrow deref hChunks masters ts (fun _ => Q_P + 64*(useAt H))
      q Q_P (useAt H) (H, coins) (budget H) (Nat.le_refl _) roots (floor H) (nd H)
      (fun R hr => (cert R hr).1 H) (fun R hr => (cert R hr).2) hx
    obtain ⟨_,out,ran,_,_,sound,_⟩ := trace_all_samples ContractAny borrow deref hChunks
      masters ts (fun _ => Q_P + 64*(useAt H)) q Q_P (useAt H) (H, coins) (budget H) (Nat.le_refl _) roots (floor H)
    have same := live_finish flow padding n initial D d kV q Q_P (useAt H) driver ticks transactions
      pool (staticIDs masters) ContractAny (H,coins) (aligned H) (cost H)
    obtain ⟨co,ze⟩ := live_returned padding D d kV Q_P (useAt H) driver ticks transactions
      pool (staticIDs masters) (H,coins) out (same.trans ran) sound
    have evalEq := local_evaluation flow padding n initial D d kV q Q_P driver ticks
      transactions pool (staticIDs masters) ContractAny (H,coins) (aligned H) (cost H)
    have valid := local_issued padding D d kV Q_P driver ticks transactions
      pool (staticIDs masters) (H,coins)
    rw [valid.1,valid.2]
    unfold reports at co ze ⊢
    change (BadExtractV D d adv kV H coins ∨
      Report.collides (eval H (localReport padding D d kV Q_P driver ticks transactions
        pool (staticIDs masters) coins)).2) ∨
      Report.opens (eval H (localReport padding D d kV Q_P driver ticks transactions
        pool (staticIDs masters) coins)).2
    dsimp only at evalEq
    rw [evalEq]
    rcases find L hl suffix fail with ⟨other,ok,_,hit⟩ | ⟨other,ok,_,hit⟩
    · cases Result.ok_injective (ran.symm.trans ok)
      exact .inl (.inr (co.mpr hit))
    · cases Result.ok_injective (ran.symm.trans ok)
      exact .inr (ze.mpr hit)
  have included := fun H coins =>
    original_bad_included D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
      pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters H coins
      (fun L hl => ⟨(cert L hl).1 H,(cert L hl).2⟩)
  refine ⟨?_, nd, ?_, ?_, included, cover, ?_⟩
  · intro sample run
    refine ⟨projectedDriver_exact dc lc choose update n state sample.1, charge sample.1, ?_⟩
    intro used
    refine ⟨max_le hkV (topBound sample.1), ?_, ?_⟩
    · exact local_evaluation flow padding n initial D d kV q Q_P driver ticks transactions pool
        (staticIDs masters) ContractAny sample (aligned sample.1) (cost sample.1)
    intro observed row
    have depth := nested_of_physical pool (ts sample.1) observed row
    have prefixPaid := source_prefix_of_stack (oracleSpec dc lc sample.1) pool (ts sample.1)
      _ hChunks _ Q_P used (charge sample.1) (paid sample.1).1 depth
    exact live_work flow n initial driver ticks transactions padding ContractAny borrow deref
      hChunks q Q_P used rfl masters (floor sample.1) sample (aligned sample.1) (cost sample.1) (paid sample.1).2
      _ run.2.2.length prefixPaid
  · intro nv hn H
    obtain ⟨_,_,shape,rent,_⟩ := solv nv hn H
    exact ⟨shape,rent⟩
  · intro H L listed first pre tail split start
    exact source_occurrence ContractAny borrow deref ts before after natives masters H L listed
      first pre tail split start (hSeq H) (identify H) (hShared H) (facts H)
  intro coll zero
  have loss := badExtract_exact_on_superset D d ContractAny ContractReserve adv kV q budget T
    (fun _ h => Finset.mem_union_left _ h) g
  refine with_raw_bound (Q := Q) (P := Q_P) (K := K) positive count
    (campaignMass_le_one _ _ _) ?_
  refine (campaignMass_mono T g cover).trans ?_
  apply (campaignMass_union_le T g
    (fun H c => BadExtractV D d adv kV H c ∨ reports p collisionIssued (H,c))
    (fun H c => reports p zeroIssued (H,c))).trans
  refine add_le_add ?_ zero.2.2
  exact (campaignMass_union_le T g (BadExtractV D d adv kV)
      (fun H c => reports p collisionIssued (H,c))).trans
    (add_le_add loss coll.2.2)

#print axioms interactive_funds_D4
end AspisE2E.PortH.G3
