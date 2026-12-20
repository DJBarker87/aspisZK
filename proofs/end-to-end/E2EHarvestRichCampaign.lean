import E2EHarvestPeak
import E2EHarvestRichWire
import E2EHarvestRichWork
import E2EHarvestRichSolvency
import E2EHarvestAttemptWork
import E2EHarvestReceiptSolvency
import E2EHarvestQuotaWork
import E2EHarvestLiveCampaign
import E2EHarvestRosterBad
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
Each world uses its own ledger witness. Only the labelled driver is suitable for the mass bound. -/
theorem rich_funds_pointwise {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (choose : S → ShaHistory → Selection (ShaCall Unit))
    (update : S → (c : ShaCall Unit) → c.Answer → QueryProgram S)
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (Q B : Nat)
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
    let flow := Rich.nextFlow (Rich.prepare dc lc) (driverSelector choose) (driverUpdate update)
    let initial : S × ShaHistory := (state,[])
    let ticks := List.map (frameTick prep)
    let adv := fun H => Rich.atWorld H (Rich.live flow padding n initial (Q + 11*B))
    let ts := fun H => transactions (eval H driver).2
    ∀
    (reads : ∀ H, (submitTrace dc lc R0P.poseidonPermutation choose update H n state []).reads.length ≤ Q)
    (slots : ∀ H, (submitTrace dc lc R0P.poseidonPermutation choose update H n state []).slots.length ≤ B)
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (source : ∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (coverage : ∀ H, receiptCoverage pool (ts H) ((eval H driver).2.map ShaFrame.visible))
    (balance : ∀ H, ∀ nv ∈ natives, ∀ t ∈ ts H, t.1.committed = true →
      balanceFootprint system nv.vaultKey t)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (perms : ∀ H, (submitTrace dc lc R0P.poseidonPermutation choose update H n state []).perms.length ≤ Q_P),
    let W := attemptPeak driver transactions pool B
    let p := quotaReport padding D d B Q_P driver ticks transactions pool
    (∀ sample : CampaignSample,
      let run := eval sample.1 (countedCampaign dc lc R0P.poseidonPermutation choose update n state [])
      eval sample.1 driver = (run.1,run.2.1) ∧ run.2.2.length ≤ Q_P ∧
      let used := localWidth B pool (ts sample.1)
      used ≤ K ∧
      eval sample.1 (p sample.2) =
        eval sample.1 (quotaLive padding D d B Q_P used driver ticks transactions
          pool (Reached.roster pool (ts sample.1)) sample.2) ∧
      attemptCost pool B (ts sample.1) ≤ W ∧
      ∀ env,
      attemptWorkAt dc lc driver ticks transactions padding D d B Q_P used pool (Reached.roster pool (ts sample.1))
        sample env run.2.2.length) ∧
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H m mb first pre tail, ts H = pre ++ first :: tail →
      SourceStart dc lc H pool token system m mb (cellBytes1 ∘ dc) cellLamports (rows H) first →
      ∃ L : Reached.PathLedger D d (adv H) B dc lc cellBytes1 pool token system
          (cellBytes1 ∘ dc) cellLamports H,
        L.master = m ∧ L.masterBytes = mb ∧ L.initTx = first ∧ L.rest = tail ∧
        L.before = first.1.before ∧ L.after = after H ∧
        ∀ coins, utxoConservationBad (L.events ContractAny borrow deref)
          (extWOf D d (adv H) B (L.events ContractAny borrow deref)) H coins →
          rosterBad D d ContractAny (adv H) B dc lc cellBytes1 refBytes borrow deref
            pool token system (cellBytes1 ∘ dc) cellLamports ts before after natives H coins) ∧
    (∀ H coins,
      (rosterBad D d ContractAny (adv H) B dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports ts before after natives) H coins →
      (AspisBlitzRustEmb.rustFails D d
        (Rich.runs flow padding n initial B (Q + 11*B)
          (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) H) coins ∨
        reports p collisionIssued (H,coins)) ∨
        reports p zeroIssued (H,coins)) := by
  intro transactions driver K contexts prep flow initial ticks adv ts reads slots hSeq source coverage balance
    hNatRent hNatInit perms W p
  obtain ⟨hB,upper,_⟩ := recoveryWidth_spec driver transactions pool B
  have topBound := fun H => (upper H).1
  have charge := fun H => (submission_projection dc lc choose update H n state).2.2.trans_le (perms H)
  let proof := fun H => Rich.wire_shadow dc lc D d ContractAny choose update n state padding Q B
    (Q + 11*B) (by omega) H (reads H) (slots H)
  let aligned := fun H => Rich.full_alignment (driverSelector choose) (driverUpdate update) dc lc H n state []
  let cost : ∀ H, ticksCost (ticks (eval H driver).2) ≤ Q + 11*B :=
    fun H => (proof H).2.1.trans (by omega)
  let kept : ∀ H, (contexts (eval H driver).2).Sublist
      ((campaignRunsV D d (adv H) B H).map Submission.context) := by
    intro H
    unfold adv
    rw [Rich.point_runs flow padding n initial D d B (Q + 11*B) ContractAny]
    exact (proof H).2.2.1
  let link := fun H t ht => concrete_tx (rows H) (source H t ht)
    (frame_from_coverage (driverSelector choose) (driverUpdate update) n state projectTx (coverage H) t ht)
  let hShared := fun H t ht => (link H t ht).1
  let facts := fun H t ht => (link H t ht).2.1
  let identify : ∀ H, ∀ t ∈ ts H, t.1.committed = true → ∀ r ∈ t.1.instructions, ∀ env,
      RootCallIdentifiedAt dc lc H (campaignRunsV D d (adv H) B H) env pool r := by
      intro H t ht hc r hr env
      apply identify_any_slot_live (H := H) (env := env) r (driverSelector choose) (driverUpdate update) n state padding (kept H)
      exact covered_success (coverage H) ht hc hr
  let useAt := fun H => localWidth B pool (ts H)
  have paid : ∀ H, (topPool pool (ts H)).length ≤ useAt H ∧
      (committedPoolRoots pool (ts H)).length ≤ useAt H := fun H =>
    ⟨le_max_right _ _, (marker_account pool _).2.2.length_le.trans (le_max_right _ _)⟩
  have floor : ∀ H, B ≤ useAt H := fun _ => le_max_left _ _
  obtain ⟨nd, solv⟩ := world_solvency dc lc D d cellBytes1 (driverSelector choose) (driverUpdate update) n state
    padding projectTx adv B pool token system cellLamports rows before after natives
    kept hSeq source coverage balance hNatRent hNatInit
  have hNatCov : ∀ H coins, NativePayoutBad D d (adv H) B pool ts before after natives H coins →
      BadExtractV D d (adv H) B H coins := by
    rintro H coins ⟨nv, hnv, hB⟩
    by_contra hNo
    apply hB
    obtain ⟨ixDs, hCls, hShape, hRent, hMap, hFlat⟩ := solv nv hnv H
    exact ⟨ixDs, hCls, hShape, hRent, hMap, hFlat,
      AspisE2E.FaithfulJoin.multiIx33_flatten_debits_backed ContractAny
        (fun r hr => shadow_reply_eq' _ _ (adv H) H B [] [] [] r hr) hNo hCls⟩


  let q := Q + 11*B
  have budget := fun H V => Rich.point_budget flow padding n initial q H H V B [] []
  let bad := fun H => rosterBad D d ContractAny (adv H) B dc lc cellBytes1 refBytes borrow deref
    pool token system (cellBytes1 ∘ dc) cellLamports ts before after natives H
  have cover : ∀ H coins, bad H coins →
      (BadExtractV D d (adv H) B H coins ∨ reports p collisionIssued (H,coins)) ∨
        reports p zeroIssued (H,coins) := by
    intro H coins lost
    by_cases hx : BadExtractV D d (adv H) B H coins
    · exact .inl (.inl hx)
    unfold bad at lost
    rcases lost with nat | ⟨L,suffix,fail⟩
    · exact .inl (.inl (hNatCov H coins nat))
    have roots := (paid H).2
    obtain ⟨_,out,ran,_,_,sound,_,find⟩ := Reached.quota_ids_samples (D:=D) (d:=d) (dc:=dc) (lc:=lc)
      (token:=token) (system:=system) (cellBytes:=cellBytes1 ∘ dc) (cellLamports:=cellLamports)
      (adv:=adv H) (kV:=B) (pool:=pool) ContractAny borrow deref hChunks
      (Reached.roster pool (ts H)) ts (fun _ => Q_P + 64*(useAt H)) q Q_P (useAt H) (H, coins) (budget H) (Nat.le_refl _) roots (floor H)
    have same := rich_quota_finish flow padding n initial D d B q Q_P (useAt H) driver ticks transactions
      pool (Reached.roster pool (ts H)) ContractAny (H,coins) (aligned H) (cost H)
    obtain ⟨co,ze⟩ := quota_returned padding D d B Q_P (useAt H) driver ticks transactions
      pool (Reached.roster pool (ts H)) (H,coins) out (same.trans ran) sound
    have evalEq := rich_quota_evaluation flow padding n initial D d B q Q_P driver ticks
      transactions pool ContractAny (H,coins) (aligned H) (cost H)
    have valid := quota_issued padding D d B Q_P driver ticks transactions
      pool (H,coins)
    rw [valid.1,valid.2]
    unfold reports at co ze ⊢
    change (BadExtractV D d (adv H) B H coins ∨
      Report.collides (eval H (quotaReport padding D d B Q_P driver ticks transactions
        pool coins)).2) ∨
      Report.opens (eval H (quotaReport padding D d B Q_P driver ticks transactions
        pool coins)).2
    dsimp only at evalEq
    rw [evalEq]
    rcases find rfl hx L suffix (nd H L.master) fail with hit | hit
    · exact .inl (.inr (co.mpr hit))
    · exact .inr (ze.mpr hit)
  refine ⟨?_, nd, ?_, ?_, ?_⟩
  · intro sample run
    refine ⟨projectedDriver_exact dc lc choose update n state sample.1, charge sample.1, ?_⟩
    intro used
    refine ⟨max_le hB (topBound sample.1), ?_, ?_⟩
    · exact rich_quota_evaluation flow padding n initial D d B q Q_P driver ticks transactions pool
        ContractAny sample (aligned sample.1) (cost sample.1)
    refine ⟨(attemptPeak_spec driver transactions pool B).1 sample.1, ?_⟩
    intro env
    have prefixPaid := AspisE2E.PortH.G1.DispatchBudget.all_attempts_budget
      (oracleSpec dc lc sample.1) pool (ts sample.1) env hChunks _ Q_P (charge sample.1)
    exact rich_attempt_work (D:=D) (d:=d) token system cellLamports flow n initial driver ticks transactions padding ContractAny borrow deref
      hChunks q Q_P used (Reached.roster pool (ts sample.1)) (floor sample.1) sample (aligned sample.1) (cost sample.1) (paid sample.1).2
      _ run.2.2.length prefixPaid
  · intro nv hn H
    obtain ⟨_,_,shape,rent,_⟩ := solv nv hn H
    exact ⟨shape,rent⟩
  · intro H m mb first pre tail split start
    have whole := hSeq H
    rw [split] at whole
    have back : ∀ t ∈ first :: tail, t ∈ ts H := by
      intro t ht
      rw [split]
      exact List.mem_append_right _ ht
    obtain ⟨h⟩ := source_sequence start whole (fun t ht => identify H t (back t ht))
      (fun t ht => hShared H t (back t ht)) (fun t ht => facts H t (back t ht))
    let L : Reached.PathLedger D d (adv H) B dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H :=
      ⟨m,mb,first,tail,first.1.before,after H,h.toNoG2.toNoG4⟩
    exact ⟨L,rfl,rfl,rfl,rfl,rfl,rfl,fun _ lost => .inr ⟨L,⟨pre,split⟩,lost⟩⟩

  · intro H coins lost
    have hits := cover H coins lost
    unfold BadExtractV adv at hits
    rw [Rich.point_runs flow padding n initial D d B (Q + 11*B) ContractAny] at hits
    exact hits

#print axioms rich_funds_pointwise
end AspisE2E.PortH.G3
