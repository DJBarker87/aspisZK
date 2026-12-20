import E2EHarvestStrictBudget
import E2EHarvestWeightedWork
import E2EHarvestConcreteSolvency
import E2EHarvestReportWork
import E2EHarvestReportProbability
import E2EHarvestIndexedCampaign
import E2EHarvestConcreteTx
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

/-- The reduction and sample accounting precede both computational
inequalities. Only the final numerical corollary uses those inequalities. -/
theorem campaign_funds_reduction_D4 {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (padding : EntryContext)
    (projectTx : List VisibleCall → List ObservedTransaction13)
    (kV Q kP : Nat)
    (caps : ∀ H : Bytes → State,
      let fs := (eval H (canonicalShaCampaign dc lc select step n state [])).2
      (fs.map (fun f => f.own.length)).sum ≤ Q ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) (Q_P K : Nat) (hkV : kV ≤ K) (hK : 1 ≤ K) :
    let transactions := visibleTransactions projectTx
    let driver := canonicalShaCampaign dc lc select step n state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let ts := fun H => transactions (eval H driver).2
    let T := jointDomain driver contexts padding D d kV
    ∀
    (hSeq : ∀ H, Transactions13 (ts H) (before H) (after H))
    (source : ∀ H, ∀ t ∈ ts H, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      (rows H).createExecute (rows H).unsigned (rows H).signed (rows H).verifier
      (rows H).writePost (rows H).lamportPost t)
    (segments : ∀ H,
      let stream := (eval H (shaCampaign dc lc select step n state [])).2.map ShaFrame.visible
      ∃ logs, List.Forall₂ (segmentOK system pool) (projectTx stream) logs ∧ logs.flatten = stream)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (indices : List (SourceIndex dc lc pool token system (cellBytes1 ∘ dc) cellLamports rows ts))
    (rootBound : ∀ H, (committedPoolRoots pool (ts H)).length ≤ K),
    let link := fun H t ht => concrete_tx (rows H) (source H t ht)
      (frame_from_segments select step n state projectTx (segments H) t ht)
    let hShared := fun H t ht => (link H t ht).1
    let facts := fun H t ht => (link H t ht).2.1
    let make := indexedLedger dc lc D d ContractAny cellBytes1 refBytes borrow deref adv kV
      pool token system (cellBytes1 ∘ dc) cellLamports rows before after ts
      hSeq hShared facts (by
        intro H t ht hc r hr env
        apply identify_any_slot (H := H) (env := env) r select step n state padding D d kV (caps H).2.2
        obtain ⟨logs, paired, flat⟩ := segments H
        have same := (canonicalShaCampaign_trace dc lc select step H n state []).1
        rw [← same] at paired flat
        have delivery := (segment_history paired).2.1
        rw [flat] at delivery
        exact ordered_success delivery ht hc hr)
    let masters := indices.map (fun i => (make i).val)
    let p := report driver contexts transactions padding D d kV Q_P K pool (staticIDs masters)
    (∀ (sample : CampaignSample) env own,
      sourcePrefixWithin (oracleSpec dc lc sample.1) pool (ts sample.1) env own (Q_P + 284*K) →
      reportWorkAt dc lc driver contexts transactions padding D d kV
        (Q + 2*kP + 1585*kV) Q_P K pool (staticIDs masters) sample env own (Q_P + 8064*K)) ∧
    (∀ H, ∀ m : solana_pubkey.Pubkey,
      (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts H)).Nodup) ∧
    (∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (after H nv.vaultKey) ∧
      nv.rentMin ≤ (after H nv.vaultKey).copied_lamports.val) ∧
    (∀ H coins,
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) H coins →
      (BadExtractV D d adv kV H coins ∨ reports p Report.collides (H,coins)) ∨
        reports p Report.opens (H,coins)) ∧
    (∀ w, (∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
        ownReads V id adv H kV [] [] ≤ w) →
    campaignMass T g
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) ≤
      exactSoundCost w kV + reportProbability p Report.collides + reportProbability p Report.opens ∧
      ∀ submissions : Nat, 1 ≤ submissions → kV ≤ submissions → K ≤ 260 * submissions →
        w ≤ Q + 11 * submissions →
        reportProbability p Report.collides ≤ epsP2Coll (Q_P + 8064*K) →
        reportProbability p Report.opens ≤ epsZeroPreimage (Q_P + 8064*K) →
    campaignMass T g
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) ≤
      ((Q : ℚ) + (Q_P : ℚ) + (submissions : ℚ)) / (2 : ℚ)^100) ∧
    campaignMass T g
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) ≤
      epsSoundSlack (Q + 2*kP + 1585*kV) K + reportProbability p Report.collides +
        reportProbability p Report.opens ∧
    (reportProbability p Report.collides ≤ epsP2Coll (Q_P + 8064*K) →
     reportProbability p Report.opens ≤ epsZeroPreimage (Q_P + 8064*K) →
    campaignMass T g
      (E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
        pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters) ≤
      (((Q + 2*kP + 1585*kV : Nat) : ℚ) + (Q_P : ℚ) + (K : ℚ)) / (2 : ℚ)^100) := by
  intro transactions driver contexts adv ts T hSeq source segments hNatRent hNatInit indices
    rootBound link hShared facts make masters p

  have size (H : Bytes → State) : (eval H driver).1.length ≤ Q + 2*kP + 1585*kV := by
    obtain ⟨a,b,c⟩ := caps H
    exact (canonicalShaCampaign_invocation_cost dc lc select step H n state []).2.trans
      (Nat.add_le_add (Nat.add_le_add a (Nat.mul_le_mul_left 2 b)) (Nat.mul_le_mul_left 1585 c))
  have cert : ∀ L ∈ masters, (∀ H, ∃ pre, ts H = pre ++ (L.initTx H :: L.rest H)) ∧
      L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref) := by
    intro L hL
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
    exact (make i).property

  obtain ⟨nd, solv⟩ := concrete_solvency dc lc D d cellBytes1 select step n state
    padding projectTx kV Q kP caps pool token system cellLamports rows before after natives
    hSeq source segments hNatRent hNatInit
  have hNatCov : ∀ H coins, NativePayoutBad D d adv kV pool ts before after natives H coins →
      BadExtractV D d adv kV H coins := by
    rintro H coins ⟨nv, hnv, hB⟩
    by_contra hNo
    apply hB
    obtain ⟨ixDs, hCls, hShape, hRent, hMap, hFlat⟩ := solv nv hnv H
    exact ⟨ixDs, hCls, hShape, hRent, hMap, hFlat,
      AspisE2E.FaithfulJoin.multiIx33_flatten_debits_backed ContractAny
        (fun r hr => shadow_reply_eq' _ _ adv H kV [] [] [] r hr) hNo hCls⟩

  let q := Q + 2*kP + 1585*kV
  have budget := fun H => driver_budget driver contexts padding kV q H (size H)
  let bad := E2EFundsBadNativeNoG3Z D d ContractAny adv kV dc lc cellBytes1 refBytes borrow deref
    pool token system (cellBytes1 ∘ dc) cellLamports rows ts before after natives masters
  have cover : ∀ H coins, bad H coins →
      (BadExtractV D d adv kV H coins ∨ reports p Report.collides (H,coins)) ∨
        reports p Report.opens (H,coins) := by
    intro H coins lost
    by_cases hx : BadExtractV D d adv kV H coins
    · exact .inl (.inl hx)
    unfold bad at lost
    rw [E2EFundsBadNativeNoG3_iffZ] at lost
    rcases lost with nat | ⟨L,hl,fail⟩
    · exact .inl (.inl (hNatCov H coins nat))
    have roots := rootBound H
    have find := trace_cover ContractAny borrow deref hChunks masters ts (fun _ => Q_P + 64*K)
      q Q_P K (H, coins) (budget H) (Nat.le_refl _) roots hkV (nd H)
      (fun R hr => (cert R hr).1 H) (fun R hr => (cert R hr).2) hx
    have run := DriverReplay.run_exact driver contexts transactions padding D d ContractAny
      kV Q_P K pool (staticIDs masters) (H,coins)
    obtain ⟨_, _, co, ze, _⟩ := report_from_roots driver contexts transactions padding
      ContractAny borrow deref hChunks q Q_P K (H,coins) (size H) rfl masters hkV roots
    rcases find L hl fail with ⟨out,ok,_,hit⟩ | ⟨out,ok,_,hit⟩
    · exact .inl (.inr (co.mpr ⟨out, (congrArg Prod.snd run).trans ok, hit⟩))
    · exact .inr (ze.mpr ⟨out, (congrArg Prod.snd run).trans ok, hit⟩)
  have liftBound (x : ℚ) (hx : campaignMass T g (BadExtractV D d adv kV) ≤ x) :
      campaignMass T g bad ≤ x +
      reportProbability p Report.collides + reportProbability p Report.opens := by
    refine (campaignMass_mono T g cover).trans ?_
    apply (campaignMass_union_le T g
      (fun H c => BadExtractV D d adv kV H c ∨ reports p Report.collides (H,c))
      (fun H c => reports p Report.opens (H,c))).trans
    refine add_le_add ?_ (report_probability_exact driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) Report.opens g).le
    apply (campaignMass_union_le T g (BadExtractV D d adv kV)
      (fun H c => reports p Report.collides (H,c))).trans
    exact add_le_add hx (report_probability_exact driver contexts transactions
        padding D d kV Q_P K pool (staticIDs masters) Report.collides g).le
  have bound := liftBound (epsSoundSlack q K)
    ((AspisE2E.PortH.Night.badExtract_slack_on_superset D d ContractAny
      ContractReserve adv kV q budget T (fun _ h => Finset.mem_union_left _ h) g).trans
      (epsSoundSlack_mono_k q hkV hK))
  refine ⟨fun sample => weighted_work driver contexts transactions padding ContractAny borrow deref
      hChunks _ Q_P K size rfl masters hkV sample (rootBound sample.1), nd, ?_, cover, ?_, bound, ?_⟩
  · intro nv hn H
    obtain ⟨_, _, shape, rent, _⟩ := solv nv hn H
    exact ⟨shape, rent⟩
  · intro w reads
    have sharp := liftBound (exactSoundCost w kV)
      (badExtract_exact_on_superset D d ContractAny ContractReserve adv kV w reads T
        (fun _ h => Finset.mem_union_left _ h) g)
    refine ⟨sharp, ?_⟩
    intro submissions positive count batch replay coll zero
    exact exact_budget positive (campaignMass_le_one _ _ _)
      (sharp.trans (add_le_add (add_le_add (le_refl _) coll) zero)) replay count (by omega)
  intro coll zero
  have result : campaignMass T g bad ≤ e2eBoundSlack q Q_P K :=
    bound.trans (add_le_add (add_le_add (le_refl _) coll) zero)
  exact le_D4_of_le_slack _ _ _ (campaignMass_le_one _ _ _) result hK

#print axioms campaign_funds_reduction_D4
end AspisE2E.PortH.G3
