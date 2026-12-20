import E2EHarvestPhysicalStack
import E2EHarvestSubmitted
import E2EHarvestCampaignWork
import E2EPortHG1MorningDriverWork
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


open AspisE2E.PortH.G1.DriverWork
open AspisE2E.PortH.G1.ZeroRecovery (QueryProgram)
attribute [local irreducible] R0P.poseidonPermutation

def driverSelector {S : Type} (choose : S → ShaHistory → Selection (ShaCall Unit))
    (s : S) (q : ShaHistory) := (choose s q).shaProgram R0P.poseidonPermutation

def driverUpdate {S : Type} (update : S → (c : ShaCall Unit) → c.Answer → QueryProgram S)
    (s : S) (c : ShaCall Unit) (a : c.Answer) := (eval R0P.poseidonPermutation (update s c a)).2

/-- The same adaptive run determines the SHA transcript, frames and charged
permutation requests. The cap applies to the actual driver trace on every
oracle, including attempts that fail and the last state update. -/
theorem counted_campaign_funds_reduction_D4 {S : Type}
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
    (kV Q kP Q_P : Nat)
    (charge : ∀ H, ownCharge dc lc choose update n state H ≤ Q_P)
    (caps : ∀ H : Bytes → State,
      let fs := (eval H (projectedDriver dc lc choose update n state)).2
      (fs.map (fun f => f.own.length)).sum ≤ Q ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV)
    (g : Bytes → State)
    (pool token system : solana_pubkey.Pubkey)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (before after : (Bytes → State) → PhysicalAccountState)
    (natives : List NativeVaultSpec) (K : Nat) (hkV : kV ≤ K) (hK : 1 ≤ K) :
    let transactions := visibleTransactions projectTx
    let driver := projectedDriver dc lc choose update n state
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
      let stream := (eval H (shaCampaign dc lc (driverSelector choose) (driverUpdate update) n state [])).2.map ShaFrame.visible
      ∃ logs, List.Forall₂ (segmentOK system pool) (projectTx stream) logs ∧ logs.flatten = stream)
    (hNatRent : ∀ nv ∈ natives, 0 < nv.rentMin)
    (hNatInit : ∀ nv ∈ natives, ∀ H, AspisRefine.NativeSol.NativeVaultShape pool (before H nv.vaultKey) ∧
      nv.rentMin ≤ (before H nv.vaultKey).copied_lamports.val)
    (indices : List (SourceIndex dc lc pool token system (cellBytes1 ∘ dc) cellLamports rows ts))
    (submitted : (Bytes → State) → List solana_instruction.Instruction)
    (ordered : ∀ H, (executedRoots (ts H)).Sublist (submitted H))
    (cap : ∀ H, (submittedPool pool (submitted H)).length ≤ K),
    let link := fun H t ht => concrete_tx (rows H) (source H t ht)
      (frame_from_segments (driverSelector choose) (driverUpdate update) n state projectTx (segments H) t ht)
    let hShared := fun H t ht => (link H t ht).1
    let facts := fun H t ht => (link H t ht).2.1
    let make := indexedLedger dc lc D d ContractAny cellBytes1 refBytes borrow deref adv kV
      pool token system (cellBytes1 ∘ dc) cellLamports rows before after ts
      hSeq hShared facts (by
        intro H t ht hc r hr env
        apply identify_any_slot (H := H) (env := env) r (driverSelector choose) (driverUpdate update) n state padding D d kV (caps H).2.2
        obtain ⟨logs, paired, flat⟩ := segments H
        have same := (canonicalShaCampaign_trace dc lc (driverSelector choose) (driverUpdate update) H n state []).1
        rw [← same] at paired flat
        have delivery := (segment_history paired).2.1
        rw [flat] at delivery
        exact ordered_success delivery ht hc hr)
    let masters := indices.map (fun i => (make i).val)
    let p := report driver contexts transactions padding D d kV Q_P K pool (staticIDs masters)
    (∀ sample : CampaignSample,
      let run := eval sample.1 (countedCampaign dc lc R0P.poseidonPermutation choose update n state [])
      eval sample.1 driver = (run.1, run.2.1) ∧ run.2.2.length ≤ Q_P ∧
      ∀ observed, physicalStack pool (ts sample.1) observed →
      reportWorkAt dc lc driver contexts transactions padding D d kV
        (Q + 2*kP + 1585*kV) Q_P K pool (staticIDs masters) sample
        (poolEnv pool (ts sample.1) observed) run.2.2.length (Q_P + 8064*K)) ∧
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
    submitted ordered cap link hShared facts make masters p
  have paid := fun H => charged_roots pool (ts H) (submitted H) K (ordered H) (cap H)

  have result := campaign_funds_reduction_D4 dc lc D d ContractAny ContractReserve
    cellBytes1 refBytes borrow deref (driverSelector choose) (driverUpdate update) n state padding projectTx kV Q kP caps g
    pool token system cellLamports hChunks rows before after natives Q_P K hkV hK
    hSeq source segments hNatRent hNatInit indices (fun H => (paid H).2)
  constructor
  case right => exact result.2
  intro sample run
  refine ⟨projectedDriver_exact dc lc choose update n state sample.1, charge sample.1, ?_⟩
  intro observed row
  let env := poolEnv pool (ts sample.1) observed
  have depth := nested_of_physical pool (ts sample.1) observed row
  exact result.1 sample env run.2.2.length (source_prefix_of_stack _ pool (ts sample.1) env
    hChunks _ Q_P K (charge sample.1) (paid sample.1).1 depth)

#print axioms counted_campaign_funds_reduction_D4
end AspisE2E.PortH.G3
