import E2EHarvestFunds
import E2EHarvestBatch
import E2EPortHG1MorningProjectedDeposits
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

theorem pool_count_eq (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    (committedRoots ts).filter (atProgram pool) = committedPoolRoots pool ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : t.1.committed <;>
      simp [committedRoots, committedPoolRoots, h, List.filter_append] at ih ⊢ <;> exact ih

variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

local notation "Ledger" => MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows

def collisionRun (masters : List Ledger) (sample : CampaignSample) :=
  runP (campaignProgram (masters.map fun L => L.toNoG2.toNoG4) sample.1
    (point D d adv kV sample.1 sample.2))

def collisionHit (masters : List Ledger) (K : Nat) (sample : CampaignSample) : Prop :=
  (collisionRun masters sample).1.length ≤ 69 * K ∧
  ∃ e ∈ (collisionRun masters sample).2, found e

def recoveryRun (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    (s : CampaignSample) :=
  let views := masters.map fun L => actualMasterProjection ContractAny borrow deref
    L.toNoG2.toNoG4 (ts s.1) s.1
  eval s.1 (replayAndFind D d adv kV (productionDeposits pool (ts s.1) views) s.2
    (steps s.1) (own s.1))

#print axioms pool_count_eq

theorem searches_cover
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    (Q Q_P K : Nat) (sample : CampaignSample)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (ownBound : own sample.1 ≤ Q_P)
    (poolBound : (poolRows (steps sample.1)).length ≤ K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    (nd : ∀ m, (AspisSequenceInvariants.PoolSeq4.committedNullifiersForMaster pool m (ts sample.1)).Nodup)
    (suffix : ∀ L ∈ masters, ∃ pre, ts sample.1 = pre ++ (L.initTx sample.1 :: L.rest sample.1))
    (ext : ∀ L ∈ masters, L.extW = extWOf D d adv kV (L.toNoG2.toNoG4.events ContractAny borrow deref))
    (good : ¬ BadExtractV D d adv kV sample.1 sample.2) :
    let run := recoveryRun ContractAny borrow deref masters ts steps own
    (run sample).1.length ≤ Q + 2696 * kV ∧
    (∃ out charge, (run sample).2 = .ok (out, charge) ∧ Sound out ∧
      charge + (collisionRun masters sample).1.length ≤ Q_P + 7755 * K) ∧
    (∀ e ∈ (collisionRun masters sample).2, found e → GlobalPoseidon2Collision) ∧
    ∀ L ∈ masters, utxoConservationBad (L.toNoG2.toNoG4.events ContractAny borrow deref)
      L.extW sample.1 sample.2 →
      collisionHit masters K sample ∨ FindsZero (fun s => (run s).2) sample := by
  let project := fun L : Ledger => L.toNoG2.toNoG4
  have suffix' : ∀ L ∈ masters.map project, ∃ pre,
      ts sample.1 = pre ++ (L.initTx sample.1 :: L.rest sample.1) := by
    intro L mem
    obtain ⟨R, hr, rfl⟩ := List.mem_map.mp mem
    exact suffix R hr
  have ext' : ∀ L ∈ masters.map project,
      L.extW = extWOf D d adv kV (L.events ContractAny borrow deref) := by
    intro L mem
    obtain ⟨R, hr, rfl⟩ := List.mem_map.mp mem
    exact ext R hr
  obtain ⟨sha, out, charge, ran, cost, sound, covers⟩ :=
    replayAndFind_for_projected_masters D d ContractAny adv kV Q dc lc cellBytes1 refBytes
      borrow deref pool token system cellBytes cellLamports (masters.map project) ts sample
      suffix' ext' (steps sample.1) (own sample.1) Q_P K ownBound poolBound rootBound hkV hChunks budget
  obtain ⟨bound, valid, complete⟩ := campaign_search ContractAny borrow deref hChunks sample.1
    sample.2 good (ts sample.1) (masters.map project)
    (by
      intro L hl
      obtain ⟨pre, he⟩ := suffix' L hl
      exact ⟨pre, he.symm⟩)
    (by
      intro L hl
      obtain ⟨pre, he⟩ := suffix' L hl
      have n := nd L.master
      rw [he] at n
      exact nodup_forMaster_suffix pool L.master pre _ n) ext'
  rw [pool_count_eq] at bound
  have cap : (collisionRun masters sample).1.length ≤ 69 * K :=
    bound.trans (Nat.mul_le_mul_left _ rootBound)
  simp only [List.map_map, Function.comp_def] at sha ran
  refine ⟨sha, ⟨out, charge, ran, sound, by omega⟩, ?_, ?_⟩
  · exact valid
  · intro L hl bad
    have mem : project L ∈ masters.map project := List.mem_map.mpr ⟨L, hl, rfl⟩
    rcases complete (project L) mem bad with zero | hit
    · obtain ⟨p, hp⟩ := (covers _ mem).zero zero
      exact .inr ⟨out, charge, p, ran, hp⟩
    · exact .inl ⟨cap, hit⟩

#print axioms searches_cover
end AspisE2E.PortH.G3
