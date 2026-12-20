import E2EHarvestCampaign
import E2EPortHG1MorningWitnessCache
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
variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

local notation "Ledger" => MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)

structure JointResult where
  hits : RecoveryHits
  evidence : List HarvestCache.Evidence
  charge : Nat

def useRetained (masters : List Ledger) (H : Bytes → State) (out : RetainedRecovery) :
    JointResult :=
  let v := runP (campaignProgram (masters.map fun L => L.toNoG2.toNoG4) H
    (pointFromCache H out.runs out.cache))
  ⟨out.result.1, v.2, out.result.2 + v.1.length⟩

def jointRun (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    (s : CampaignSample) : View Bytes State (Result JointResult) :=
  let views := masters.map fun L => actualMasterProjection contract borrow deref
    L.toNoG2.toNoG4 (ts s.1) s.1
  let source := replayAndFindRetaining D d adv kV
    (productionDeposits pool (ts s.1) views) s.2 (steps s.1) (own s.1)
  eval s.1 (AspisV8R19.OracleProgramOps.bind source fun result =>
    .done (do
      let out ← result
      .ok (useRetained masters s.1 out)))


theorem joint_exact (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (masters : List Ledger) (ts : (Bytes → State) → List ObservedTransaction13)
    (steps : ∀ H, PoolSteps (oracleSpec dc lc H) Unit) (own : (Bytes → State) → Nat)
    (s : CampaignSample) :
    let old := recoveryRun contract borrow deref masters ts steps own s
    let joined := jointRun contract borrow deref masters ts steps own s
    let search := collisionRun masters s
    joined.1 = old.1 ∧ ∀ hits charge, old.2 = .ok (hits, charge) →
      joined.2 = .ok ⟨hits, search.2, charge + search.1.length⟩ := by
  let views := masters.map fun L => actualMasterProjection contract borrow deref
    L.toNoG2.toNoG4 (ts s.1) s.1
  obtain ⟨log, out, retained, orig, _, _, _, pointwise⟩ :=
    replayAndFindRetaining_exact D d contract adv kV s
      (productionDeposits pool (ts s.1) views) (steps s.1) (own s.1)
  have sel : pointFromCache s.1 out.runs out.cache = point D d adv kV s.1 s.2 := funext pointwise
  dsimp only [jointRun, recoveryRun, collisionRun]
  dsimp only [views] at log retained orig
  simp only [eval_bind, eval, List.append_nil, retained]
  refine ⟨log, ?_⟩
  intro hits charge he
  have result := Result.ok_injective (orig.symm.trans he)
  simp only [bind_ok]
  unfold useRetained
  rw [sel, result]

#print axioms joint_exact

def jointHit (run : CampaignSample → View Bytes State (Result JointResult))
    (limit : Nat) (event : JointResult → Prop) (s : CampaignSample) : Prop :=
  ∃ out, (run s).2 = .ok out ∧ out.charge ≤ limit ∧ event out

def JointResult.collision (out : JointResult) : Prop := ∃ e ∈ out.evidence, found e
def JointResult.zero (out : JointResult) : Prop := ∃ p, out.hits.zero = some p

theorem joint_cover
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
    let run := jointRun ContractAny borrow deref masters ts steps own
    (run sample).1.length ≤ Q + 2696 * kV ∧
    (∃ out, (run sample).2 = .ok out ∧ out.charge ≤ Q_P + 7755 * K ∧
      Sound out.hits ∧ (out.collision → GlobalPoseidon2Collision)) ∧
    ∀ L ∈ masters, utxoConservationBad (L.toNoG2.toNoG4.events ContractAny borrow deref)
      L.extW sample.1 sample.2 →
      jointHit run (Q_P + 8064 * K) JointResult.collision sample ∨
      jointHit run (Q_P + 8064 * K) JointResult.zero sample := by
  obtain ⟨sha, ⟨hits, charge, ran, sound, cost⟩, valid, covers⟩ :=
    searches_cover ContractAny borrow deref hChunks masters ts steps own Q Q_P K sample
      budget ownBound poolBound rootBound hkV nd suffix ext good
  obtain ⟨tape, finish⟩ := joint_exact ContractAny borrow deref masters ts steps own sample
  have output := finish _ _ ran
  have cap : charge + (collisionRun masters sample).1.length ≤ Q_P + 8064 * K := by omega
  refine ⟨by rw [tape]; exact sha, ⟨_, output, cost, sound, ?_⟩, ?_⟩
  · rintro ⟨e, mem, h⟩
    exact valid e mem h
  · intro L mem bad
    rcases covers L mem bad with ⟨_, hit⟩ | ⟨other, bill, p, found, hp⟩
    · exact .inl ⟨_, output, cap, hit⟩
    · have eq := congrArg Prod.fst (Result.ok_injective (found.symm.trans ran))
      change other = hits at eq
      subst other
      exact .inr ⟨_, output, cap, p, hp⟩

#print axioms joint_cover
end AspisE2E.PortH.G3
