import E2EHarvestLiveWork
import E2EHarvestDynamic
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



open AspisE2E.HarvestTransport (wideProgram wide_transfer campaign_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation

open AspisE2E.PortH.G1.GhostReplay
theorem trace_ids_samples {dc : DataCells} {lc : LamportCells}
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (ids : List MasterID) (ts : (Bytes → State) → List ObservedTransaction13)
    (spent : (Bytes → State) → Nat)
    (Q Q_P K : Nat) (sample : CampaignSample)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv sample.1 kV [] [] ≤ Q)
    (spentBound : spent sample.1 ≤ Q_P + 64 * K)
    (rootBound : (committedPoolRoots pool (ts sample.1)).length ≤ K)
    (hkV : kV ≤ K)
    :
    let run := traceRun D d adv kV (Q_P + 7844 * K) pool ids ts spent
    (run sample).1.length ≤ Q + 2696 * kV ∧
    ∃ out, (run sample).2 = .ok out ∧ spent sample.1 ≤ out.charge ∧ out.charge ≤ Q_P + 7844 * K ∧
      Sound out.hits ∧ (out.collision → GlobalPoseidon2Collision) := by
  let events := traceDeposits pool ids (ts sample.1)
  let empty : PoolSteps (oracleSpec dc lc sample.1) Unit := []
  have dep := (productionDeposits_committed_budget pool (ts sample.1)
    (ids.map (fromTrace pool (ts sample.1)))).trans rootBound
  obtain ⟨sha, hits, charge, ran, bound, sound, _⟩ :=
    replayAndFind_shared D d adv kV Q events sample dc lc empty (spent sample.1)
      (Q_P + 64*K) K spentBound (Nat.zero_le _) dep hkV ContractAny hChunks budget
  obtain ⟨log, out, retained, orig, _⟩ :=
    replayAndFindRetaining_exact D d ContractAny adv kV sample events empty (spent sample.1)
  have result := Result.ok_injective (orig.symm.trans ran)
  have source : traceSource D d adv kV events sample.2 (spent sample.1) =
      replayAndFindRetaining D d adv kV events sample.2 empty (spent sample.1) :=
    trace_source_exact D d adv kV events sample.2 empty (spent sample.1)
  have safe := trace_sound (Q_P + 7844 * K) hits charge pool ids
    (ts sample.1) out.cache sound (by omega)
  have lower : spent sample.1 ≤ charge := by
    obtain ⟨cache, resolved, _⟩ := recoveryCache_exact D d adv kV sample
    have prior := retained
    rw [← source] at prior
    simp only [traceSource, eval_bind, eval, replay_campaign D d ContractAny adv sample.1 kV,
      resolved, bind_ok] at prior
    have eq := Result.ok_injective prior
    rw [← eq] at result
    have amount := congrArg Prod.snd result
    change (traceCheck events cache (spent sample.1)).2 = charge at amount
    rw [← amount]
    simp only [traceCheck]
    omega
  dsimp only [events] at source retained log
  simp only [traceRun, traceFinder, source, eval_bind, eval, List.append_nil, retained, bind_ok, result]
  exact ⟨by rw [log]; exact sha, _, rfl, lower.trans (Nat.le_add_right _ _), safe.1, sound, safe.2⟩

#print axioms trace_ids_samples
end AspisE2E.PortH.G3

namespace AspisE2E.PortH.G3

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Stage2 AspisBlitzRustCampW2 AspisE2E.Assembly.DS.PortS
open AspisContracts.CoreSliceIteratorModel (FieldView2)
open AspisRefine AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisSequenceInvariants.NativeBounds32
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortStoredExperimentC4
open AspisE2E.CampaignConservation AspisE2E.F16HostParam AspisE2E.OracleRow
open AspisE2E.PortH AspisE2E.PortH.G4 AspisE2E.PortH.G2
open AspisE2E.PortH.L5
open AspisE2E.PortH.Night.AttemptedCalls AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1.SourcePoolSteps AspisE2E.PortH.G1.FullAttempt
open AspisE2E.PortH.G1.DepositOccurrences
open AspisE2E.PortH.G1.SourceObservation
open AspisE2E.PortH.G1.ReachedCharge (reachedPrecharge)
open AspisE2E.DriverReplay (wins project)

variable {D : LiteralByteProtocol.Decoder} {d : Input}
    {adv : Adversary Bytes State EntryContext} {kV : Nat}
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8}
    {pool token system : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : ∀ H, DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

local notation "Ledger" => MasterLedgerNoG3Z D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports rows


open AspisBlitzRustFinal
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.ZeroRecovery
open AspisE2E.PortH.G1.NoteOwnerCollision AspisE2E.PortH.G1.GhostReplay
open AspisE2E.HarvestCache (runP)
attribute [local irreducible] R0P.poseidonPermutation

open AspisE2E.Interactive AspisBlitzRustConvW5
open AspisV8R19.OracleProgramOps (eval_bind)

theorem live_ids_work {R S : Type}
    (flow : Flow S) (n : Nat) (s : S)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (transactions : R → List ObservedTransaction13) (padding : EntryContext)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (Q Q_P K : Nat)
    (advEq : adv = live flow padding n s Q)
    (ids : List MasterID) (hkV : kV ≤ K)
    (sample : CampaignSample)
    (aligned : ticks (eval sample.1 driver).2 = timeline flow sample.1 (rustVerdict sample.1) n s)
    (cap : ticksCost (ticks (eval sample.1 driver).2) ≤ Q)
    (roots : (committedPoolRoots pool (transactions (eval sample.1 driver).2)).length ≤ K)
    (env : Fin (observedPoolAttempts pool (transactions (eval sample.1 driver).2)).length → InvocationSyscalls7)
    (own : Nat)
    (paidRows : sourcePrefixWithin (oracleSpec dc lc sample.1) pool
      (transactions (eval sample.1 driver).2) env own (Q_P + 284*K)) :
    liveWorkAt dc lc driver ticks transactions padding D d kV Q_P K pool ids
      sample env own := by
  subst adv
  obtain ⟨view, source, exactRows, paid⟩ := paidRows
  let ts := fun H => transactions (eval H driver).2
  let r := eval sample.1 (receipt padding D d kV driver ticks)
  obtain ⟨same,post,eq,bound⟩ := receipt_exact flow padding n s D d kV Q ContractAny
    driver ticks sample.1 aligned cap
  obtain ⟨_,out,ran,low,high,sound,_⟩ := trace_ids_samples (D:=D) (d:=d) (dc:=dc) (lc:=lc) (pool:=pool) ContractAny borrow deref hChunks
    ids ts (fun _ => Q_P + 64*K) Q Q_P K sample
    (live_budget flow padding n s kV Q sample.1) (Nat.le_refl _) roots hkV
  have done : DriverReplay.finish D sample.2 Q_P K pool ids (transactions r.2.1) r.2.2 = .ok out :=
    (live_finish flow padding n s D d kV Q Q_P K driver ticks transactions
      pool ids ContractAny sample aligned cap).trans ran
  have valid := live_returned padding D d kV Q_P K driver ticks transactions
    pool ids sample out done sound
  refine ⟨⟨post,?_,bound⟩,out,done,valid.1,valid.2,view,source,exactRows,?_,?_⟩
  · simpa only [liveReport, eval_bind, eval, List.append_nil] using eq
  · exact congrArg (fun x => transactions x.1) same
  unfold DriverReplay.finish at done
  obtain ⟨cache,cached,h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ done
  refine ⟨cache,cached,?_⟩
  have amount := congrArg JointResult.charge (Result.ok_injective h)
  dsimp only [traceResult, traceCheck, rowsFromCache] at amount
  dsimp only [r, rowsFromCache] at amount ⊢
  constructor <;> omega

#print axioms live_ids_work
end AspisE2E.PortH.G3
