import E2EHarvestAllAttempts
import E2EHarvestQuotaReport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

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

/- On every oracle and coin sample the typed report uses the same SHA
history, source attempts, extractor tape and recovery programs. -/
open AspisE2E.PortH.G3.Reached
def attemptWorkAt {R : Type} (dc : DataCells) (lc : LamportCells)
    (driver : Program Bytes State R) (ticks : R → List Tick)
    (transactions : R → List ObservedTransaction13) (padding : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (kV Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (sample : CampaignSample)
    (env : Fin (observedPoolAttempts pool (transactions (eval sample.1 driver).2)).length → InvocationSyscalls7)
    (own : Nat) : Prop :=
    let ts := fun H => transactions (eval H driver).2
    let r := eval sample.1 (receipt padding D d kV driver ticks)
    let ret := eval sample.1 (quotaLive padding D d kV Q_P K driver ticks transactions pool ids sample.2)
    (∃ post, ret.1 = (eval sample.1 driver).1 ++ post ∧ post.length ≤ 2696*kV) ∧
    ∃ out, DriverReplay.quotaFinish D sample.2 Q_P K pool ids (transactions r.2.1) r.2.2 = .ok out ∧
      (ret.2.collides ↔ out.collision) ∧ (ret.2.opens ↔ out.zero) ∧
      ∃ view : FieldView2, ∃ source : Fin (observedPoolAttempts pool (ts sample.1)).length → DispatchPrefixReport,
        (∀ i, RetainedSourceReportAt view (oracleSpec dc lc sample.1) (env i) (source i)
          (observedPoolAttempts pool (ts sample.1))[i.val] ∧
          SourceReportAt (oracleSpec dc lc sample.1) (env i) (source i)
            (observedPoolAttempts pool (ts sample.1))[i.val]) ∧
        let receipt := r.2
        let fromTape := transactions receipt.1
        fromTape = ts sample.1 ∧
        ∃ cache, recoveryCache extractSharedPoseidon2 D sample.2 receipt.2 = .ok cache ∧
          let rows := (rowsFromCache (traceDeposits pool ids fromTape) cache).1
          let checked := eval R0P.poseidonPermutation
            (AspisV8R19.OracleProgramOps.bind (collectSelectedNotes rows) fun notes =>
              recoverZeroAndCollisions notes (selectedKeys rows))
          let extractCharge := (cache.map Prod.snd).sum
          let nodeAllowance := Q_P + 7844*K - (Q_P + 64*K + extractCharge + checked.1.length)
          let node := runP (HarvestLimit.limit nodeAllowance (quotaProgram pool ids fromTape cache))
          out.charge - (Q_P + 64*K) = extractCharge + checked.1.length + node.1.length ∧
          own + (∑ i, (source i).charge) + (extractCharge + checked.1.length + node.1.length) ≤
            Q_P + (7780*K + 64 * (observedPoolAttempts pool (ts sample.1)).length)

theorem attempt_work {R S : Type}
    (token system : solana_pubkey.Pubkey) (cellLamports : PoolCellLamports)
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
      (transactions (eval sample.1 driver).2) env own (Q_P + 64 * (observedPoolAttempts pool (transactions (eval sample.1 driver).2)).length)) :
    attemptWorkAt dc lc driver ticks transactions padding D d kV Q_P K pool ids
      sample env own := by
  subst adv
  obtain ⟨view, source, exactRows, paid⟩ := paidRows
  let ts := fun H => transactions (eval H driver).2
  let r := eval sample.1 (receipt padding D d kV driver ticks)
  obtain ⟨same,post,eq,bound⟩ := receipt_exact flow padding n s D d kV Q ContractAny
    driver ticks sample.1 aligned cap
  obtain ⟨_,out,ran,low,high,sound,_⟩ := quota_ids_samples (D:=D) (d:=d) (dc:=dc) (lc:=lc) (pool:=pool) (token:=token) (system:=system) (cellBytes:=cellBytes1 ∘ dc) (cellLamports:=cellLamports) ContractAny borrow deref hChunks
    ids ts (fun _ => Q_P + 64*K) Q Q_P K sample
    (live_budget flow padding n s kV Q sample.1) (Nat.le_refl _) roots hkV
  have done : DriverReplay.quotaFinish D sample.2 Q_P K pool ids (transactions r.2.1) r.2.2 = .ok out :=
    (quota_finish flow padding n s D d kV Q Q_P K driver ticks transactions
      pool ids ContractAny sample aligned cap).trans ran
  have valid := quota_returned padding D d kV Q_P K driver ticks transactions
    pool ids sample out done sound
  refine ⟨⟨post,?_,bound⟩,out,done,valid.1,valid.2,view,source,exactRows,?_,?_⟩
  · simpa only [quotaLive, eval_bind, eval, List.append_nil] using eq
  · exact congrArg (fun x => transactions x.1) same
  unfold DriverReplay.quotaFinish at done
  obtain ⟨cache,cached,h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ done
  refine ⟨cache,cached,?_⟩
  have amount := congrArg JointResult.charge (Result.ok_injective h)
  dsimp only [quotaResult, traceCheck, rowsFromCache] at amount
  dsimp only [r, ts, rowsFromCache] at amount ⊢
  constructor <;> omega

#print axioms attempt_work
end AspisE2E.PortH.G3
