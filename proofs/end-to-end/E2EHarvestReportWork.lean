import E2EPortHG1MorningReportCost
import E2EPortHG1MorningRecoveryBill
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
open AspisE2E.PortH.G1.DepositOccurrences (observedPoolAttempts)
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

/-- On every oracle and coin sample the typed report uses the same SHA
history, source attempts, extractor tape and recovery programs. -/
def reportWorkAt {R : Type} (dc : DataCells) (lc : LamportCells)
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (padding : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (kV Q Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID)
    (sample : CampaignSample)
    (env : Fin (observedPoolAttempts pool (transactions (eval sample.1 driver).2)).length → InvocationSyscalls7)
    (own : Nat) (limit : Nat := Q_P + 7844*K) : Prop :=
    let ts := fun H => transactions (eval H driver).2
    let run := eval sample.1 (DriverReplay.run driver contexts transactions padding D d
      kV Q_P K pool ids sample.2)
    let ret := eval sample.1 (report driver contexts transactions padding D d
      kV Q_P K pool ids sample.2)
    ret.1 = run.1 ∧ ret.1.length ≤ Q + 2696 * kV ∧
    (ret.2.collides ↔ wins JointResult.collision run.2) ∧
    (ret.2.opens ↔ wins JointResult.zero run.2) ∧
    ∃ out, run.2 = .ok out ∧
      ∃ view : FieldView2, ∃ source : Fin (observedPoolAttempts pool (ts sample.1)).length → DispatchPrefixReport,
        (∀ i, RetainedSourceReportAt view (oracleSpec dc lc sample.1) (env i) (source i)
          (observedPoolAttempts pool (ts sample.1))[i.val] ∧
          SourceReportAt (oracleSpec dc lc sample.1) (env i) (source i)
            (observedPoolAttempts pool (ts sample.1))[i.val]) ∧
        let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
        let receipt := (eval sample.1 (DriverReplay.sample driver contexts padding model kV)).2
        let fromTape := transactions receipt.1
        fromTape = ts sample.1 ∧
        ∃ cache, recoveryCache extractSharedPoseidon2 D sample.2 receipt.2 = .ok cache ∧
          let rows := (rowsFromCache (traceDeposits pool ids fromTape) cache).1
          let checked := eval R0P.poseidonPermutation
            (AspisV8R19.OracleProgramOps.bind (collectSelectedNotes rows) fun notes =>
              recoverZeroAndCollisions notes (selectedKeys rows))
          let extractCharge := (cache.map Prod.snd).sum
          let nodeAllowance := Q_P + 7844*K - (Q_P + 64*K + extractCharge + checked.1.length)
          let node := runP (HarvestLimit.limit nodeAllowance (traceProgram pool ids fromTape cache))
          out.charge - (Q_P + 64*K) = extractCharge + checked.1.length + node.1.length ∧
          own + (∑ i, (source i).charge) + (extractCharge + checked.1.length + node.1.length) ≤
            limit

def reportWork {R : Type} (dc : DataCells) (lc : LamportCells)
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (padding : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input) (kV Q Q_P K : Nat)
    (pool : solana_pubkey.Pubkey) (ids : List MasterID) : Prop :=
  ∀ sample : CampaignSample,
    let ts := fun H => transactions (eval H driver).2
    ∀ (env : Fin (observedPoolAttempts pool (ts sample.1)).length → InvocationSyscalls7)
      (own : Nat), own ≤ Q_P →
    reportWorkAt dc lc driver contexts transactions padding D d kV Q Q_P K pool ids sample env own

theorem report_work_all {R : Type}
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (padding : EntryContext)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (Q Q_P K : Nat)
    (size : ∀ H, (eval H driver).1.length ≤ Q)
    (advEq : adv = replayAdversary (project driver contexts) padding)
    (masters : List Ledger) (hkV : kV ≤ K)
    (attempts : ∀ H, (observedPoolAttempts pool (transactions (eval H driver).2)).length ≤ K) :
    reportWork dc lc driver contexts transactions padding D d kV Q Q_P K pool (staticIDs masters) := by
  intro sample ts env own bound
  obtain ⟨same, sha, collision, zero, out, ran, view, source, exactRows, low, mid, high⟩ :=
    report_sample_source_cost driver contexts transactions padding ContractAny borrow deref hChunks
      Q Q_P K sample (size sample.1) advEq masters hkV env own bound (attempts sample.1)
  obtain ⟨cache, cached, bill⟩ :=
    DriverReplay.run_recovery_charge_exact driver contexts transactions padding D d kV Q_P K pool
      (staticIDs masters) sample out ran
  refine ⟨same, sha, collision, zero, out, ran, view, source, exactRows, ?_, cache, cached, bill, ?_⟩
  · have tape := DriverReplay.sample_exact driver contexts padding
      (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) kV sample.1
    exact congrArg (fun v => transactions v.2.1) tape
  exact (Nat.add_le_add_left bill.symm.le _).trans (low.trans (mid.trans high))

#print axioms report_work_all
end AspisE2E.PortH.G3
