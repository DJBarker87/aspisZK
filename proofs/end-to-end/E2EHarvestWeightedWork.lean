import E2EHarvestRootReport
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


/-- Keep the per-occurrence source evidence separate from the reduction's
internal reservation. This allows physical calls that stop before dispatch. -/
def sourcePrefixWithin (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (own limit : Nat) : Prop :=
  ∃ view : FieldView2, ∃ source : Fin (observedPoolAttempts pool ts).length → DispatchPrefixReport,
    (∀ i, RetainedSourceReportAt view sp (env i) (source i) (observedPoolAttempts pool ts)[i.val] ∧
      SourceReportAt sp (env i) (source i) (observedPoolAttempts pool ts)[i.val]) ∧
    own + (∑ i, (source i).charge) ≤ limit

theorem prefix_of_attempts (sp : TerminalSpec) (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (env : Fin (observedPoolAttempts pool ts).length → InvocationSyscalls7)
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (own Q_P K : Nat) (cap : own ≤ Q_P) (attempts : (observedPoolAttempts pool ts).length ≤ K) :
    sourcePrefixWithin sp pool ts env own (Q_P + 284*K) := by
  obtain ⟨view, rows, matched, cost, limit⟩ :=
    observed_retained_source_report_budget sp pool ts env chunks own Q_P K cap attempts
  exact ⟨view, rows, matched, cost.trans (limit.trans (by omega))⟩

theorem weighted_work {R : Type}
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
    (sample : CampaignSample)
    (roots : (committedPoolRoots pool (transactions (eval sample.1 driver).2)).length ≤ K)
    (env : Fin (observedPoolAttempts pool (transactions (eval sample.1 driver).2)).length → InvocationSyscalls7)
    (own : Nat)
    (paidRows : sourcePrefixWithin (oracleSpec dc lc sample.1) pool
      (transactions (eval sample.1 driver).2) env own (Q_P + 284*K)) :
    reportWorkAt dc lc driver contexts transactions padding D d kV Q Q_P K pool (staticIDs masters)
      sample env own (Q_P + 8064*K) := by
  obtain ⟨view, source, exactRows, paid⟩ := paidRows
  obtain ⟨same, sha, collision, zero, out, ran, low, high⟩ :=
    report_from_roots driver contexts transactions padding ContractAny borrow deref hChunks
      Q Q_P K sample (size sample.1) advEq masters hkV roots
  obtain ⟨cache, cached, bill⟩ :=
    DriverReplay.run_recovery_charge_exact driver contexts transactions padding D d kV Q_P K pool
      (staticIDs masters) sample out ran
  refine ⟨same, sha, collision, zero, out, ran, view, source, exactRows, ?_, cache, cached, bill, ?_⟩
  · have tape := DriverReplay.sample_exact driver contexts padding
      (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) kV sample.1
    exact congrArg (fun v => transactions v.2.1) tape
  apply (Nat.add_le_add_left bill.symm.le _).trans
  exact (Nat.add_le_add_right paid _).trans (by omega)

#print axioms prefix_of_attempts
#print axioms weighted_work
end AspisE2E.PortH.G3
