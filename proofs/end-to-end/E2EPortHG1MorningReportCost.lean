import E2EHarvestReport
import E2EPortHG1MorningSourceObservation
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

/-- Settle the reserved Pool prefix of the existing report against an exact
source report per observed attempt. The bounded finder uses its original
reservation and the same sample, so SHA traces and both witness events agree. -/
theorem report_sample_source_cost {R : Type}
    (driver : Program Bytes State R) (contexts : R → List EntryContext)
    (transactions : R → List ObservedTransaction13) (padding : EntryContext)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (Q Q_P K : Nat) (sample : CampaignSample)
    (size : (eval sample.1 driver).1.length ≤ Q)
    (advEq : adv = replayAdversary (project driver contexts) padding)
    (masters : List Ledger) (hkV : kV ≤ K)
    (env : Fin (observedPoolAttempts pool (transactions (eval sample.1 driver).2)).length → InvocationSyscalls7)
    (own : Nat) (ownBound : own ≤ Q_P) :
    let ts := fun H => transactions (eval H driver).2
    (observedPoolAttempts pool (ts sample.1)).length ≤ K →
    let run := eval sample.1 (DriverReplay.run driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) sample.2)
    let ret := eval sample.1 (report driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) sample.2)
    ret.1 = run.1 ∧ ret.1.length ≤ Q + 2696 * kV ∧
    (ret.2.collides ↔ wins JointResult.collision run.2) ∧
    (ret.2.opens ↔ wins JointResult.zero run.2) ∧
    ∃ out, run.2 = .ok out ∧
      ∃ view : FieldView2, ∃ source : Fin (observedPoolAttempts pool (ts sample.1)).length → DispatchPrefixReport,
        (∀ i, RetainedSourceReportAt view (oracleSpec dc lc sample.1) (env i) (source i)
          (observedPoolAttempts pool (ts sample.1))[i.val] ∧
          SourceReportAt (oracleSpec dc lc sample.1) (env i) (source i)
            (observedPoolAttempts pool (ts sample.1))[i.val]) ∧
        let recovery := out.charge - (Q_P + 64 * K)
        own + ∑ i, (source i).charge + recovery ≤
          reachedPrecharge (oracleSpec dc lc sample.1) pool (ts sample.1) env own + recovery ∧
        reachedPrecharge (oracleSpec dc lc sample.1) pool (ts sample.1) env own + recovery ≤ out.charge ∧
        out.charge ≤ Q_P + 7844 * K := by
  intro ts attempts run ret
  obtain ⟨same, sha, collision, zero, out, ran, low, high, _⟩ :=
    report_sample driver contexts transactions padding ContractAny borrow deref hChunks
      Q Q_P K sample size advEq masters hkV attempts
  obtain ⟨view, source, exactRows, completed, reached⟩ :=
    observed_retained_source_report_budget (oracleSpec dc lc sample.1) pool (ts sample.1) env
      hChunks own Q_P K ownBound attempts
  refine ⟨same, sha, collision, zero, out, ran, view, source, exactRows,
    Nat.add_le_add_right completed _, ?_, high⟩
  exact (Nat.add_le_add_right reached _).trans_eq (Nat.add_sub_of_le low)

#print axioms report_sample_source_cost
end AspisE2E.PortH.G3
