import E2EHarvestReportWork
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


open AspisE2E.PortH.G1.AttemptPrecharge


open AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (driver_budget project run_exact)

theorem driver_from_roots {R : Type}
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
    (masters : List Ledger) (hkV : kV ≤ K) :
    let ts := fun H => transactions (eval H driver).2
    (committedPoolRoots pool (ts sample.1)).length ≤ K →
    let run := eval sample.1 (DriverReplay.run driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) sample.2)
    run.1.length ≤ Q + 2696 * kV ∧
    ∃ out, run.2 = .ok out ∧ Q_P + 64 * K ≤ out.charge ∧ out.charge ≤ Q_P + 7844 * K ∧
      Sound out.hits ∧ (out.collision → GlobalPoseidon2Collision) ∧
      (out.zero → HasNoteCommitmentZeroPreimage) := by
  subst adv
  intro ts attempted
  let q := if kV = 0 then 0 else Q
  have budget (V : EntryContext → Program Bytes State Bool) :
      ownReads V id (replayAdversary (project driver contexts) padding) sample.1 kV [] [] ≤ q := by
    unfold q
    split
    · next hz => rw [hz]; exact Nat.le_refl _
    · exact driver_budget driver contexts padding kV _ _ size V
  obtain ⟨len,out,ran,low,high,sound,valid⟩ :=
    trace_all_samples ContractAny borrow deref hChunks masters ts (fun _ => Q_P + 64*K)
      q Q_P K sample budget (Nat.le_refl _) attempted hkV
  rw [run_exact driver contexts transactions padding D d ContractAny kV Q_P K pool (staticIDs masters) sample]
  refine ⟨?_,out,ran,low,high,sound,valid,?_⟩
  · dsimp only
    rw [List.length_append]
    unfold q at len
    by_cases hz : kV = 0
    · rw [if_pos hz] at len ⊢
      exact (Nat.add_le_add size len).trans (by omega)
    · simpa only [reservedRun, if_neg hz, List.length_nil, Nat.zero_add] using len
  · rintro ⟨p,hp⟩
    exact ⟨p,sound.zero p hp⟩

#print axioms driver_from_roots

open AspisE2E.DriverReplay (wins)
theorem report_from_roots {R : Type}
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
    (masters : List Ledger) (hkV : kV ≤ K) :
    let ts := fun H => transactions (eval H driver).2
    (committedPoolRoots pool (ts sample.1)).length ≤ K →
    let run := eval sample.1 (DriverReplay.run driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) sample.2)
    let ret := eval sample.1 (report driver contexts transactions padding D d
      kV Q_P K pool (staticIDs masters) sample.2)
    ret.1 = run.1 ∧ ret.1.length ≤ Q + 2696 * kV ∧
    (ret.2.collides ↔ wins JointResult.collision run.2) ∧
    (ret.2.opens ↔ wins JointResult.zero run.2) ∧
    ∃ out, run.2 = .ok out ∧ Q_P + 64 * K ≤ out.charge ∧ out.charge ≤ Q_P + 7844 * K := by
  intro ts attempts run ret
  obtain ⟨sha, out, ran, low, high, sound, _, _⟩ :=
    driver_from_roots driver contexts transactions padding ContractAny borrow deref hChunks
      Q Q_P K sample size advEq masters hkV attempts
  obtain ⟨co, ze⟩ := returned_reports driver contexts transactions padding D d kV Q_P K
    pool (staticIDs masters) sample out ran sound
  have same : ret.1 = run.1 := by simp only [ret, run, report, eval_bind, eval, List.append_nil]
  refine ⟨same, same.symm ▸ sha, ?_, ?_, out, ran, low, high⟩
  all_goals
    simp only [ret, run, report, eval_bind, eval, ran, Result.match.ok, wins,
      Result.ok.injEq, exists_eq_left, exists_eq_left']
  · exact co.symm
  · exact ze.symm

#print axioms report_from_roots
end AspisE2E.PortH.G3
