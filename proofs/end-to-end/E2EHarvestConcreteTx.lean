import E2EHarvestConcreteRoot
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

open AspisE2E.PortH.G1 AspisE2E.FaithfulVaultEffect AspisE2E.PortH.RuntimeNP AspisE2E.PortH.Night.Sha
variable {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system cellBytes cellLamports}

def ConcreteTx (dc : DataCells) (lc : LamportCells)
    (pool system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) (natives : List NativeVaultSpec)
    (createExecute : SignedCopyOneSemantics) (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : AspisRefine.NativeSol.TransferLamportsPostState) (t : ObservedTransaction13) : Prop :=
  if t.1.committed then
    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1 ∧
    Thread21 t.1.instructions t.1.entry t.1.after ∧
    ∀ r ∈ t.1.instructions, ConcreteRoot dc lc pool cellBytes cellLamports natives createExecute u s v w lp r
  else FailedTransactionRow43 system t.1

theorem concrete_tx {t : ObservedTransaction13} {natives : List NativeVaultSpec}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (tx : ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t)
    (frame : t.1.committed = true → ∀ r ∈ t.1.instructions, frameReturn dc lc H pool r) :
    TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system (cellBytes1 ∘ dc) cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost t ∧
    (t.1.committed = true → ∀ r ∈ t.1.instructions, frameFacts cellBytes1 rows r) ∧
    (∀ nv ∈ natives, t.1.committed = true → ∀ r ∈ t.1.instructions, invocationRent rows nv.rentMin r) := by
  unfold ConcreteTx at tx
  cases hc : t.1.committed with
  | false =>
    simp only [hc, Bool.false_eq_true, ite_false] at tx
    exact ⟨.failed hc tx, fun he => by contradiction,
      fun _ _ he => by contradiction⟩
  | true =>
    simp only [hc, ite_true] at tx
    obtain ⟨pre, thread, roots⟩ := tx
    have facts := fun r hr => concrete_root rows (roots r hr) (frame hc r hr)
    exact ⟨.committed hc pre thread (fun r hr => (facts r hr).1),
      fun _ r hr => (facts r hr).2.1, fun nv hn _ r hr => (facts r hr).2.2 nv hn⟩

theorem frame_from_segments {S : Type}
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (projectTx : List VisibleCall → List ObservedTransaction13)
    (segments :
      let stream := (eval H (shaCampaign dc lc select step n state [])).2.map ShaFrame.visible
      ∃ logs, List.Forall₂ (segmentOK system pool) (projectTx stream) logs ∧ logs.flatten = stream) :
    ∀ t ∈ visibleTransactions projectTx (eval H (canonicalShaCampaign dc lc select step n state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions, frameReturn dc lc H pool r := by
  obtain ⟨logs, paired, flat⟩ := segments
  have same := (canonicalShaCampaign_trace dc lc select step H n state []).1
  rw [← same] at paired flat
  have delivery := (segment_history paired).2.1
  rw [flat] at delivery
  intro t ht hc r hr
  cases r <;> try exact True.intro
  rename_i ix accounts _ _ _ _ _
  intro prog magic
  obtain ⟨slot, rent, out, own, hist, mem⟩ := ordered_success delivery ht hc hr ⟨prog, magic⟩
  exact ⟨slot, rent, out, ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 _ mem).1.symm⟩

#print axioms concrete_tx
#print axioms frame_from_segments
end AspisE2E.PortH.G3
