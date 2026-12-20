import E2EHarvestReceiptSolvency
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment
open AspisRefine.Pool AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisRefine.BorrowFix43
open AspisR1 OraclePortStoredExperimentC4 SpendRelation FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.Exhaustiveness
open AspisE2E.OracleRow AspisE2E.FaithfulVaultEffect.PortS AspisE2E.FaithfulJoin.PortS
open AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS AspisE2E.PortH.G3
open AspisRefine.Pool.Combined30.PortS AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.Logged28 AspisE2E.PortH.Accept AspisE2E.PortH.G4

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

variable {H : Bytes → State} {pool : solana_pubkey.Pubkey} {dc : DataCells} {lc : LamportCells}
  {env : InvocationSyscalls7} {accounts : Slice solana_account_info.AccountInfo} {data : Slice U8}
  {runs : List (Submission Bytes State EntryContext Bool)}

open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Combined30 AspisE2E.PortH.Night.Sha

open AspisE2E.CostK
open AspisE2E.DriverReplay (project)
open AspisV8R19.OracleProgramOps



open AspisE2E.PortH.G1.DepositOccurrences AspisE2E.PortH.Night.AttemptedCalls
attribute [local instance] Classical.propDecidable

open AspisE2E.F16BoundCorollary.PortS (answer answer_eq answer_ok)


/-- The committed ledger is unchanged. Every terminal key needs an
actual successful call in the full adaptive transcript. Neither list is
reordered or deduplicated for replay or charging. -/
def receiptCoverage (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (stream : List VisibleCall) : Prop :=
  ((committedTerminals pool ts).map (rootKey pool)) ⊆ (stream.map returnKey)

theorem receiptOrder.coverage {ts : List ObservedTransaction13} {stream : List VisibleCall}
    (h : receiptOrder pool ts stream) : receiptCoverage pool ts stream := List.Sublist.subset h

theorem covered_success {ts : List ObservedTransaction13} {fs : List (ShaFrame Unit)}
    {tx : ObservedTransaction13} {e : Execution21}
    (paired : receiptCoverage pool ts (fs.map ShaFrame.visible))
    (ht : tx ∈ ts) (hc : tx.1.committed = true) (he : e ∈ tx.1.instructions)
    (terminal : terminalRoot pool e) : successAt fs pool e := by
  have member : e ∈ committedTerminals pool ts := by
    refine List.mem_flatMap.mpr ⟨tx, ht, ?_⟩
    simp only [hc, ↓reduceIte]
    exact List.mem_filter.mpr ⟨he, decide_eq_true terminal⟩
  have seen : rootKey pool e ∈ (fs.map ShaFrame.visible).map returnKey :=
    paired (List.mem_map.mpr ⟨e,member,rfl⟩)
  obtain ⟨event,hev,key⟩ := List.mem_map.mp seen
  have matchEvent := delivery_of_key terminal key.symm
  obtain ⟨⟨call, answer, own, hist⟩, mem, eq⟩ := List.mem_map.mp hev
  subst event
  cases e with
  | atom _ _ => exact False.elim terminal
  | seq _ _ => exact False.elim terminal
  | call ix accounts sg b a ok body =>
    obtain ⟨slot, rent, out, reads, eq⟩ := matchEvent
    unfold ShaFrame.visible at eq
    dsimp only at eq
    cases eq
    exact ⟨slot, rent, out, own, hist, mem⟩


#print axioms receiptOrder.coverage
#print axioms covered_success
end AspisE2E.PortH.RuntimeNP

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

theorem frame_from_coverage {S : Type}
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (projectTx : List VisibleCall → List ObservedTransaction13)
    (order :
      let stream := (eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible
      receiptCoverage pool (projectTx stream) stream) :
    ∀ t ∈ visibleTransactions projectTx (eval H (canonicalShaCampaign dc lc select step n state [])).2,
      t.1.committed = true → ∀ r ∈ t.1.instructions, frameReturn dc lc H pool r := by
  intro t ht hc r hr
  cases r <;> try exact True.intro
  rename_i ix accounts _ _ _ _ _
  intro prog magic
  obtain ⟨slot, rent, out, own, hist, mem⟩ := covered_success order ht hc hr ⟨prog, magic⟩
  exact ⟨slot, rent, out, ((canonicalShaCampaign_trace dc lc select step H n state []).2.2 _ mem).1.symm⟩

#print axioms frame_from_coverage
end AspisE2E.PortH.G3
