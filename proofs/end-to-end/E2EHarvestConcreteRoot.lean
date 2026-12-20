import E2EHarvestReplyCell
import E2EHarvestReplyChildren
import E2EPortHG1MorningCarrier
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

theorem nested_retarget {sp dest : TerminalSpec} (pool : solana_pubkey.Pubkey) :
    ∀ t : Execution21, AspisE2E.ForestBase.PortS.NestedPoolGateS sp pool t → NestedPoolGateS dest pool t
  | .atom _ _, _ => by unfold NestedPoolGateS; trivial
  | .seq x y, h => by
    unfold AspisE2E.ForestBase.PortS.NestedPoolGateS at h
    unfold NestedPoolGateS
    exact ⟨nested_retarget pool x h.1, nested_retarget pool y h.2⟩
  | .call ix infos sg b a s body, h => by
    unfold AspisE2E.ForestBase.PortS.NestedPoolGateS at h
    unfold NestedPoolGateS
    refine ⟨fun hProg => ?_, nested_retarget pool body h.2⟩
    obtain ⟨env, height, top, hStack, hTop, hNe, hRow⟩ := h.1 hProg
    refine ⟨env, height, top, hStack, hTop, hNe, ?_⟩
    unfold AspisX2.PortS.RuntimePoolNestedOutcome15At7S at hRow
    unfold AspisX2.PortS.RuntimePoolNestedOutcome15At7S
    intro hProg' hStack' hTop' hNe' hSucc
    exact absurd (hRow hProg' hStack' hTop' hNe' hSucc) (fun hProc => hNe (Result.ok_injective
      (hStack.symm.trans (AspisRefine.Pool.InvocationEnv7.PortS.processAt7_stackHeight_eq_topS
        env pool infos ix.data.slice top hTop hProc))))

inductive ConcreteRoot (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) (natives : List NativeVaultSpec)
    (createExecute : SignedCopyOneSemantics) (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) :
    Execution21 → Prop where
  | poolRoot (env : InvocationSyscalls7) (root : Execution21)
      (hSucc : root.RootSuccess)
      (hEp : PoolRootEntrypointNoG2 solanaSpec env pool cellBytes cellLamports u s v w lamportPost root)
      (zero : ZRowS solanaSpec pool u s v w lamportPost env root)
      (rent : terminalRoot pool root → ∀ nv ∈ natives, ClusterRentMinAt env nv.rentMin)
      (attr : ∀ ix infos sg b a ok body,
        root = .call ix infos sg b a ok body →
        ∀ log, processTraceAt7S solanaSpec env pool infos ix.data.slice [] = .ok (.Ok (), log) →
          OnReplies log (ReplyCell dc lc))
      (hCreateVis : ∀ (ix : solana_instruction.Instruction)
        (infos : Slice solana_account_info.AccountInfo) (sg : List solana_pubkey.Pubkey)
        (b a : PhysicalAccountState) (ok : Bool) (body : Execution21),
        root = .call ix infos sg b a ok body →
        ∀ rent, env.rent = .ok (.Ok rent) →
        AspisSequenceInvariants.CarriedBorrow.TerminalCreationCopyVisible createExecute u s v w root.pre pool infos ix.data.slice rent ()) :
      ConcreteRoot dc lc pool cellBytes cellLamports natives createExecute u s v w lamportPost root
  | nonPoolRoot
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hNe : ix.program_id ≠ pool)
      (hAll : AllCallsSucceeded (.call ix infos sg b a ok body))
      (hEp : AspisE2E.ForestBase.TreeEndpoints (.call ix infos sg b a ok body))
      (hAtom : AspisE2E.ForestBase.AtomPoolOwnerWrite pool ix.program_id body)
      (hZeroRow : AspisE2E.PortH.G3.ZeroAssignAtomRow pool ix infos sg b a ok body)
      (hGate : NestedPoolGateS solanaSpec pool body) :
      ConcreteRoot dc lc pool cellBytes cellLamports natives createExecute u s v w lamportPost
        (.call ix infos sg b a ok body)

def frameReturn (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix accounts _ _ _ _ _ => ix.program_id = pool → returnedFrame dc lc H pool accounts ix.data.slice
  | _ => True

theorem concrete_root {r : Execution21} {natives : List NativeVaultSpec}
    (rows : DoubleSpendRowsE2ES (oracleSpec dc lc H) pool token system (cellBytes1 ∘ dc) cellLamports)
    (root : ConcreteRoot dc lc pool (cellBytes1 ∘ dc) cellLamports natives rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r)
    (frame : frameReturn dc lc H pool r) :
    RootClassE2ENoG3 (oracleSpec dc lc H) pool (cellBytes1 ∘ dc) cellLamports rows.createExecute
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost r ∧
    frameFacts cellBytes1 rows r ∧ (∀ nv ∈ natives, invocationRent rows nv.rentMin r) := by
  cases root with
  | nonPoolRoot ix infos sg b a ok body ne all ep atom zero gate =>
    refine ⟨.nonPoolRoot ix infos sg b a ok body ne all ep atom zero (nested_retarget pool body gate), ?_, ?_⟩
    · rintro ⟨env, entry⟩
      cases entry with
      | mk _ _ _ _ _ _ _ he prog => cases he; exact False.elim (ne prog)
    · intro nv hn terminal
      exact False.elim (ne terminal.1)
  | poolRoot env r succ entry zero rent attr visible =>
    cases entry with
    | mk ix infos sg b a ok body eq prog proc faith bounds owner bytes lam =>
      subst r
      obtain ⟨target, actual, src, dst⟩ := process_replay_of_cells rows.metas proc
        (attr ix infos sg b a ok body rfl) (frame prog)
      have same := fun log (run : processTraceAt7S (oracleSpec dc lc H) env pool infos ix.data.slice [] =
          .ok (.Ok (), log)) => (Prod.mk.inj (Result.ok_injective (run.symm.trans dst))).2
      have ep : PoolRootEntrypointNoG2 (oracleSpec dc lc H) env pool (cellBytes1 ∘ dc) cellLamports
          rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (.call ix infos sg b a ok body) :=
        .mk ix infos sg b a ok body rfl prog target
          (fun hs log run => (same log run).symm ▸ faith hs actual src)
          (fun log run => (same log run).symm ▸ bounds actual src) owner bytes lam
      refine ⟨.poolRoot env _ succ ep visible, frameFacts_of_paired_cells cellBytes1 rows _ ?_, ?_⟩
      · intro _
        refine ⟨env, ep, ?_⟩
        intro i xs keys pre post good tree he hp log run
        cases he
        rw [same log run]
        exact zero _ _ _ _ _ _ _ rfl prog actual src
      · intro nv hn ht
        exact ⟨env, ep, rent ht nv hn⟩

#print axioms concrete_root
end AspisE2E.PortH.G3
