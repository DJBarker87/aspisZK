import E2EHarvestQuota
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
open AspisE2E.HarvestTransport (campaignProgram path_search point)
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

open AspisE2E.PortH.G3.Reached (PathLedger)
local notation "Ledger" => PathLedger D d adv kV dc lc cellBytes1 pool token system cellBytes cellLamports

open AspisE2E.PortH.G1.WitnessCache
open AspisV8R19.OracleProgramOps (eval_bind)



open AspisE2E.HarvestTransport (pathWideProgram path_wide_transfer path_labels sharedHit labelHit)
open AspisE2E.HarvestCache (finder finder_exact recover_sound valid_eval)
open AspisE2E.PortH.G1.CountedExtraction
attribute [local irreducible] R0P.poseidonPermutation

open AspisE2E.HarvestTransport (pathBareMaster)
namespace Reached
open AspisE2E.HarvestCache (bareSuffix)

theorem last_suffix {X : Type} (test : X → Bool) (xs : List X) :
    ∃ pre, xs = pre ++ lastPassing test xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨pre,eq⟩ := ih
    rw [lastPassing]
    cases h : lastPassing test xs with
    | nil =>
      by_cases yes : test x = true
      · exact ⟨[],by simp [yes]⟩
      · exact ⟨x::xs,by simp [yes]⟩
    | cons y ys =>
      rw [h] at eq
      exact ⟨x::pre,congrArg (List.cons x) eq⟩

theorem candidate_join (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (u : MasterID) : (fromTrace pool ts u).ofCampaign ts := by
  have h : ∃ pre, ts = pre ++ laneSuffix pool u.2 ts := last_suffix _ _
  obtain ⟨pre,eq⟩ := h
  refine ⟨pre,eq,?_⟩
  have len := congrArg List.length eq
  rw [List.length_append] at len
  change ts.length - (laneSuffix pool u.2 ts).length = pre.length
  omega

theorem candidate_bytes {ts : List ObservedTransaction13} {u : MasterID}
    (mem : u ∈ roster pool ts) : solana_pubkey.Pubkey.to_bytes u.1 = .ok u.2 := by
  obtain ⟨_,t,_,_,hc,hit⟩ := roster_origin mem
  simp only [initID,hc,ite_true] at hit
  split at hit
  · split at hit
    · split at hit
      · contradiction
      · obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact (answer_eq _ _).mp read
    · contradiction
  · contradiction

theorem candidate_program {H : Bytes → State} (L : Ledger H) (ts : List ObservedTransaction13)
    (suffix : ∃ pre, ts = pre ++ L.initTx :: L.rest)
    (loc : laneSuffix pool L.masterBytes ts = L.initTx :: L.rest) :
    traceMaster pool (roster pool ts) ts L.master =
      bareSuffix pool L.master L.masterBytes (L.initTx :: L.rest) := by
  unfold traceMaster
  cases hit : (roster pool ts).find? (fun u => decide (u.1 = L.master)) with
  | none => exact False.elim (List.find?_eq_none.mp hit _ (ledger_member L suffix) (decide_eq_true rfl))
  | some u =>
    have test := List.find?_some hit
    have key : u.1 = L.master := of_decide_eq_true test
    have read := candidate_bytes (List.mem_of_find?_eq_some hit)
    rw [key] at read
    have bytes := Result.ok_injective (read.symm.trans L.hF16.hMasterBytes)
    simp only [key,bytes,loc]

#print axioms candidate_program
#print axioms candidate_join
end Reached
end AspisE2E.PortH.G3
