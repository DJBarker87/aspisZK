import E2EHarvestReplyProcess
import E2EPortHG1MorningReturnWrapper
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G1
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable



/-- Only the reached payment boundary is observed. Earlier writes are arbitrary.
The setter argument is read from the source report, never inferred from the reply. -/
def ReplyCell (dc : DataCells) (lc : LamportCells)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (ret : AspisX2.InvocationReturnData) : Prop :=
  PaymentMagic ix.data.slice →
  let report := wrapperSetterReport ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice
  report.outcome = .ok (.Ok ()) ∧ ∀ bytes, report.issued = some bytes →
    ∃ prior v, v.slice.val = bytes.val ∧ observeWrites (prior ++ [(ix.program_id,v)]) = ret

theorem cell_of_observation
    {dc : DataCells} {lc : LamportCells}
    {ix : AspisX2.solana_instruction.Instruction} {infos : Slice AspisX2.solana_account_info.AccountInfo}
    {setter : Setter} {ret : AspisX2.InvocationReturnData}
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setter)
    (obs : ReplyObservation dc lc setter ix infos ret) : ReplyCell dc lc ix infos ret := by
  intro magic
  obtain ⟨prior, log, matched, rfl⟩ := obs
  have ran := wrapper_success matched
  obtain ⟨bytes,hp,_,report,_⟩ := payment_successful_wrapper_setter _ _ _ magic ran
  obtain ⟨admit,set⟩ := AspisRefine.Adapter.instruction_emits_buffer _ _ _ _ hp ran
  obtain ⟨v, hv, hw⟩ := payment_form5_write setter form5 _ _ _ _ hp ran
  simp only [wrapperWrites,admit,hp,set,hw,ite_true,bind_tc_eq,bind_ok] at matched
  have shape := core.result.Result.Ok.inj (Result.ok_injective matched)
  simp only [report]
  refine ⟨True.intro, ?_⟩
  intro b eq
  cases eq
  exact ⟨prior,v,hv,congrArg observeWrites shape⟩

theorem concrete_of_cell
    {dc : DataCells} {lc : LamportCells} {H : AspisRefine.Oracle}
    {ix : AspisX2.solana_instruction.Instruction} {infos : Slice AspisX2.solana_account_info.AccountInfo}
    {ret : AspisX2.InvocationReturnData}
    (accepted : SnapshotAccepted dc lc H ix infos)
    (obs : ReplyCell dc lc ix infos ret) :
    ConcreteVerifierAccepts dc lc ix infos ret := by
  have magic := accepted_magic accepted
  obtain ⟨outcome,readback⟩ := obs magic
  rw [(wrapperSetterReport_exact _ _ _).1] at outcome
  obtain ⟨bytes,hp,_,report,_⟩ := payment_successful_wrapper_setter _ _ _ magic outcome
  obtain ⟨prior,v,hv,rfl⟩ := readback bytes (by rw [report])
  rw [(payment_return_shape prior ix.program_id bytes v hv).1]
  exact concrete_of_execution dc lc ix infos bytes v hp outcome hv

#print axioms cell_of_observation
#print axioms concrete_of_cell
end AspisE2E.PortH.G1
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


open AspisE2E.PortH.G1 AspisE2E.PortH

open AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.InvocationEnv7.PortS


theorem process_replay_of_cells
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (src : processAt7 env pool accounts data = .ok (.Ok ()))
    (attached : ∀ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) →
      OnReplies log (ReplyCell dc lc))
    (frame : returnedFrame dc lc H pool accounts data) :
    processAt7V (oracleSpec dc lc H).host env pool accounts data = .ok (.Ok ()) ∧
    ∃ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) ∧
      processTraceAt7S (oracleSpec dc lc H) env pool accounts data [] = .ok (.Ok (), log) := by
  refine concrete_process_replay metas src ?_ frame
  intro log h ix infos ret mem actual
  have snap := source_log_snapshots metas h frame ix infos ret mem actual
  exact concrete_of_cell snap (attached log h ix infos ret mem actual)

#print axioms process_replay_of_cells
end AspisE2E.PortH.RuntimeNP
