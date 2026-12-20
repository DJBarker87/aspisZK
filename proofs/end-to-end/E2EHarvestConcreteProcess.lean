import E2EHarvestTerminalSnapshots
import E2EHarvestWrapperWrites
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


open AspisE2E.PortH.G1 AspisE2E.PortH

open AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.InvocationEnv7.PortS

private theorem no_record {R α : Type} {m : Trace R α} {v : α} {log : List (Entry R)}
    (hn : NoNewVerifier m) (h : m [] = .ok (v, log)) (c : VerifierRecord Unit) :
    .verifier c ∉ log.map liftEntry30 := by
  intro hc
  obtain ⟨e, he, hx⟩ := List.mem_map.mp hc
  cases e with
  | pool _ => cases hx
  | WRITE _ _ _ _ _ => cases hx
  | verifier x => exact List.not_mem_nil (hn _ _ _ h x he)

def returnedFrame (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) : Prop :=
  data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8] →
    ∃ slot rent out, terminalWithDigest (sharedDigest H) (oracleSpec dc lc H) solana pool accounts data
      slot rent () () [] = .ok ((.Ok (), (), ()), out)

theorem source_log_snapshots
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    {log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)}
    (h : processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log))
    (frame : returnedFrame dc lc H pool accounts data) :
    OnReplies log (fun ix infos _ => SnapshotAccepted dc lc H ix infos) := by
  intro ix infos ret mem actual
  have tag := verifier_record_requires_terminal env pool accounts data solanaSpec log h _ mem
  obtain ⟨slot, rent, out, trace⟩ := frame tag
  cases processTraceAt7_casesS (sp := solanaSpec) env pool accounts data log h with
  | init _ _ _ ht he _ =>
    subst log
    exact False.elim (no_record (initialize_no_verifier _ _ _ _ _ _) ht _ mem)
  | checkpoint _ _ _ ht he _ =>
    subst log
    exact False.elim (no_record (checkpoint_no_verifier _ _ _ _ _ _) ht _ mem)
  | deposit _ _ _ ht he _ =>
    subst log
    exact False.elim (no_record (deposit_no_verifier _ _ _ _ _ _) ht _ mem)
  | terminal clock sourceRent _ _ run _ =>
    exact terminal_snapshots metas slot rent out clock.slot sourceRent log run trace ix infos ret mem actual

theorem concrete_process_replay
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (src : processAt7 env pool accounts data = .ok (.Ok ()))
    (attr : ∀ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) →
      OnReplies log (ConcreteVerifierAccepts dc lc))
    (frame : returnedFrame dc lc H pool accounts data) :
    processAt7V (oracleSpec dc lc H).host env pool accounts data = .ok (.Ok ()) ∧
    ∃ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) ∧
      processTraceAt7S (oracleSpec dc lc H) env pool accounts data [] = .ok (.Ok (), log) := by
  apply processAt7V_oracle_replay solanaSpec dc lc H env pool accounts data (.Ok ()) src
  intro log h
  apply (replyOn32_iff_snapshot dc lc H env pool accounts data log h (attr log h)).mpr
  exact source_log_snapshots metas h frame

/-- The successful invocation trace must agree with execution of the pinned
wrapper on this projected entry. A prefix of earlier writes is allowed. -/
def wrapperLinked (dc : DataCells) (lc : LamportCells) (writes : InvocationWrites)
    (setter : Setter) : VerifierAcceptance := fun ix infos _ =>
  ∀ log, writes ix infos = .ok (.Ok log) → ∃ prior,
    wrapperWrites setter prior ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok log)

theorem process_replay_of_writes
    {writes : InvocationWrites} {setter : Setter}
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setter)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (src : processAt7 env pool accounts data = .ok (.Ok ()))
    (attached : ∀ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) →
      OnReplies log (wrapperLinked dc lc writes setter))
    (frame : returnedFrame dc lc H pool accounts data) :
    processAt7V (oracleSpec dc lc H).host env pool accounts data = .ok (.Ok ()) ∧
    ∃ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) ∧
      processTraceAt7S (oracleSpec dc lc H) env pool accounts data [] = .ok (.Ok (), log) := by
  refine concrete_process_replay metas src ?_ frame
  intro log h ix infos ret mem actual
  have snap := source_log_snapshots metas h frame ix infos ret mem actual
  apply attributed_from_writes form6 form5 snap (attached log h ix infos ret mem actual) ret
  change (do
    let r ← account_write.invoke_for_return_data_v1 ix infos
    Result.ok (r, ())) = .ok (.Ok ret, ()) at actual
  obtain ⟨r,hr,eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ actual
  cases Result.ok_injective eq
  exact hr

#print axioms source_log_snapshots
#print axioms concrete_process_replay
#print axioms process_replay_of_writes
end AspisE2E.PortH.RuntimeNP
