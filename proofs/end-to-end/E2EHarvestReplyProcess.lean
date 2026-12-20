import E2EHarvestConcreteProcess
import E2EHarvestLocalReply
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


theorem observations_of_global_writes
    {writes : InvocationWrites} {setter : Setter} {log : List (Entry32 Unit)}
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (attached : OnReplies log (wrapperLinked dc lc writes setter)) :
    OnReplies log (ReplyObservation dc lc setter) := by
  intro ix infos ret mem actual
  apply observation_of_writes form6 (attached ix infos ret mem actual)
  change (do
    let r ← account_write.invoke_for_return_data_v1 ix infos
    Result.ok (r, ())) = .ok (.Ok ret, ()) at actual
  obtain ⟨r,hr,eq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ actual
  cases Result.ok_injective eq
  exact hr

theorem process_replay_of_observations
    {setter : Setter}
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setter)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (src : processAt7 env pool accounts data = .ok (.Ok ()))
    (attached : ∀ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) →
      OnReplies log (ReplyObservation dc lc setter))
    (frame : returnedFrame dc lc H pool accounts data) :
    processAt7V (oracleSpec dc lc H).host env pool accounts data = .ok (.Ok ()) ∧
    ∃ log, processTraceAt7S solanaSpec env pool accounts data [] = .ok (.Ok (), log) ∧
      processTraceAt7S (oracleSpec dc lc H) env pool accounts data [] = .ok (.Ok (), log) := by
  refine concrete_process_replay metas src ?_ frame
  intro log h ix infos ret mem actual
  have snap := source_log_snapshots metas h frame ix infos ret mem actual
  exact concrete_of_observation form5 snap (attached log h ix infos ret mem actual)

#print axioms observations_of_global_writes
#print axioms process_replay_of_observations
end AspisE2E.PortH.RuntimeNP
