import E2EHarvestNativeSubmittedReplay
import E2EHarvestRichRealRows
import E2EHarvestCoverageExact

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.NativeSol AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.VaultCons.Trace6
open AspisE2E.PortH AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4 AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1.RootOrder AspisE2E.PortH.G1.DriverWork
open AspisE2E.PortH.G1.ZeroRecovery (PermState QueryProgram)
open AspisE2E.Interactive
open AspisE2E.CheckpointRoots.PortS (ZRowS)
open AspisE2E.FaithfulJoin AspisE2E.FaithfulJoin.PortS
open AspisE2E.FaithfulVaultEffect AspisE2E.FaithfulVaultEffect.PortS
open AspisE2E.OracleRow AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS
open AspisE2E.Assembly.DS.PortS AspisE2E.UtxoConservation AspisE2E.CampaignConservation
open AspisE2E.CostK
open AspisR1 OraclePortStoredExperimentC4 AspisBlitzRustCampW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleFiniteSupport

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
attribute [local instance] Classical.propDecidable

/-! ## Section 1: `H`-independent source receipt and concrete payment reply extraction -/

/-- `ConcreteRoot.poolRoot` unpacked with its invocation syscall environment `env` exposed.
This is completely `H`-independent (it uses `solanaSpec`, not `oracleSpec dc lc H`). -/
def ConcreteRootAtEnv (dc : DataCells) (lc : LamportCells)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) (natives : List NativeVaultSpec)
    (createExecute : SignedCopyOneSemantics) (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : AspisRefine.NativeSol.TransferLamportsPostState)
    (env : InvocationSyscalls7) (e : Execution21) : Prop :=
  e.RootSuccess ∧
  PoolRootEntrypointNoG2 solanaSpec env pool cellBytes cellLamports u s v w lp e ∧
  ZRowS solanaSpec pool u s v w lp env e ∧
  (terminalRoot pool e → ∀ nv ∈ natives, ClusterRentMinAt env nv.rentMin) ∧
  (∀ ix infos sg b a ok body,
    e = .call ix infos sg b a ok body →
    ∀ log, processTraceAt7S solanaSpec env pool infos ix.data.slice [] = .ok (.Ok (), log) →
      OnReplies log (ReplyCell dc lc)) ∧
  (∀ ix infos sg b a ok body,
    e = .call ix infos sg b a ok body →
    ∀ rent, env.rent = .ok (.Ok rent) →
    AspisSequenceInvariants.CarriedBorrow.TerminalCreationCopyVisible
      createExecute u s v w e.pre pool infos ix.data.slice rent ())

theorem ConcreteRootAtEnv.toConcreteRoot
    {dc : DataCells} {lc : LamportCells} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {createExecute : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {env : InvocationSyscalls7} {e : Execution21}
    (h : ConcreteRootAtEnv dc lc pool cellBytes cellLamports natives createExecute u s v w lp env e) :
    ConcreteRoot dc lc pool cellBytes cellLamports natives createExecute u s v w lp e :=
  .poolRoot env e h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem concreteRoot_exists_env_of_terminal
    {dc : DataCells} {lc : LamportCells} {pool : solana_pubkey.Pubkey}
    {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {createExecute : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState} {e : Execution21}
    (root : ConcreteRoot dc lc pool cellBytes cellLamports natives createExecute u s v w lp e)
    (terminal : terminalRoot pool e) :
    ∃ env : InvocationSyscalls7,
      ConcreteRootAtEnv dc lc pool cellBytes cellLamports natives createExecute u s v w lp env e := by
  cases root with
  | nonPoolRoot _ _ _ _ _ _ _ foreign _ _ _ _ _ => exact False.elim (foreign terminal.1)
  | poolRoot env _ hSucc hEp zero rent attr hCreateVis =>
    exact ⟨env, hSucc, hEp, zero, rent, attr, hCreateVis⟩

/-- For a fixed root `e` and invocation environment `env`, `nativeReceiptAt pool e receipt`
uniquely determines `receipt` (`clock`, `rent`, and `log`). -/
theorem nativeReceiptAt_unique_of_env {pool : solana_pubkey.Pubkey} {e : Execution21}
    {r1 r2 : NativeReceiptSource}
    (h1 : nativeReceiptAt pool e r1) (h2 : nativeReceiptAt pool e r2)
    (hEnv : r1.env = r2.env) : r1 = r2 := by
  cases e with
  | atom _ _ => exact False.elim h1
  | seq _ _ => exact False.elim h1
  | call ix infos sg b a ok body =>
    rcases r1 with ⟨env1, clock1, rent1, log1⟩
    rcases r2 with ⟨env2, clock2, rent2, log2⟩
    dsimp only at hEnv
    subst hEnv
    obtain ⟨_, _, hClk1, hRent1, hLog1⟩ := h1
    obtain ⟨_, _, hClk2, hRent2, hLog2⟩ := h2
    have hClkEq : clock1 = clock2 :=
      core.result.Result.Ok.inj (Result.ok_injective (hClk1.symm.trans hClk2))
    subst hClkEq
    have hRentEq : rent1 = rent2 :=
      core.result.Result.Ok.inj (Result.ok_injective (hRent1.symm.trans hRent2))
    subst hRentEq
    have hLogEq : log1 = log2 :=
      (Prod.mk.inj (Result.ok_injective (hLog1.symm.trans hLog2))).2
    subst hLogEq
    rfl

/-- Purely `H`-independent source receipt and concrete payment reply extraction:
from `ConcreteRootAtEnv`, `terminalRoot`, and `poolAccountMeta` alone (NO oracle `H`,
NO `RuntimeSha256Value.digest`), derive the unique emitted `NativeReceiptSource` at `env`,
the exact `processTraceAt7S solanaSpec` log, and `OnReplies receipt.log (ConcreteVerifierAccepts dc lc)`. -/
theorem native_receipt_source_of_env
    {dc : DataCells} {lc : LamportCells} {pool : solana_pubkey.Pubkey}
    {bytes : PoolCellBytes} {lamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {create : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : AspisRefine.NativeSol.TransferLamportsPostState}
    {env : InvocationSyscalls7} {e : Execution21}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (root : ConcreteRootAtEnv dc lc pool bytes lamports natives create u s v w lp env e)
    (terminal : terminalRoot pool e) :
    ∃ receipt : NativeReceiptSource,
      receipt.env = env ∧
      nativeReceiptAt pool e receipt ∧
      OnReplies receipt.log (ConcreteVerifierAccepts dc lc) ∧
      match e with
      | .call ix infos _ _ _ _ _ =>
        processTraceAt7S solanaSpec env pool infos ix.data.slice [] = .ok (.Ok (), receipt.log)
      | _ => False := by
  obtain ⟨success, entry, _, _, attributed, _⟩ := root
  cases entry with
  | mk ix infos sg before after ok body eq prog proc _ _ _ _ _ =>
    cases eq
    obtain ⟨log, src⟩ :=
      (processAt7V_logged_iff solanaSpec env pool infos ix.data.slice (.Ok ())).mp proc
    obtain ⟨clock, rent, clockRun, rentRun, traced⟩ :=
      processTraceAt7S_terminal_of_magic env pool infos ix.data.slice log src terminal.2
    have hConcrete : OnReplies log (ConcreteVerifierAccepts dc lc) :=
      fun ix' infos' ret member returned =>
        concrete_of_payment_reply_cell
          (dispatched_verifier_is_payment metas env pool infos ix.data.slice log src
            ix' infos' (.Ok ret) member)
          (attributed ix infos sg before after ok body rfl log src ix' infos' ret member returned)
    exact ⟨⟨env, clock, rent, log⟩, rfl, ⟨prog, success, clockRun, rentRun, traced⟩, hConcrete, src⟩


#print axioms native_receipt_source_of_env
#print axioms nativeReceiptAt_unique_of_env
#print axioms concreteRoot_exists_env_of_terminal
#print axioms ConcreteRootAtEnv.toConcreteRoot
end AspisE2E.PortH.RuntimeNP
