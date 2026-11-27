import AspisStateRawPoolOutcome4
import AspisVaultRootAccounting16

/-! Dispatcher facts for the source computation selected by the raw outcome.
No independently supplied handler-success or SourceLog premise. -/
noncomputable section
namespace AspisRefine.State.RawSource4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 VaultCons.Hybrid16 VaultConfig
open AspisRefine.State.Log5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The SAME successful computed processor log belongs to one of the four
emitted handlers. This is source inversion, not an all-handler preservation
assertion or an assumed ComputedRoot16 package. -/
theorem process_source4 (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 pool accounts data [] = .ok (.Ok (),log)) :
    ∃ kind, Write6.SourceLog solana pool accounts kind log := by
  unfold processTrace5 at computed
  trace_steps computed
  all_goals
    have he := Result.ok_injective computed
    cases he
    have dispatch : dispatchTrace5 pool accounts data [] = .ok (.Ok (.Ok ()),log) := by
      assumption
    unfold dispatchTrace5 at dispatch
    trace_steps dispatch
    all_goals
      have he := Result.ok_injective dispatch
      try casesm* _ × _
      cases he
      try casesm* Unit
      first
      | exact ⟨.initialize,.«initialize» data _ _ _ _ (by assumption)⟩
      | exact ⟨.checkpoint,.checkpoint data _ _ _ _ (by assumption)⟩
      | exact ⟨.deposit,.deposit data _ _ _ _ (by assumption)⟩
      | exact ⟨.terminal,.terminal data _ _ _ _ _ (by assumption)⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @process_source4
#print axioms process_source4
end AspisRefine.State.RawSource4
end
