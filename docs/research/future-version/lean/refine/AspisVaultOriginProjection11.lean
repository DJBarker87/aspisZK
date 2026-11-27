import AspisVaultCustodyBytes11
import AspisStateDispatcherLogs5

/-! The origin/trace PROJECTION of the adopted RUNTIME-CUSTODY21, applied to
the pinned Pool processor, and the RuntimeStackHeight boundary row. No custody
or state preservation conclusion occurs in these contracts. The instrumentation
is the existing processTrace5_simulation; its log includes every Pool primitive
CPI/WRITE. A PDA signer requires an actual Pool invoke_signed entry, so its
origin log is nonempty. This projection forgets which signed entry it was.
A non-Pool top-level root makes every such ancestor Pool invocation nested.
It does NOT assert that a non-Pool root excludes attempted Pool invocations.

RuntimeStackHeight trust-map row 66: runtime wrapper, stack-height wrapper.
Pinned processor.rs:1243-1264 explicitly binds the deployed target to the
get_stack_height syscall; the host fallback is NOT the deployed semantics.
SdkConstant row 30 supplies TRANSACTION_LEVEL_STACK_HEIGHT. This contract
needs only equality/inequality, not the numerical top-level height or word width.
Occurrence/source identity and deployed runtime feature linkage remain release
inputs of the existing complete/faithful trace row; no new source-preservation
assumption is substituted for the gate theorem.
-/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.State.Log5 AspisRefine.Pool.Combined30

/-- Runtime observations at a nested Pool origin. All fields are data. -/
structure PoolOrigin11 where
  accounts : Slice solana_account_info.AccountInfo
  data : Slice U8
  height : Usize
  top : Usize
  answer : core.result.Result Unit solana_program_error.ProgramError
  log : List (Entry processor.SolanaPoolCpiRuntimeV1)

/-- Exact needed projection of RuntimeStackHeight + SdkConstant, at a nested
occurrence. The source equation is supplied separately by the trace row. -/
def _root_.AspisContracts.RuntimeStackHeight.nested11 (o : PoolOrigin11) : Prop :=
  processor.runtime_stack_height_v1 = .ok o.height ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok o.top ∧ o.height ≠ o.top

/-- An actual PDA signer below a non-Pool root has an originating nested Pool
source invocation with a nonempty computed primitive log. This is occurrence
identity/faithful trace plus signer-origin, not an endpoint constraint. It can
be contradicted by source rejection; it does not assume rejection. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11
    (root pool pda : solana_pubkey.Pubkey) (events : List Step11) : Prop :=
  Canonical11 pool pda → root ≠ pool →
  ∀ e ∈ events, pda ∈ e.signers → ∃ origin : PoolOrigin11,
    AspisContracts.RuntimeStackHeight.nested11 origin ∧
    processTrace5 pool origin.accounts origin.data [] = .ok (origin.answer,origin.log) ∧
    origin.log ≠ []

end AspisX2
end
