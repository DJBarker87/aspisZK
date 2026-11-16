import contracts.AccountWriteBoundary_poolWriteData
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo

/-! RuntimeCpi, moved-read / writable-set clause, trust rows 2026-11-12,
round 2f: CPI changes no unpassed or read-only account. This is the mutable
account-state projection of that clause. Key and flags stay fixed in the
AccountInfo metadata. No token transfer, SDK instruction builder behaviour,
Aspis plan, or payout-model RowB is assumed by this contract. -/
namespace AspisX2
open Aeneas Aeneas.Std

def instructionWritable (instruction : solana_instruction.Instruction)
    (key : solana_pubkey.Pubkey) : Prop :=
  ∃ am ∈ instruction.accounts.slice.val, am.pubkey = key ∧ am.is_writable = true

abbrev SignedInvocationPostState := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) →
  PhysicalAccountState → PhysicalAccountState

def _root_.AspisContracts.RuntimeCpi.poolFrame
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos seeds first second v d before,
    execute instruction infos seeds first second = .ok (.Ok (v,d)) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key

#print axioms AspisContracts.RuntimeCpi.poolFrame
end AspisX2
