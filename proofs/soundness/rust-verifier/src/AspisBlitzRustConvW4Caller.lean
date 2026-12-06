import AspisStage2Entry

/-! The first caller check is independent of the verifier and oracle. -/
set_option autoImplicit false
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine.Stage2

def wrongAccountCount (accounts : Slice r1_pool_adapter.owned.OwnedAccount) : Bool :=
  Slice.len accounts != 7#usize

theorem entry_wrong_account_count {α : Type}
    (next : Statement → AspisRefine.Join.Public → Slice U8 →
      Result (core.result.Result α solana_program_error.ProgramError))
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bad : wrongAccountCount accounts = true) :
    entry next program_id accounts data slot =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData) := by
  unfold wrongAccountCount at bad
  unfold entry
  rw [if_pos bad]

#check entry_wrong_account_count
#print axioms entry_wrong_account_count
end AspisBlitzRustConvW4
