import AspisVaultTerminalCalls
import contracts.SdkInstructionBuilders_poolCreateAccount
import contracts.SdkInstructionBuilders_poolTransfer
import contracts.SdkInstructionBuilders_poolAllocate
import contracts.SdkInstructionBuilders_poolAssign
import contracts.SdkInstructionBuilders_poolCreateAccountWithSeed
import contracts.SdkInstructionBuilders_poolAllocateWithSeed
import contracts.SdkInstructionBuilders_poolAssignWithSeed
import contracts.SdkConstant_poolSystemTokenDistinct

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

variable (create : AspisContracts.SdkInstructionBuilders.poolCreateAccount)
variable (transfer : AspisContracts.SdkInstructionBuilders.poolTransfer)
variable (allocate : AspisContracts.SdkInstructionBuilders.poolAllocate)
variable (assign : AspisContracts.SdkInstructionBuilders.poolAssign)
variable (createSeed : AspisContracts.SdkInstructionBuilders.poolCreateAccountWithSeed)
variable (allocateSeed : AspisContracts.SdkInstructionBuilders.poolAllocateWithSeed)
variable (assignSeed : AspisContracts.SdkInstructionBuilders.poolAssignWithSeed)
variable (distinctIds : AspisContracts.SdkConstant.poolSystemTokenDistinct)

/-- Legacy Token configuration-changing instructions, including ApproveChecked. -/
def Administrative (ix : solana_instruction.Instruction) : Prop :=
  ∃ token tag tail, vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
    ix.program_id = token ∧ ix.data.val = tag :: tail ∧
    (tag = 4#u8 ∨ tag = 6#u8 ∨ tag = 9#u8 ∨ tag = 13#u8)

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem system_built_not_token (ix : solana_instruction.Instruction)
    (built : SystemBuilt ix) (token : solana_pubkey.Pubkey)
    (ht : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) : ix.program_id ≠ token := by
  cases built with
  | create payer account lamports space owner h =>
    obtain ⟨system,hs,hi⟩ := create payer account lamports space owner ix h
    rw [hi]
    exact distinctIds system token hs ht
  | transfer payer account lamports h =>
    obtain ⟨system,hs,hi⟩ := transfer payer account lamports ix h
    rw [hi]
    exact distinctIds system token hs ht
  | allocate account space h =>
    obtain ⟨system,hs,hi⟩ := allocate account space ix h
    rw [hi]
    exact distinctIds system token hs ht
  | assign account owner h =>
    obtain ⟨system,hs,hi⟩ := assign account owner ix h
    rw [hi]
    exact distinctIds system token hs ht
  | createSeed payer account base seed lamports space owner h =>
    obtain ⟨system,hs,hi⟩ := createSeed payer account base seed lamports space owner ix h
    rw [hi]
    exact distinctIds system token hs ht
  | allocateSeed account base seed space owner h =>
    obtain ⟨system,hs,hi⟩ := allocateSeed account base seed space owner ix h
    rw [hi]
    exact distinctIds system token hs ht
  | assignSeed account base seed owner h =>
    obtain ⟨system,hs,hi⟩ := assignSeed account base seed owner ix h
    rw [hi]
    exact distinctIds system token hs ht

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem safe_no_admin (ix : solana_instruction.Instruction) (hs : SafeIx ix) : ¬ Administrative ix := by
  intro bad
  obtain ⟨token,tag,tail,ht,hprogram,hdata,hbad⟩ := bad
  rcases hs with sys | ⟨allowed,rest,hd,ha⟩
  · exact system_built_not_token create transfer allocate assign createSeed allocateSeed assignSeed distinctIds
      ix sys token ht hprogram
  · have he : allowed = tag := (List.cons.inj (hd.symm.trans hdata)).1
    subst tag
    rcases ha with rfl | rfl
    · have hn : ¬ ((12#u8) = 4#u8 ∨ (12#u8) = 6#u8 ∨ (12#u8) = 9#u8 ∨ (12#u8) = 13#u8) := by decide
      exact hn hbad
    · have hn : ¬ ((18#u8) = 4#u8 ∨ (18#u8) = 6#u8 ∨ (18#u8) = 9#u8 ∨ (18#u8) = 13#u8) := by decide
      exact hn hbad

include create transfer allocate assign createSeed allocateSeed assignSeed distinctIds in
theorem good_log_no_admin {R : Type} (state : R × List (CallRecord R)) (h : GoodLog state) :
    ∀ entry ∈ state.2, ¬ Administrative (instruction entry) := by
  intro entry member
  exact safe_no_admin create transfer allocate assign createSeed allocateSeed assignSeed distinctIds
    _ (h entry member)

#check @system_built_not_token
#print axioms system_built_not_token
#check @safe_no_admin
#print axioms safe_no_admin
#check @good_log_no_admin
#print axioms good_log_no_admin
end AspisRefine.Pool.VaultConfig
