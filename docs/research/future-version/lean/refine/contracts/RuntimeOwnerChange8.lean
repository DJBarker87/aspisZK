import AspisVaultWriteReduction7

/-! NAMED PENDING runtime row; NOT adopted.
Agave c4b48df969a9e4f121e14a389bd7bec34c752507,
transaction-context/src/instruction_accounts.rs:91-110 (set_owner).
The three checks, verbatim:

        if !self.is_owned_by_current_program() {
            return Err(InstructionError::ModifiedProgramId);
        }
        if !self.is_writable() {
            return Err(InstructionError::ModifiedProgramId);
        }
        if !is_zeroed(self.get_data()) {
            return Err(InstructionError::ModifiedProgramId);
        }

is_zeroed accepts empty or all-zero data. No executable check is added.
This necessary-condition projection concerns an actual owner-changing runtime
mutation, not arbitrary differences between instruction endpoints. Physical
atom granularity, current-program and writable linkage remain instance duties.
EntryOwner and RuntimeAtomic6 remain named pending hypotheses separately. -/
namespace AspisContracts
open Aeneas.Std AspisX2

/-- Exactly the three successful set_owner checks; no sufficiency claim about
all other runtime operations, allocation or account reachability. -/
def RuntimeOwnerChange8 (program oldOwner : solana_pubkey.Pubkey)
    (writable : Bool) (data : List U8) : Prop :=
  program = oldOwner ∧ writable = true ∧ ∀ b ∈ data, b = 0#u8

theorem RuntimeOwnerChange8_satisfier (owner : solana_pubkey.Pubkey) :
    RuntimeOwnerChange8 owner owner true [] :=
  ⟨rfl,rfl,by simp⟩

theorem RuntimeOwnerChange8_violator (program owner : solana_pubkey.Pubkey)
    (foreign : program ≠ owner) : ¬ RuntimeOwnerChange8 program owner true [] :=
  fun h => foreign h.1

#print axioms RuntimeOwnerChange8_satisfier
#print axioms RuntimeOwnerChange8_violator
end AspisContracts
