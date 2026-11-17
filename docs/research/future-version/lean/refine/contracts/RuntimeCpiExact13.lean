import AspisX2.Types

/-! NAMED PENDING runtime row, NOT adopted.
Agave c4b48df969a9e4f121e14a389bd7bec34c752507:
program-runtime/src/cpi.rs:538-600 translates the Rust caller instruction.
Verbatim fragments at 593, 598-599:
  accounts.push(account_meta.clone());
  data: data.to_vec(),
  program_id: ix.program_id,
The C translation is at 676-742. The common invoke path at 796-808 passes
that translated instruction to prepare_next_cpi_instruction; 839-842 executes
it. invoke_context.rs:346-489 resolves the program/account indices and retains
the instruction data. Rejection before child execution asserts no child.

This row is about the Instruction requested at ONE actual invoke/invoke_signed
boundary. Ordered metas include duplicates and both flags. It does not equate
requested flags with effective AccountInfo privileges: invoke_context.rs:380-424
unions privileges for duplicate keys; 440-453 checks inherited/origin privileges.
The source-call/actual-boundary occurrence linkage is an instance obligation.
No successful source execution, completeness, source-log identity, seeds,
account-info equality, custody, safe-child or exclusion assertion is included.
-/
namespace AspisX2
open Aeneas.Std

/-- The actual caller argument and the actual translated child instruction.
Neither parameter may be replaced by a chosen source-safe instruction. -/
def _root_.AspisContracts.RuntimeCpiExact13
    (passed executed : solana_instruction.Instruction) : Prop :=
  executed.program_id = passed.program_id ∧
  executed.accounts = passed.accounts ∧ executed.data = passed.data
end AspisX2

namespace AspisContracts
open AspisX2

theorem RuntimeCpiExact13_satisfier (ix : solana_instruction.Instruction) :
    RuntimeCpiExact13 ix ix := ⟨rfl,rfl,rfl⟩

theorem RuntimeCpiExact13_eq (passed executed : solana_instruction.Instruction)
    (exactChild : RuntimeCpiExact13 passed executed) : executed = passed := by
  rcases passed with ⟨p,m,d⟩
  rcases executed with ⟨p',m',d'⟩
  rcases exactChild with ⟨hp,hm,hd⟩
  cases hp; cases hm; cases hd
  rfl

theorem RuntimeCpiExact13_program_violator
    (passed executed : solana_instruction.Instruction)
    (changed : executed.program_id ≠ passed.program_id) :
    ¬ RuntimeCpiExact13 passed executed := fun h => changed h.1

theorem RuntimeCpiExact13_metas_violator
    (passed executed : solana_instruction.Instruction)
    (changed : executed.accounts ≠ passed.accounts) :
    ¬ RuntimeCpiExact13 passed executed := fun h => changed h.2.1

theorem RuntimeCpiExact13_data_violator
    (passed executed : solana_instruction.Instruction)
    (changed : executed.data ≠ passed.data) :
    ¬ RuntimeCpiExact13 passed executed := fun h => changed h.2.2

#print axioms RuntimeCpiExact13_satisfier
#print axioms RuntimeCpiExact13_eq
#print axioms RuntimeCpiExact13_program_violator
#print axioms RuntimeCpiExact13_metas_violator
#print axioms RuntimeCpiExact13_data_violator
end AspisContracts
