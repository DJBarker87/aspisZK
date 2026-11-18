import AspisBorrowCarriedRead1
import contracts.EntryLamports
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt
import contracts.RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt

/-! Round 2 interface diagnostics. No sequence applicability is asserted.
The full emitted arguments, not just a transaction position, determine a pure
copy result. EntryData with one cell interpretation similarly fixes a carried
handle's bytes. These are consequences, not additional trust assumptions. -/
namespace AspisRefine.BorrowFix2
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.BorrowFix1
open AspisContracts.RuntimeCpi_S2TrustedSdkBorrow

/-- Explicit caller/source link at one reached copy boundary. -/
def EmittedOneAt2 (execute : Nat → SignedCopyOneSemantics) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize) : Prop :=
  execute n ix infos seeds index = account_write.invoke_signed_copy_v1 ix infos seeds index

def EmittedTwoAt2 (execute : Nat → SignedCopyTwoSemantics) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize) : Prop :=
  execute n ix infos seeds first second =
    account_write.invoke_signed_copy_two_v1 ix infos seeds first second

def EmittedOwnerAt2 (execute : Nat → OwnerCopySemantics1) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (ownerIndex index : Usize) : Prop :=
  execute n ix infos seeds ownerIndex index =
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds ownerIndex index

/-- Equal complete arguments at two linked occurrences force equal results. -/
theorem equal_arguments_one2 (execute : Nat → SignedCopyOneSemantics) (n m : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (linkN : EmittedOneAt2 execute n ix infos seeds index)
    (linkM : EmittedOneAt2 execute m ix infos seeds index) :
    execute n ix infos seeds index = execute m ix infos seeds index := linkN.trans linkM.symm

theorem equal_arguments_two2 (execute : Nat → SignedCopyTwoSemantics) (n m : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (linkN : EmittedTwoAt2 execute n ix infos seeds first second)
    (linkM : EmittedTwoAt2 execute m ix infos seeds first second) :
    execute n ix infos seeds first second = execute m ix infos seeds first second := linkN.trans linkM.symm

theorem equal_arguments_owner2 (execute : Nat → OwnerCopySemantics1) (n m : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (ownerIndex index : Usize)
    (linkN : EmittedOwnerAt2 execute n ix infos seeds ownerIndex index)
    (linkM : EmittedOwnerAt2 execute m ix infos seeds ownerIndex index) :
    execute n ix infos seeds ownerIndex index = execute m ix infos seeds ownerIndex index :=
  linkN.trans linkM.symm

/-- C1 plus the source link freezes just the selected equal-argument copies,
not all physical states. Successful source read-back is an explicit premise. -/
theorem equal_arguments_selected_posts2 (execute : Nat → SignedCopyOneSemantics)
    (calls : List Execution21) (n m : Nat) (rN rM : Execution21)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (linkN : EmittedOneAt2 execute n ix infos seeds index)
    (linkM : EmittedOneAt2 execute m ix infos seeds index)
    (rowN : copyOneStateAt execute calls n ix infos seeds index rN)
    (rowM : copyOneStateAt execute calls m ix infos seeds index rM)
    (reachN : ReachedCall calls n ix infos rN) (reachM : ReachedCall calls m ix infos rM)
    (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos index = .ok a)
    (copy : account_write.AccountCopyV1)
    (success : execute n ix infos seeds index = .ok (.Ok copy)) :
    rN.post a.key = rM.post a.key := by
  have successM : execute m ix infos seeds index = .ok (.Ok copy) :=
    (equal_arguments_one2 execute n m ix infos seeds index linkN linkM).symm.trans success
  exact (rowN reachN copy a success member).trans (rowM reachM copy a successM member).symm

/-- One cellBytes fixes entry bytes whenever the same carried data cell recurs.
S2-ENTRY's fresh nonduplicate cells justify fresh entry reconstruction; it does
not identify Rc equality with account-key equality across occurrences. -/
theorem repeated_handle_entry_data2 (cellBytes : PoolCellBytes)
    (accounts0 accounts1 : Slice solana_account_info.AccountInfo) (r0 r1 : Execution21)
    (entry0 : AspisContracts.EntryData cellBytes accounts0 r0)
    (entry1 : AspisContracts.EntryData cellBytes accounts1 r1)
    (i0 i1 : Usize) (a0 a1 : solana_account_info.AccountInfo)
    (member0 : Slice.index_usize accounts0 i0 = .ok a0)
    (member1 : Slice.index_usize accounts1 i1 = .ok a1) (same : a0.data = a1.data) :
    (r0.pre a0.key).copied_data.deref = (r1.pre a1.key).copied_data.deref :=
  (entry0 i0 a0 member0).symm.trans ((congrArg cellBytes same).trans (entry1 i1 a1 member1))

theorem changing_entries_fresh_cells2 (cellBytes : PoolCellBytes)
    (accounts0 accounts1 : Slice solana_account_info.AccountInfo) (r0 r1 : Execution21)
    (entry0 : AspisContracts.EntryData cellBytes accounts0 r0)
    (entry1 : AspisContracts.EntryData cellBytes accounts1 r1)
    (i : Usize) (a0 a1 : solana_account_info.AccountInfo)
    (member0 : Slice.index_usize accounts0 i = .ok a0)
    (member1 : Slice.index_usize accounts1 i = .ok a1)
    (changed : (r0.pre a0.key).copied_data.deref ≠ (r1.pre a1.key).copied_data.deref) :
    a0.data ≠ a1.data ∧ a0 ≠ a1 ∧ accounts0 ≠ accounts1 := by
  have cells : a0.data ≠ a1.data := fun same => changed
    (repeated_handle_entry_data2 cellBytes accounts0 accounts1 r0 r1 entry0 entry1 i i a0 a1 member0 member1 same)
  have handles : a0 ≠ a1 := fun same => cells (congrArg (fun a => a.data) same)
  refine ⟨cells,handles,?_⟩
  intro same
  subst accounts1
  exact handles (Result.ok_injective (member0.symm.trans member1))

#print axioms equal_arguments_one2
#print axioms equal_arguments_two2
#print axioms equal_arguments_owner2
#print axioms equal_arguments_selected_posts2
#print axioms repeated_handle_entry_data2
#print axioms changing_entries_fresh_cells2
end AspisRefine.BorrowFix2
