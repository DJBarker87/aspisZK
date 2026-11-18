import AspisTransactionRealisation21

/-! ADOPTED runtime row, OWNER-DECISIONS-20261118.md §3 item 2:
"EntryOwner (P1-ACC round 34): at entry, the owner field a program sees for each account is that account's actual
   owner."
The exact clause is recorded in P1-ACC-20261116.md, "Owner decision,
18 November 2026, and resumption", and P1-ACC-ROUND34-ENTRY-OWNER.md.
`accounts` is the complete entry slice of this same actual selected root;
`root.pre` is its physical state after preprocessing, immediately before execution.
Every position, including duplicates, is covered. No success, Pool ownership,
post-state, data-length, or transaction.before equality is asserted. -/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

/-- Owner-only input serialization / SDK entrypoint deserialization contract. -/
def _root_.AspisContracts.EntryOwner
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ (i : Usize) (a : solana_account_info.AccountInfo),
    Slice.index_usize accounts i = .ok a → (root.pre a.key).copied_owner = a.owner

end AspisX2
namespace AspisRefine.EntryOwner35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- Nonempty structural test input, not a successful Pool instruction fixture. -/
def singleton (a : solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a] (by scalar_tac)

/-- Change only the owner projection for the contract's structural tests. -/
def owned (owner : solana_pubkey.Pubkey) (state : PhysicalAccountState) :
    PhysicalAccountState := fun key => { state key with copied_owner := owner }

/-- Nonvacuous satisfier. Final state, success flag and body are arbitrary:
the row constrains entry only and does not imply Pool ownership. -/
theorem satisfier (a : solana_account_info.AccountInfo)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (state final : PhysicalAccountState) (success : Bool) (body : Execution21) :
    AspisContracts.EntryOwner (singleton a)
      (.call ix (singleton a) signers (owned a.owner state) final success body) := by
  intro i b h
  have hb : a = b := by
    cases hn : i.val with
    | zero => simpa [Slice.index_usize, singleton, hn] using h
    | succ n => simp [Slice.index_usize, singleton, hn] at h
  subst b
  rfl

/-- A mismatching physical entry owner is rejected even when the final state
is unrestricted. This is a contract countermodel, not a validator execution. -/
theorem violator (a : solana_account_info.AccountInfo)
    (owner : solana_pubkey.Pubkey) (different : owner ≠ a.owner)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (state final : PhysicalAccountState) (success : Bool) (body : Execution21) :
    ¬ AspisContracts.EntryOwner (singleton a)
      (.call ix (singleton a) signers (owned owner state) final success body) := by
  intro row
  exact different (row 0#usize a (by simp [Slice.index_usize, singleton]))

#print AspisContracts.EntryOwner
#print satisfier
#print violator
#print axioms AspisContracts.EntryOwner
#print axioms satisfier
#print axioms violator
end AspisRefine.EntryOwner35
end
