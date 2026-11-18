import contracts.S2TrustedSdkBorrow_PoolBorrowCarried
import AspisTransactionRealisation21

/-! ADOPTED runtime input-deserialization row, OWNER-DECISIONS-20261118 item 7.
This occurrence's actual complete entry slice carries root.pre data, including
duplicates. EntryOwner is owner-only and does not cover this statement.
Runtime-class twin of EntryOwner; not a source theorem or whole-handler premise. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

def _root_.AspisContracts.EntryData (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellBytes a.data = (root.pre a.key).copied_data.deref

#print axioms AspisContracts.EntryData
end AspisX2
