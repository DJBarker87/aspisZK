import AspisTransactionRealisation21

/-! PENDING runtime input-deserialization row, owner decision via the other lead.
Included because full-copy consumers observe balances. No lamports accessor
semantics or borrow success is inferred. EntryOwner covers owner only. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

abbrev PoolCellLamports := alloc.rc.Rc (core.cell.RefCell U64) → U64

def _root_.AspisContracts.EntryLamports (cellLamports : PoolCellLamports)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellLamports a.lamports = (root.pre a.key).copied_lamports

#print axioms AspisContracts.EntryLamports
end AspisX2
