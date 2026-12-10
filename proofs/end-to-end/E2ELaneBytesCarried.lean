import E2ELaneCodecBridge
import AspisAdapterSnapshot
import AspisPaymentConcrete
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried

/-!
# E2ELaneBytesCarried — what the adopted borrow rows give toward `LaneBytesShared`

Sixth pass.  `LaneBytesShared ai2 la` (E2ELaneCodecBridge) says: whatever the Pool's `try_borrow_data`
guard exposes for `ai2` is the `OwnedAccount.data la` of the verifier.  The adopted rows
`S2TrustedSdkBorrow.PoolBorrowCarried` (Pool side), `tryBorrowData` and `refDeref` (verifier side) each read
"the AccountInfo's own carried cell" through a cell interpretation.  They are about two different
interpretations (`cellBytes2` on `AspisX2` cells, `cellBytes1` on `AspisX1` cells) and the carrier map `dc`
between them is a free parameter.  This theorem derives `LaneBytesShared` from the rows plus ONE new
compatibility premise `hcompat` (the carrier map preserves cell contents at the CPI) and the facts that the
verifier snapshot account IS `dc`-image of `ai2` (`hsnap_acct`, provable by unfolding `verify_terminal_v1`
and `poolAccountInfoClone`; here a premise) and is in the S2-ENTRY domain.  No row is adopted here.
-/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.LaneBytesCarried
open Aeneas Aeneas.Std

theorem laneBytesShared_of_carried_rows
    (dc : AspisRefine.Payment.DataCells)
    (cellBytes2 : AspisX2.PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes2)
    (entryDomain : AspisX1.solana_account_info.AccountInfo → Prop)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData entryDomain cellBytes1 refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (ai2 : AspisX2.solana_account_info.AccountInfo)
    -- NEW compatibility premise: the carrier map preserves the cell contents
    (hcompat : cellBytes1 (dc ai2.data) = cellBytes2 ai2.data)
    (a3 : AspisX1.solana_account_info.AccountInfo) (hsnap_acct : a3.data = dc ai2.data)
    (hdom : entryDomain a3) (l1 l2 : Usize)
    (la : AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (hs : AspisX1.r1_pool_adapter.owned.snapshot a3 l1 l2 = .ok la)
    (htotal : ∃ b, AspisX1.r1_pool_adapter.owned.OwnedAccount.data la = .ok (.Ok b)) :
    AspisE2E.LaneCodec.LaneBytesShared ai2 la := by
  intro p g data hp hg hd
  obtain ⟨b, hb⟩ := htotal
  have h1 : data = cellBytes2 ai2.data := by
    rcases p with ⟨p1, p2⟩
    simp only at hg
    subst hg
    exact carried ai2 g p2 data hp hd
  have h2 : b = cellBytes1 a3.data :=
    AspisRefine.Adapter.snapshot_data entryDomain cellBytes1 refBytes borrow deref a3 hdom l1 l2 la b hs hb
  rw [hsnap_acct, hcompat, ← h1] at h2
  rw [← h2]
  exact hb

#print axioms laneBytesShared_of_carried_rows

end AspisE2E.LaneBytesCarried
end
