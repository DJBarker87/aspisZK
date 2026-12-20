import E2EPortHNightChildSnapshot
import E2EPortHG4

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Payment

/-- Invert the actual take/map projection at an indexed verifier entry read.
The eighth CPI info (the executable program) has no verifier entry index. -/
theorem paymentCpiEntry_index
    (dc : DataCells) (lc : LamportCells) (infos : Slice solana_account_info.AccountInfo)
    (i : Usize) (raw : AspisX1.solana_account_info.AccountInfo)
    (hi : i.val < 7)
    (h : Slice.index_usize (paymentCpiEntry dc lc infos) i = .ok raw) :
    ∃ a, Slice.index_usize infos i = .ok a ∧
      raw = { accountToVerifier dc lc a with is_signer := false, is_writable := false } := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, cpi_entry_projection,
    List.getElem?_map, List.getElem?_take_of_lt hi] at h ⊢
  cases hInfo : infos.val[i.val]? with
  | none => simp [hInfo] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    rw [hInfo] at h
    exact (Result.ok_injective h).symm

/-- Recover the physical owner and successful copied data from the selected
child's pre-state. The lamports clause concerns the transported account cell:
the translated OwnedAccount snapshot does not read lamports. -/
theorem child_snapshot_account
    (dc : DataCells) (lc : LamportCells)
    (cellBytes : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (cellLamports : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell U64) → U64)
    (refBytes : AspisX1.core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (child : Execution21) (infos : Slice solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount) (slot : SlotResult)
    (run : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, slot))
    (owner : AspisContracts.EntryOwner infos child)
    (data : AspisContracts.EntryData (cellBytes ∘ dc) infos child)
    (lamports : AspisContracts.EntryLamports (cellLamports ∘ lc) infos child)
    (i : Fin 7) :
    let idx : Usize := UScalar.ofNatCore i.val (by scalar_tac)
    ∃ a raw copy,
      Slice.index_usize infos idx = .ok a ∧
      Slice.index_usize (paymentCpiEntry dc lc infos) idx = .ok raw ∧
      Slice.index_usize owned idx = .ok copy ∧ copy.key = a.key ∧
      copy.owner = (child.pre a.key).copied_owner ∧
      cellLamports raw.lamports = (child.pre a.key).copied_lamports ∧
      ∀ bytes, AspisX1.r1_pool_adapter.owned.OwnedAccount.data copy = .ok (.Ok bytes) →
        bytes = (child.pre a.key).copied_data.deref := by
  obtain ⟨raw, copy, lo, hi, hRaw, hCopy, hSnap⟩ :=
    (paymentOwnedEntry_indexed _ owned slot run).2 i
  let idx : Usize := UScalar.ofNatCore i.val (by scalar_tac)
  have hIdx : idx.val < 7 := by simp [idx]
  obtain ⟨a, hA, hRawEq⟩ := paymentCpiEntry_index dc lc infos idx raw hIdx hRaw
  have copiedFields := AspisRefine.Adapter.snapshot_metadata raw lo hi copy hSnap
  have key : raw.key = a.key := by rw [hRawEq]; rfl
  have rawOwner : raw.owner = a.owner := by rw [hRawEq]; rfl
  have rawData : raw.data = dc a.data := by rw [hRawEq]; rfl
  have rawLamports : raw.lamports = lc a.lamports := by rw [hRawEq]; rfl
  refine ⟨a, raw, copy, hA, hRaw, hCopy, copiedFields.1.trans key,
    (copiedFields.2.1.trans rawOwner).trans (owner idx a hA).symm, ?_, ?_⟩
  · rw [rawLamports]
    exact lamports idx a hA
  · intro bytes hBytes
    have domain := AspisE2E.PortH.G4.s2Entry_domain_of_snapshot_data raw lo hi copy bytes hSnap hBytes
    have read := AspisRefine.Adapter.snapshot_data _ cellBytes refBytes borrow deref
      raw domain lo hi copy bytes hSnap hBytes
    rw [rawData] at read
    exact read.trans (data idx a hA)

#print axioms paymentCpiEntry_index
#print axioms child_snapshot_account

end AspisE2E.PortH.Night.Sha
