import E2EPortHG1MorningProofForward
import AspisBlitzRustConvW5Caller
import AspisAdapterScan

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ProofLayout

open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment
open AspisBlitzRustConvW5

set_option hygiene false in
local macro "entry_branch" : tactic =>
  `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.result.Result.map_err,
    r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
    r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
    bind_tc_eq, bind_ok, Result.ok.injEq, reduceCtorEq] at h)

/-- Successful Stage 2 preflight reads the proof from the exact tail of
owned slot zero. The source's length checks fix both slice endpoints. -/
theorem callerInputs_proof_slice
    (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (h : callerInputs c = .ok (.Ok (s, pub, proof))) :
    ∃ account : r1_pool_adapter.owned.OwnedAccount, ∃ bytes : Slice U8,
      Slice.index_usize c.accounts 0#usize = .ok account ∧
      r1_pool_adapter.owned.OwnedAccount.data account = .ok (.Ok bytes) ∧
      bytes.val.length = 56503 ∧
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bytes { start := 688#usize, «end» := 56503#usize } = .ok proof := by
  unfold callerInputs entry at h
  dsimp only at h
  split at h
  · simp at h
  rw [Parser.bind_eq_ok_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp at h
  rw [Parser.bind_eq_ok_iff] at h
  obtain ⟨validated, _, h⟩ := h
  cases validated with
  | Err _ => entry_branch
  | Ok val =>
    entry_branch
    rw [Parser.bind_eq_ok_iff] at h
    obtain ⟨account, accountAt, h⟩ := h
    rw [Parser.bind_eq_ok_iff] at h
    obtain ⟨read, accountData, h⟩ := h
    cases read with
    | Err _ => entry_branch
    | Ok bytes =>
      entry_branch
      rw [Parser.bind_eq_ok_iff] at h
      obtain ⟨_, _, h⟩ := h
      rw [Parser.bind_eq_ok_iff] at h
      obtain ⟨checkpoint, _, h⟩ := h
      cases checkpoint with
      | Err _ => entry_branch
      | Ok _ =>
        entry_branch
        rw [Adapter.afterstate_bytes, bind_ok, Parser.bind_eq_ok_iff] at h
        obtain ⟨endOpt, endRead, h⟩ := h
        cases endOpt with
        | none => simp at h
        | some stop =>
          dsimp only at h
          split at h
          · simp at h
          rename_i lengthGuard
          rw [Parser.bind_eq_ok_iff] at h
          obtain ⟨valid, _, h⟩ := h
          cases valid with
          | Err _ => entry_branch
          | Ok u =>
            entry_branch
            cases u
            rw [Adapter.proof_bytes, bind_ok] at h
            split at h
            · simp at h
            rename_i sizeGuard
            rw [Parser.bind_eq_ok_iff] at h
            obtain ⟨_, _, h⟩ := h
            rw [Parser.bind_eq_ok_iff] at h
            obtain ⟨tail, sourceSlice, result⟩ := h
            have size : val.proof_length = 55815#usize := by
              apply UScalar.eq_of_val_eq
              simpa using sizeGuard
            have stopEq : stop = 56503#usize := by
              have sum : Usize.checked_add 688#usize 55815#usize = some 56503#usize := by
                unfold Usize.checked_add core.num.checked_add_UScalar
                rw [Parser.usize_add_result 688#usize 55815#usize 56503#usize (by decide)]
                rfl
              rw [size, sum] at endRead
              exact (Option.some.inj (Result.ok_injective endRead)).symm
            have len : bytes.val.length = stop.val := by simpa using lengthGuard
            have tailEq : tail = proof :=
              congrArg Prod.snd (congrArg Prod.snd (core.result.Result.Ok.inj (Result.ok_injective result)))
            subst stop
            subst tail
            exact ⟨account, bytes, accountAt, accountData,
              len, sourceSlice⟩

/-- On the successful source preflight, the verifier's proof is the tail of
the original Pool proof account data under the adopted SDK borrow rows. -/
theorem forwardedProof_callerInputs_tail
    (dc : DataCells) (lc : LamportCells) (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (account : AspisX2.solana_account_info.AccountInfo) (c : EntryContext)
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (forwarded : Slice.index_usize infos 0#usize = .ok account)
    (snapshot : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (c.accounts, c.current_slot))
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (preflight : callerInputs c = .ok (.Ok (s, pub, proof))) :
    (cellBytes (dc account.data)).val.length = 56503 ∧
    proof.val = (cellBytes (dc account.data)).val.drop 688 := by
  obtain ⟨read, bytes, atRead, dataRead, length, slice⟩ :=
    callerInputs_proof_slice c s pub proof preflight
  obtain ⟨copy, atCopy, _, readback⟩ :=
    forwardedProof_bytes dc lc infos account c.accounts c.current_slot cellBytes refBytes
      borrow deref forwarded snapshot
  have same := Result.ok_injective (atRead.symm.trans atCopy)
  subst copy
  have exactBytes := readback bytes dataRead
  have range := Parser.range_index bytes 688#usize 56503#usize
    (by decide) (by simpa using length.ge)
  have equal := Result.ok_injective (slice.symm.trans range)
  have tailLen : (bytes.val.drop 688).length ≤ 55815 := by
    simp [List.length_drop, length]
  have exactTail : proof.val = bytes.val.drop 688 := by
    rw [equal]
    have startValue : (688#usize : Usize).val = 688 := by decide
    have endValue : (56503#usize : Usize).val = 56503 := by decide
    simp only [Parser.byteSlice, Slice.from_val, startValue, endValue]
    exact List.take_of_length_le tailLen
  simpa only [exactBytes] using And.intro length exactTail

/-- A successful Stage 2 result identifies a verifier continuation evaluated on
the exact proof tail of the forwarded account. -/
theorem forwardedProof_entry_success_tail {A : Type}
    (dc : DataCells) (lc : LamportCells) (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (account : AspisX2.solana_account_info.AccountInfo) (c : EntryContext)
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData
      AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (forwarded : Slice.index_usize infos 0#usize = .ok account)
    (snapshot : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (c.accounts, c.current_slot))
    (next : Statement → Join.Public → Slice U8 → Result (core.result.Result A solana_program_error.ProgramError))
    (out : A)
    (success : entry next c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)) :
    ∃ s pub proof, next s pub proof = .ok (.Ok out) ∧
      (cellBytes (dc account.data)).val.length = 56503 ∧
      proof.val = (cellBytes (dc account.data)).val.drop 688 := by
  obtain ⟨s, pub, proof, read, ran⟩ :=
    entry_caller_inputs next c.program_id c.accounts c.data c.current_slot out success
  have h : callerInputs c = .ok (.Ok (s, pub, proof)) := by cases c; exact read
  exact ⟨s, pub, proof, ran,
    forwardedProof_callerInputs_tail dc lc infos account c cellBytes refBytes borrow deref
      forwarded snapshot s pub proof h⟩

#print axioms callerInputs_proof_slice
#print axioms forwardedProof_callerInputs_tail
#print axioms forwardedProof_entry_success_tail
end AspisE2E.PortH.G1.ProofLayout
