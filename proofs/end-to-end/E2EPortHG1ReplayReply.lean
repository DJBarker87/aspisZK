import E2EPortHG1ReplayBytes
import E2EPortHG1ReplayNonterminal

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Pool AspisRefine.Payment
open AspisE2E.NativeJoin AspisBlitzRustConvW5

set_option autoImplicit false
noncomputable section

private theorem copy_u8 (xs : List U8) :
    List.clone core.clone.CloneU8.clone xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold List.clone at ih ⊢
    simp only [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone,
      ih, bind_tc_eq, bind_ok]
    rfl

private theorem copy_result (bytes : ResultBytes) (v : alloc.vec.Vec U8)
    (hv : v.slice.val = bytes.val) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice bytes) = .ok v := by
  unfold alloc.slice.Slice.to_vec Slice.clone
  rw [copy_u8]
  simp only [bind_tc_eq, bind_ok]
  congr 1
  apply alloc.vec.Vec.ext
  simpa only [Array.to_slice, Slice.from_val, alloc.vec.Vec.val] using hv.symm

variable (dc : DataCells) (lc : LamportCells) (H : AspisRefine.Oracle)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)

/-- The oracle verifier accepts on the snapshot taken from this specific
CPI. No return bytes are prescribed. -/
def SnapshotAccepted : Prop :=
  ∃ owned slot bytes, paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, slot) ∧
    entry (finish (dig H)) ix.program_id owned ix.data.slice slot = .ok (.Ok bytes)

/-- At the exact CPI snapshot, a positive campaign verdict suffices. -/
theorem snapshotAccepted_of_verdict (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (slot : SlotResult)
    (snapshot : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, slot))
    (accepted : rustVerdict H ⟨ix.program_id, owned, ix.data.slice, slot⟩ = true) :
    SnapshotAccepted dc lc H ix infos := by
  classical
  unfold rustVerdict at accepted
  obtain ⟨_, obs, hobs, _⟩ := of_decide_eq_true accepted
  obtain ⟨bytes, he⟩ := (observed_acceptance_iff (dig H)
    ⟨ix.program_id, owned, ix.data.slice, slot⟩).mp ⟨obs, hobs⟩
  exact ⟨owned, slot, bytes, snapshot, he⟩

/-- Under concrete execution and attribution of the source reply, oracle
acceptance on this same snapshot is necessary and sufficient for the
entire attributed reply. No global equation between digests is required. -/
theorem oracle_reply_iff (ret : InvocationReturnData)
    (source : ConcreteVerifierAccepts dc lc ix infos ret) :
    (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos = .ok (.Ok ret, ()) ↔
    SnapshotAccepted dc lc H ix infos := by
  dsimp only [oracleSpec, oracleVerifierRuntime]
  constructor
  · intro h
    obtain ⟨⟨owned, slot⟩, hs, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err _ => cases Result.ok_injective h
    | Ok bytes => exact ⟨owned, slot, bytes, hs, hr⟩
  · rintro ⟨owned, slot, bytes, hs, he⟩
    obtain ⟨actual, time, emitted, v, hm, ha, _, _, hret, hv⟩ := source
    rw [hs] at hm
    cases Result.ok_injective hm
    rw [← entry_emitted] at ha
    have hbytes := stage2_equal_bytes _ _ _ _ _ _ _ _ ha he
    subst emitted
    simp only [hs, bind_ok, he, copy_result bytes v hv, hret]

#print axioms snapshotAccepted_of_verdict
#print axioms oracle_reply_iff
end
end AspisE2E.PortH.G1
