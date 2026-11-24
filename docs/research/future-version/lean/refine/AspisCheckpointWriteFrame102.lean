import AspisDepositLayer1Statement10

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix102
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10

/-- The data frame of two full-account write occurrences. This does not
identify the occurrences with the body of a checkpoint execution. -/
theorem checkpoint_write_frame102
    (checkpoint master : solana_account_info.AccountInfo)
    (distinct : master.key ≠ checkpoint.key)
    (cs ms : Usize) (ci mi : Slice U8) (before middle after : PhysicalAccountState)
    (clen : (before checkpoint.key).copied_data.deref.val.length = cs.val)
    (mlen : (before master.key).copied_data.deref.val.length = ms.val)
    (csize : ci.val.length = cs.val) (msize : mi.val.length = ms.val)
    (cw : account_write.write_account_data_v1 checkpoint 0#usize cs ci = .ok (.Ok ()))
    (mw : account_write.write_account_data_v1 master 0#usize ms mi = .ok (.Ok ()))
    (cocc : WriteAt10 checkpoint 0#usize cs ci before middle)
    (mocc : WriteAt10 master 0#usize ms mi middle after) :
    (after checkpoint.key).copied_data.deref.val = ci.val ∧
    (after master.key).copied_data.deref.val = mi.val ∧
    ∀ key, key ≠ checkpoint.key → key ≠ master.key →
      (after key).copied_data = (before key).copied_data := by
  have c := cocc (by simp) (by simpa using csize.symm) (by rw [clen]) cw
  have midlen : (middle master.key).copied_data.deref.val.length = ms.val := by
    rw [c.2.2.2 master.key distinct, mlen]
  have m := mocc (by simp) (by simpa using msize.symm) (by rw [midlen]) mw
  refine ⟨?_, ?_, ?_⟩
  · rw [m.2.2.2 checkpoint.key (Ne.symm distinct)]
    simpa [clen] using c.2.2.1
  · simpa [midlen] using m.2.2.1
  · intro key hc hm
    rw [m.2.2.2 key hm, c.2.2.2 key hc]

#print axioms checkpoint_write_frame102
end AspisRefine.BorrowFix102
end
