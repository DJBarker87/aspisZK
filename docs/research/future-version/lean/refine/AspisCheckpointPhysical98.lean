import contracts.AccountWriteBoundary_poolWriteData

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix98
open Aeneas Aeneas.Std AspisX2

/-- The physical effect of two successful full-account writes at distinct keys.
The post-state function is the adopted write-boundary interpretation; linking
these occurrences to a particular transaction remains a separate obligation. -/
theorem checkpoint_two_writes98 (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (checkpoint master : solana_account_info.AccountInfo)
    (distinct : master.key ≠ checkpoint.key)
    (cs ms : Usize) (ci mi : Slice U8) (before : PhysicalAccountState)
    (clen : (before checkpoint.key).copied_data.deref.val.length = cs.val)
    (mlen : (before master.key).copied_data.deref.val.length = ms.val)
    (csize : ci.val.length = cs.val) (msize : mi.val.length = ms.val)
    (cw : account_write.write_account_data_v1 checkpoint 0#usize cs ci = .ok (.Ok ()))
    (mw : account_write.write_account_data_v1 master 0#usize ms mi = .ok (.Ok ())) :
    let middle := post checkpoint 0#usize cs ci before
    let after := post master 0#usize ms mi middle
    (after checkpoint.key).copied_data.deref.val = ci.val ∧
    (after master.key).copied_data.deref.val = mi.val := by
  have c := row checkpoint 0#usize cs ci before (by simp) (by simpa using csize.symm)
    (by rw [clen]) cw
  have midlen : ((post checkpoint 0#usize cs ci before) master.key).copied_data.deref.val.length = ms.val := by
    rw [c.2.2.2 master.key distinct, mlen]
  have m := row master 0#usize ms mi (post checkpoint 0#usize cs ci before)
    (by simp) (by simpa using msize.symm) (by rw [midlen]) mw
  constructor
  · rw [m.2.2.2 checkpoint.key (Ne.symm distinct)]
    simpa [clen] using c.2.2.1
  · simpa [midlen] using m.2.2.1

#print axioms checkpoint_two_writes98
end AspisRefine.BorrowFix98
end
