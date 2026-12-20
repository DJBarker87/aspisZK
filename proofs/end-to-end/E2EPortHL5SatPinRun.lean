import E2EPortHL5SatPinPayment

/-! Compose the paid-create observations with the selected native
initialization proof. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32 AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.NativeSol
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.OracleRow AspisX2.PortS

namespace Batch

theorem paymentLog_signed (b : Batch) {st : PhysicalAccountState} {fs : List Fixture}
    (h : b.Ready st fs) : b.PaymentLog b.signed st fs := by
  induction fs generalizing st with
  | nil => trivial
  | cons f fs ih =>
    have hf := h.sub f (List.mem_cons_self ..)
    have hp : b.signed f.ix (b.infos f) (b.seeds f) st = applyPaid f st := by
      simp only [signed, b.found hf, h.head, ↓reduceIte]
    change f.Payment st (b.signed f.ix (b.infos f) (b.seeds f) st) ∧
      b.PaymentLog b.signed (b.signed f.ix (b.infos f) (b.seeds f) st) fs
    rw [hp]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ih h.tail⟩
    · simp [applyPaid, Fixture.fresh]
    · have hfunds := h.head.2.2
      simpa [applyPaid, f.apart, debit_val] using Nat.sub_add_cancel hfunds
    · simp [applyPaid, f.apart]
    · simp [applyPaid, f.apart]

#print axioms paymentLog_signed

end Batch

namespace Nine.Input

variable {n : Nine} {x : Input n} {data : Slice U8} (y : x.Images data)

/-- The nine creation entries are the prefix of the selected initialization
log. Derive agreement with the paid model from rows on this prefix. -/
theorem run_of_creation_rows (p : x.Addresses) (r : x.Exempt)
    (wm : account_write.write_account_data_v1 x.ma 0#usize 384#usize y.master.to_slice = .ok (.Ok ()))
    (wl : ∀ i, account_write.write_account_data_v1 (x.la i) 0#usize 768#usize
      (y.image i).to_slice = .ok (.Ok ()))
    (sp : TerminalSpec) (env : InvocationSyscalls7)
    (rent : env.rent = .ok (.Ok x.rent))
    (top : ∃ h, env.stackHeight = .ok h ∧ solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok h)
    (clear : solana_program.program.set_return_data (Array.to_slice (Std.Array.empty Std.U8)) = .ok ())
    (u v : InvocationPostState) (sg : SignedInvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) (hw : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (hs : x.root.RootSuccess)
    (hf : RuntimeFaithfulPool33S sp env n.pool x.accounts data u sg v w lp x.root)
    (hframe : CopyOwnerAndAccountFrame sg)
    (hsys : SystemCreationLog n.sys u sg v w x.root.pre (n.batch.entries n.jobs))
    (hpay : n.batch.PaymentLog sg x.root.pre n.jobs) :
    processAt7V sp.host env n.pool x.accounts data = .ok (.Ok ()) ∧
    (x.root.post x.ma.key).copied_data.deref.val = y.master.to_slice.val ∧
    (∀ i, (x.root.post (x.la i).key).copied_data.deref.val = (y.image i).to_slice.val) ∧
    (x.root.post n.payer).copied_lamports.val + cost n.jobs = n.budget.val ∧
    (∀ k, k ≠ n.payer → k ∉ n.jobs.map Fixture.key → x.root.post k = x.root.pre k) := by
  exact run y p r wm wl sp env rent top clear u v sg w lp hw hs hf
    (n.batch.agrees_of_rows x.checks x.ready hframe hsys hpay)

#print axioms run_of_creation_rows

end Nine.Input
end AspisE2E.PortH.L5.Sat
