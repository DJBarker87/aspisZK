import E2EPortHL5SatPinRuntime

/-! The selected native initializer under readback, balance conservation,
and the existing System footprint. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32 AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.NativeSol AspisRefine.BorrowFix1 AspisRefine.Payment
open AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.OracleRow AspisX2.PortS

variable {n : Nine} {x : Input n}

/-- Source-selected infos place the target at index 1. Derive its exact
physical copy from the reached child's indexed readback. -/
theorem slot_copy_of_reached {idx : Usize} {a : AI} {seed : Signer} {f : Fixture}
    {calls : List Execution21} {i : Nat} {child : Execution21} {sg : SignedInvocationPostState}
    (hmem : f ∈ n.jobs)
    (h : n.Selected x.accounts x.pa x.sy x.cells idx seed f a)
    (hreach : ReachedCall calls i f.ix (n.infos f) child)
    (hcopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
      (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
      calls i f.ix (n.infos f) (n.seeds f) 0#usize 1#usize child)
    (hpost : child.post = sg f.ix (n.infos f) (n.seeds f) child.pre) :
    sg f.ix (n.infos f) (n.seeds f) child.pre f.key = f.fresh := by
  apply f.copy_of_reached hreach hcopy (x.checks.copy f hmem) _ h.key hpost
  rw [h.infos]
  simp [accountArgs, Slice.index_usize, Array.to_slice, Array.make]

variable {data : Slice U8} (y : x.Images data)

theorem run_of_system_footprint (p : x.Addresses) (r : x.Exempt)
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
    (hrow : AspisContracts.RuntimeCpi.poolSystem u sg)
    (hobs : n.batch.ObservedCreates sg x.root.pre n.jobs) :
    processAt7V sp.host env n.pool x.accounts data = .ok (.Ok ()) ∧
    (x.root.post x.ma.key).copied_data.deref.val = y.master.to_slice.val ∧
    (∀ i, (x.root.post (x.la i).key).copied_data.deref.val = (y.image i).to_slice.val) ∧
    (x.root.post n.payer).copied_lamports.val + cost n.jobs = n.budget.val ∧
    (∀ k, k ≠ n.payer → k ∉ n.jobs.map Fixture.key → x.root.post k = x.root.pre k) := by
  exact run y p r wm wl sp env rent top clear u v sg w lp hw hs hf
    (n.batch.agrees_of_runtime x.checks x.ready hrow x.paFlags.id hobs)

#print axioms slot_copy_of_reached
#print axioms run_of_system_footprint

end AspisE2E.PortH.L5.Sat.Nine.Input
