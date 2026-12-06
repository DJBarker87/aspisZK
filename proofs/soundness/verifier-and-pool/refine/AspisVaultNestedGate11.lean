import AspisStateDispatcherLogs5

/-! Source fact closing the nested-Pool possibility: the pinned dispatcher
rejects a non-transaction-level invocation before any logged CPI or WRITE.
Return-data clearing is retained; no assertion of physical whole-copy rollback.
Stack-height observations must use RuntimeStackHeight (deployed syscall), not
the translator's host-test fallback. -/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Gate11
open Aeneas Aeneas.Std AspisX2 AspisRefine.State.Log5
open AspisRefine.Pool.Combined30

theorem nested_no_calls11
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (height top : Usize)
    (stack : processor.runtime_stack_height_v1 = .ok height)
    (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
    (nested : height ≠ top)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 program accounts data [] = .ok (answer,log)) : log = [] := by
  have neq : (height != top) = true := by simpa only [bne_iff_ne] using nested
  unfold processTrace5 processor.require_transaction_level_invocation_v1 at computed
  simp only [StateT.instMonad,Bind.bind,StateT.bind,StateT.pure,
    MonadLift.monadLift,liftM,MonadLiftT.monadLift,plain,
    stack,constant,Aeneas.Std.bind_ok,Aeneas.Std.lift,
    Aeneas.Std.uncurry,neq,↓reduceIte] at computed
  trace_steps computed
  all_goals
    have equal := Result.ok_injective computed
    cases equal
    rfl

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @nested_no_calls11
#print axioms nested_no_calls11
end AspisRefine.Pool.VaultConfig.Gate11
end
