import E2EPortHNightSharedReads

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisV8R19.MemoizedProgramLaw

def HasReads {A : Type} (n : Nat) (f : Oracle → Result A) : Prop :=
  ∃ p, Realizes p n f

theorem hasReads_const {A : Type} (n : Nat) (x : Result A) : HasReads n (fun _ => x) :=
  ⟨.done x, fun _ => ⟨rfl, Nat.zero_le n⟩⟩

theorem hasReads_bind {A B : Type} {n m : Nat}
    {f : Oracle → Result A} {g : A → Oracle → Result B}
    (head : HasReads n f) (tail : ∀ a, HasReads m (g a)) :
    HasReads (n + m) (fun H => do let a ← f H; g a H) := by
  obtain ⟨p, hp⟩ := head
  let k := fun a => Classical.choose (tail a)
  exact ⟨readBind p k, realizes_bind hp (fun a => Classical.choose_spec (tail a))⟩

theorem hasReads_before {A B : Type} {n : Nat} (x : Result A) {k : A → Oracle → Result B}
    (tail : ∀ a, HasReads n (k a)) :
    HasReads n (fun H => do let a ← x; k a H) := by
  simpa only [Nat.zero_add] using hasReads_bind (hasReads_const 0 x) tail

theorem hasReads_after {A B : Type} {n : Nat} {f : Oracle → Result A} (k : A → Result B)
    (head : HasReads n f) :
    HasReads n (fun H => do let a ← f H; k a) := by
  exact hasReads_bind head (fun a => hasReads_const 0 (k a))

private theorem logged_reply_program (dc : DataCells) (lc : LamportCells)
    (st : Unit × List (VerifierRecord Unit)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) :
    HasReads 1585 (fun H => (loggedVerifier (oracleSpec dc lc H).vr).invoke_for_return_data_v1 st ix infos) := by
  unfold loggedVerifier
  exact hasReads_after _ (verifier_reply_all_program dc lc ix infos)

private theorem return_decoder_independent {V : Type}
    (v : pair_forest_dispatch.PairForestVerifierRuntimeV1 V) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1PoolV1ProgramError v =
      ⟨fun _ _ => .ok error.PoolV1ProgramError.InvalidVerifierReturnData⟩ := rfl

/-- The actual dispatch builds the request and ordered slice before asking
the verifier. The decoder runs on that one reply, including a rejection. -/
theorem verifier_dispatch_program (dc : DataCells) (lc : LamportCells)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (st : Unit × List (VerifierRecord Unit)) :
    HasReads 1585 (fun H =>
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        (loggedVerifier (oracleSpec dc lc H).vr)
        plan proof master checkpoint lane registry program checkpoints st) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  repeat' first
    | apply hasReads_const
    | (apply hasReads_before; intro value; try casesm* _ × _)
    | split
    | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry])
  simp only [return_decoder_independent]
  apply hasReads_after
  apply logged_reply_program

#print axioms verifier_dispatch_program

end AspisE2E.PortH.Night.Sha
