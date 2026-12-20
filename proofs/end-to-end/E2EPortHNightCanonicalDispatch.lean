import E2EPortHNightCanonicalReply
import E2EPortHNightSharedVerification

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

abbrev VerifierHost := pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit

/-- An oracle-independent prefix either stops or reaches one concrete CPI.
The continuation receives the returned ABI result, including rejection. -/
inductive VerifierCut (A : Type) where
  | stop (result : Result A)
  | call (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (next : Reply → Result A)

def VerifierCut.run {A : Type} : VerifierCut A → VerifierHost → Result A
  | .stop r, _ => r
  | .call ix infos next, host => do
    let r ← host.invoke_for_return_data_v1 () ix infos
    next r

def VerifierCut.reads {A : Type} (dc : DataCells) (lc : LamportCells) :
    VerifierCut A → ReadProgram A
  | .stop r => .done r
  | .call ix infos next => readBind (canonicalReplyReads dc lc ix infos) fun r => .done (next r)

theorem VerifierCut.reads_exact {A : Type} (cut : VerifierCut A)
    (dc : DataCells) (lc : LamportCells) (H : Oracle) :
    (eval H (cut.reads dc lc)).2 = cut.run (oracleSpec dc lc H).vr ∧
    (eval H (cut.reads dc lc)).1.length ≤ 1585 ∧
    (eval H (cut.reads dc lc)).1 =
      match cut with
      | .stop _ => []
      | .call ix infos _ => (eval H (canonicalReplyReads dc lc ix infos)).1 := by
  cases cut with
  | stop r => exact ⟨rfl, Nat.zero_le _, rfl⟩
  | call ix infos next =>
    obtain ⟨reply, bound, _⟩ := canonicalReplyReads_exact dc lc ix infos H
    dsimp only [VerifierCut.run, VerifierCut.reads]
    rw [readBind_eval, ← reply]
    rcases h : eval H (canonicalReplyReads dc lc ix infos) with ⟨before, result⟩
    rw [h] at bound
    rcases AspisE2E.PoolCostF.result_trichotomy result with ⟨r, rfl⟩ | ⟨err, rfl⟩ | rfl
    · simp only [eval, List.append_nil, bind_ok]
      exact ⟨rfl, bound, rfl⟩
    · exact ⟨by rw [bind_fail]; rfl, bound, rfl⟩
    · exact ⟨by rw [bind_div]; rfl, bound, rfl⟩

def HasVerifierCut {A : Type} (f : VerifierHost → Result A) : Prop :=
  ∃ cut : VerifierCut A, ∀ host, cut.run host = f host

theorem cut_const {A : Type} (r : Result A) : HasVerifierCut (fun _ => r) :=
  ⟨.stop r, fun _ => rfl⟩

theorem cut_before {A B : Type} (r : Result A) {k : A → VerifierHost → Result B}
    (tail : ∀ a, HasVerifierCut (k a)) :
    HasVerifierCut (fun host => do let a ← r; k a host) := by
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
  · simpa only [bind_tc_eq, bind_ok] using tail a
  · simpa only [bind_tc_eq, bind_fail] using cut_const (Result.fail err : Result B)
  · simpa only [bind_tc_eq, bind_div] using cut_const (Result.div : Result B)

theorem cut_after {A B : Type} {f : VerifierHost → Result A} (k : A → Result B)
    (head : HasVerifierCut f) :
    HasVerifierCut (fun host => do let a ← f host; k a) := by
  obtain ⟨cut, eq⟩ := head
  cases cut with
  | stop r =>
    refine ⟨.stop (r >>= k), fun host => ?_⟩
    dsimp only
    rw [← eq host]
    rfl
  | call ix infos next =>
    refine ⟨.call ix infos (fun r => next r >>= k), fun host => ?_⟩
    dsimp only
    rw [← eq host]
    simp only [VerifierCut.run, bind_tc_eq, Aeneas.Std.bind_assoc]

private theorem decoder_independent {V : Type}
    (v : pair_forest_dispatch.PairForestVerifierRuntimeV1 V) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1PoolV1ProgramError v =
      ⟨fun _ _ => .ok error.PoolV1ProgramError.InvalidVerifierReturnData⟩ := rfl

private theorem logged_cut (st : Unit × List (VerifierRecord Unit))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    HasVerifierCut (fun host => (loggedVerifier host).invoke_for_return_data_v1 st ix infos) := by
  rcases st with ⟨⟨⟩, prior⟩
  exact ⟨.call ix infos (fun (answer, after) =>
    .ok (answer, after, prior ++ [.invoke_for_return_data () after ix infos answer])),
    fun _ => rfl⟩

/-- Factor the actual translated instruction construction at its unique
verifier invocation. The instruction and account slice are selected before
running any verifier digest, and the translated return decoder follows
the recorded reply. -/
theorem verifier_dispatch_cut
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo)
    (st : Unit × List (VerifierRecord Unit)) :
    HasVerifierCut (fun host =>
      pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        (loggedVerifier host) plan proof master checkpoint lane registry program checkpoints st) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  repeat' first
    | apply cut_const
    | (apply cut_before; intro value; try casesm* _ × _)
    | split
    | (fail_if_no_progress dsimp only [Aeneas.Std.uncurry])
  simp only [decoder_independent]
  apply cut_after
  exact logged_cut _ _ _

#print axioms VerifierCut.reads_exact
#print axioms verifier_dispatch_cut

end AspisE2E.PortH.Night.Sha
