import E2EPortHNightVerifierQueries

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine
open AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined30.PortS
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisE2E.PortH.Night.QueryForm

/-- Change program carriers without changing either requests or continuations. -/
def memoProgram {Q A B : Type} : HonestCall.Program Q A B → Program Q A B
  | .done r => .done r
  | .ask q next => .ask q fun a => memoProgram (next a)

theorem memoProgram_eval {Q A B : Type} (H : Q → A) (p : HonestCall.Program Q A B) :
    eval H (memoProgram p) = (hcHistory H p, hcEval H p) := by
  induction p with
  | done _ => rfl
  | ask q next ih => simp only [memoProgram, eval, hcHistory, hcEval, ih]

abbrev ReadProgram (A : Type) := Program Bytes State (Result A)

/-- Outer failure and divergence retain all reads so far and run no continuation. -/
def readBind {A B : Type} (p : ReadProgram A) (k : A → ReadProgram B) : ReadProgram B :=
  AspisV8R19.OracleProgramOps.bind p fun r =>
    match r.match with
    | .ok a => k a
    | .vis (.fail e) _ => .done (.fail e)
    | .div => .done .div

theorem readBind_eval {A B : Type} (p : ReadProgram A) (k : A → ReadProgram B) (H : Oracle) :
    eval H (readBind p k) =
      let (before, r) := eval H p
      match r.match with
      | .ok a => let (after, s) := eval H (k a); (before ++ after, s)
      | .vis (.fail e) _ => (before, .fail e)
      | .div => (before, .div) := by
  unfold readBind
  rw [AspisV8R19.OracleProgramOps.eval_bind]
  rcases he : eval H p with ⟨before, r⟩
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
  · cases eval H (k a)
    rfl
  · change (before ++ [], (Result.fail e : Result B)) = (before, .fail e)
    rw [List.append_nil]
  · change (before ++ [], (Result.div : Result B)) = (before, .div)
    rw [List.append_nil]

/-- A witness is chosen before the oracle is supplied. The bound applies to
each execution, including all error leaves. -/
def Realizes {A : Type} (p : ReadProgram A) (n : Nat) (f : Oracle → Result A) : Prop :=
  ∀ H, (eval H p).2 = f H ∧ (eval H p).1.length ≤ n

theorem realizes_bind {A B : Type} {p : ReadProgram A} {k : A → ReadProgram B}
    {f : Oracle → Result A} {g : A → Oracle → Result B} {n m : Nat}
    (head : Realizes p n f) (tail : ∀ a, Realizes (k a) m (g a)) :
    Realizes (readBind p k) (n + m) (fun H => do let a ← f H; g a H) := by
  intro H
  obtain ⟨value, cost⟩ := head H
  rw [readBind_eval]
  rcases he : eval H p with ⟨before, r⟩
  rw [he] at value cost
  change before.length ≤ n at cost
  dsimp only
  rw [← value]
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl
  · change (eval H (k a)).2 = (.ok a >>= fun a => g a H) ∧
      (before ++ (eval H (k a)).1).length ≤ n + m
    rw [bind_tc_eq, bind_ok, List.length_append]
    exact ⟨(tail a H).1, Nat.add_le_add cost (tail a H).2⟩
  · change Result.fail e = (.fail e >>= fun a => g a H) ∧ before.length ≤ n + m
    rw [bind_tc_eq, bind_fail]
    exact ⟨rfl, Nat.le_trans cost (Nat.le_add_right _ _)⟩
  · change Result.div = (.div >>= fun a => g a H) ∧ before.length ≤ n + m
    rw [bind_tc_eq, bind_div]
    exact ⟨rfl, Nat.le_trans cost (Nat.le_add_right _ _)⟩

theorem verifier_reply_all_program (dc : DataCells) (lc : LamportCells)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    ∃ p : ReadProgram Reply,
      Realizes p 1585 (fun H => (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos) := by
  rcases AspisE2E.PoolCostF.result_trichotomy (paymentOwnedEntry (paymentCpiEntry dc lc infos)) with
    ⟨⟨owned, clock⟩, snapshot⟩ | ⟨err, failed⟩ | diverged
  · let c : EntryContext := ⟨ix.program_id, owned, ix.data.slice, clock⟩
    obtain ⟨p, _, reply, _, bound⟩ := verifier_reply_program dc lc ix infos c snapshot rfl rfl
    refine ⟨memoProgram (hcMap (observedReply ix.program_id) p), fun H => ?_⟩
    rw [memoProgram_eval]
    exact ⟨reply H, (hcHistory_length H _).trans_le (bound H)⟩
  · refine ⟨.done (.fail err), fun H => ⟨?_, Nat.zero_le _⟩⟩
    change .fail err = (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos
    rw [verifier_reply_observed, failed, bind_fail]
  · refine ⟨.done .div, fun H => ⟨?_, Nat.zero_le _⟩⟩
    change .div = (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos
    rw [verifier_reply_observed, diverged, bind_div]

#print axioms memoProgram_eval
#print axioms readBind_eval
#print axioms realizes_bind
#print axioms verifier_reply_all_program

end AspisE2E.PortH.Night.Sha
