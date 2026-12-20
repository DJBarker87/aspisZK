import E2EPortHNightTerminalSplit
import E2EPortHNightCampaignStage2

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined30.PortS
open AspisR1 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

inductive ShaCall (R : Type) where
  | terminal (call : TerminalCall R)
  | direct (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)

def ShaCall.Answer {R : Type} : ShaCall R → Type
  | .terminal _ => Result (TerminalAnswer R)
  | .direct _ _ => Result Reply

def ShaCall.run {R : Type} (dc : DataCells) (lc : LamportCells) (H : Oracle) :
    (c : ShaCall R) → c.Answer
  | .terminal c => c.run dc lc H
  | .direct ix infos => (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos

def ShaCall.program {R : Type} (dc : DataCells) (lc : LamportCells) :
    (c : ShaCall R) → Program Bytes State c.Answer
  | .terminal c => c.program dc lc
  | .direct ix infos => Classical.choose (verifier_reply_all_program dc lc ix infos)

def ShaCall.isPool {R : Type} : ShaCall R → Bool
  | .terminal _ => true
  | .direct _ _ => false

def ShaCall.poolHistory {R : Type} (H : Oracle) : ShaCall R → ShaHistory
  | .terminal c => c.poolHistory H
  | .direct _ _ => []

theorem ShaCall.program_spec {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (c : ShaCall R) :
    (eval H (c.program dc lc)).2 = c.run dc lc H ∧
    ∃ verifier : ShaHistory, (eval H (c.program dc lc)).1 = c.poolHistory H ++ verifier ∧
      (c.poolHistory H).length ≤ 2 * c.isPool.toNat ∧ verifier.length ≤ 1585 := by
  cases c with
  | terminal c =>
    exact ⟨c.program_run dc lc H, c.program_history dc lc H⟩
  | direct ix infos =>
    obtain ⟨run, bound⟩ := (Classical.choose_spec (verifier_reply_all_program dc lc ix infos)) H
    exact ⟨run, _, rfl, Nat.le_refl _, bound⟩

structure ShaFrame (R : Type) where
  call : ShaCall R
  answer : call.Answer
  own : ShaHistory
  syscalls : ShaHistory

/-- A causal driver for the interpreted calls. Its state transition consumes
the exact returned operation outcome. The read logs are for proof accounting
and the driver receives only the reads it issued itself. -/
def shaCampaign {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S) :
    Nat → S → ShaHistory → Program Bytes State (List (ShaFrame R))
  | 0, _, _ => .done []
  | n + 1, state, own =>
    bind (OracleProgramRecording.record (select state own)) fun a =>
    bind (OracleProgramRecording.record (a.2.program dc lc)) fun r =>
    bind (shaCampaign dc lc select step n (step state a.2 r.2) (own ++ a.1)) fun rest =>
    .done (⟨a.2, r.2, a.1, r.1⟩ :: rest)

theorem shaCampaign_trace {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (shaCampaign dc lc select step n state own)
    run.2.length = n ∧ run.1 = run.2.flatMap (fun f => f.own ++ f.syscalls) ∧
    ∀ f ∈ run.2, f.answer = f.call.run dc lc H ∧
      ∃ verifier : ShaHistory, f.syscalls = f.call.poolHistory H ++ verifier ∧
        (f.call.poolHistory H).length ≤ 2 * f.call.isPool.toNat ∧ verifier.length ≤ 1585 := by
  induction n generalizing state own with
  | zero => simp [shaCampaign, eval]
  | succ n ih =>
    dsimp only
    rw [shaCampaign, eval_bind, OracleProgramRecording.eval_record]
    dsimp only
    rw [eval_bind, OracleProgramRecording.eval_record]
    dsimp only
    rw [eval_bind]
    simp only [eval, List.append_nil]
    generalize ha : eval H (select state own) = a
    generalize hr : eval H (a.2.program dc lc) = r
    have next := ih (step state a.2 r.2) (own ++ a.1)
    obtain ⟨len, history, tailRows⟩ := next
    refine ⟨congrArg Nat.succ len, ?_, ?_⟩
    · rw [history]
      simp only [List.flatMap_cons, List.append_assoc]
    · intro f member
      rcases List.mem_cons.mp member with rfl | elsewhere
      · have spec := ShaCall.program_spec dc lc H a.2
        simpa only [hr] using spec
      · exact tailRows f elsewhere

private theorem frame_cost {R : Type} (H : Oracle) (log : List (ShaFrame R))
    (rows : ∀ f ∈ log, ∃ verifier : ShaHistory, f.syscalls = f.call.poolHistory H ++ verifier ∧
      (f.call.poolHistory H).length ≤ 2 * f.call.isPool.toNat ∧ verifier.length ≤ 1585) :
    (log.flatMap (fun f => f.own ++ f.syscalls)).length ≤
      (log.map (fun f => f.own.length)).sum + 2 * (log.map (fun f => f.call.isPool.toNat)).sum +
        1585 * log.length := by
  induction log with
  | nil => simp
  | cons f rest ih =>
    obtain ⟨reads, cut, pool, verifier⟩ := rows f (List.mem_cons_self ..)
    have tail := ih (fun g h => rows g (List.mem_cons_of_mem f h))
    simp only [List.flatMap_cons, List.length_append, cut, List.map_cons, List.sum_cons,
      List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

/-- Pool preparation is charged only for Pool positions. The verifier
allowance covers each attempted position, including failed calls. -/
theorem shaCampaign_cost {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n Q : Nat) (state : S) (own : ShaHistory)
    (budget : ((eval H (shaCampaign dc lc select step n state own)).2.map
      (fun f => f.own.length)).sum ≤ Q) :
    let run := eval H (shaCampaign dc lc select step n state own)
    let kP := (run.2.map (fun f => f.call.isPool.toNat)).sum
    run.1.length ≤ Q + 2 * kP + 1585 * n := by
  obtain ⟨len, history, rows⟩ := shaCampaign_trace dc lc select step H n state own
  dsimp only at len history rows ⊢
  rw [history]
  have charge := frame_cost H _ (fun f mem => (rows f mem).2)
  rw [len] at charge
  exact charge.trans (Nat.add_le_add_right (Nat.add_le_add_right budget _) _)

#print axioms ShaCall.program_spec
#print axioms shaCampaign_trace
#print axioms shaCampaign_cost

end AspisE2E.PortH.Night.Sha
