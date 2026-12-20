import E2EPortHNightCanonicalReached

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment
open AspisR1 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Count reached verifier invocations before dropping unreturned results. -/
def ShaFrame.verifierInvocations {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (f : ShaFrame R) : Nat := by
  classical
  exact if f.call.reachesVerifier dc lc H then 1 else 0

/-- A positive charge or a returned record identifies one reached verifier
invocation. This covers a zero-read returned record and a positive read
history lost from the returned projection by an outer failure. If both
are present they still identify just one invocation of this frame. -/
theorem canonicalShaCampaign_charged_or_returned {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i : Nat) (state : S) (own : ShaHistory)
    (f : ShaFrame R)
    (atFrame : (eval H (canonicalShaCampaign dc lc select step n state own)).2[i]? = some f)
    (used : f.verifierHistory H ≠ [] ∨ f.returnedRecords ≠ []) :
    f.verifierInvocations dc lc H = 1 := by
  have reached : f.call.reachesVerifier dc lc H := by
    rcases used with reads | records
    · by_contra missing
      apply reads
      rw [ShaFrame.verifierHistory,
        ((canonicalShaCampaign_trace dc lc select step H n state own).2.2 f
          (List.mem_of_getElem? atFrame)).2]
      exact canonical_no_reached_reads dc lc H f.call missing
    · cases h : f.returnedRecords with
      | nil => exact False.elim (records h)
      | cons record tail =>
        apply canonical_record_reached dc lc select step H n i 0 state own f atFrame record
        rw [h]
        rfl
  rw [ShaFrame.verifierInvocations, ite_eq_left reached]

private theorem invocation_charge {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (frames : List (ShaFrame R))
    (exactReads : ∀ f ∈ frames, f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1) :
    (frames.map (fun f => if (f.verifierHistory H).isEmpty then 0 else 1)).sum ≤
      (frames.map (ShaFrame.verifierInvocations dc lc H)).sum := by
  classical
  induction frames with
  | nil => simp
  | cons f rest ih =>
    have tail := ih (fun g hg => exactReads g (List.mem_cons_of_mem _ hg))
    have head : (if (f.verifierHistory H).isEmpty then 0 else 1) ≤
        f.verifierInvocations dc lc H := by
      by_cases reached : f.call.reachesVerifier dc lc H
      · rw [ShaFrame.verifierInvocations, ite_eq_left reached]
        split <;> omega
      · have empty : f.verifierHistory H = [] := by
          rw [ShaFrame.verifierHistory, exactReads f (List.mem_cons_self ..)]
          exact canonical_no_reached_reads dc lc H f.call reached
        simp [empty, ShaFrame.verifierInvocations, reached]
    exact Nat.add_le_add head tail

/-- Pool positions and reached verifier invocations give separate bounds.
The verifier count includes reached calls with outer failures and no
returned record. The proof applies to every oracle and adaptive selector. -/
theorem canonicalShaCampaign_invocation_cost {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (canonicalShaCampaign dc lc select step n state own)
    let kP := (run.2.map (fun f => f.call.isPool.toNat)).sum
    let kV := (run.2.map (ShaFrame.verifierInvocations dc lc H)).sum
    (run.2.map (fun f => if (f.verifierHistory H).isEmpty then 0 else 1)).sum ≤ kV ∧
      run.1.length ≤ (run.2.map (fun f => f.own.length)).sum + 2 * kP + 1585 * kV := by
  intro run kP kV
  have counts := invocation_charge dc lc H run.2
    (fun f mem => ((canonicalShaCampaign_trace dc lc select step H n state own).2.2 f mem).2)
  exact ⟨counts, (canonicalShaCampaign_cost dc lc select step H n state own).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 1585 counts) _)⟩

/-- Uniform domination over any supported family of histories and selectors.
The three input bounds concern the same evaluated execution in each world. -/
theorem canonicalShaCampaign_uniform_cost {R S I : Type} (dc : DataCells) (lc : LamportCells)
    (select : I → S → ShaHistory → Program Bytes State (ShaCall R))
    (step : I → S → (c : ShaCall R) → c.Answer → S)
    (n : Nat) (state : S) (own : ShaHistory)
    (supported : Oracle → I → Prop) (Q kP kV : Nat)
    (caps : ∀ H i, supported H i →
      let frames := (eval H (canonicalShaCampaign dc lc (select i) (step i) n state own)).2
      (frames.map (fun f => f.own.length)).sum ≤ Q ∧
      (frames.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (frames.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV) :
    ∀ H i, supported H i →
      (eval H (canonicalShaCampaign dc lc (select i) (step i) n state own)).1.length ≤
        Q + 2 * kP + 1585 * kV := by
  intro H i h
  obtain ⟨ownCap, poolCap, verifierCap⟩ := caps H i h
  exact (canonicalShaCampaign_invocation_cost dc lc (select i) (step i) H n state own).2.trans
    (Nat.add_le_add (Nat.add_le_add ownCap (Nat.mul_le_mul_left 2 poolCap))
      (Nat.mul_le_mul_left 1585 verifierCap))

private theorem sum_indicator_le_length {A : Type} (count : A → Nat)
    (one : ∀ a, count a ≤ 1) (frames : List A) : (frames.map count).sum ≤ frames.length := by
  induction frames with
  | nil => simp
  | cons f rest ih =>
    have head := one f
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Fix the uniform horizon from the actual campaign recursion. Either
counter can use this cap independently, including across different worlds
and selectors. Tighter caps can be used via the family theorem. -/
theorem canonicalShaCampaign_horizon {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let frames := (eval H (canonicalShaCampaign dc lc select step n state own)).2
    (frames.map (fun f => f.call.isPool.toNat)).sum ≤ n ∧
      (frames.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ n := by
  intro frames
  have same := congrArg List.length (canonicalShaCampaign_trace dc lc select step H n state own).1
  simp only [List.length_map] at same
  have len : frames.length = n := same.trans (shaCampaign_trace dc lc select step H n state own).1
  rw [← len]
  constructor
  · apply sum_indicator_le_length
    intro f
    cases f.call.isPool <;> decide
  · apply sum_indicator_le_length
    intro f
    unfold ShaFrame.verifierInvocations
    split <;> decide

/-- One direct submission witnesses a positive verifier count with zero Pool
positions, without any assumption on its snapshot or resulting ABI reply. -/
theorem canonicalShaCampaign_direct_count (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) :
    let c : ShaCall Unit := .direct ix infos
    let frames := (eval H (canonicalShaCampaign dc lc (fun (_ : Unit) _ => .done c)
      (fun _ _ _ => ()) 1 () [])).2
    (frames.map (ShaFrame.verifierInvocations dc lc H)).sum = 1 ∧
      (frames.map (fun f => f.call.isPool.toNat)).sum = 0 := by
  intro c frames
  let p := canonicalShaCampaign dc lc (fun (_ : Unit) _ => .done c) (fun _ _ _ => ()) 1 () []
  let r := eval H (c.canonicalProgram dc lc)
  have one : eval H p = (r.1, [⟨c, r.2, [], r.1⟩]) := by
    dsimp only [p]
    rw [canonicalShaCampaign, AspisV8R19.OracleProgramOps.eval_bind,
      OracleProgramRecording.eval_record]
    dsimp only [eval]
    rw [AspisV8R19.OracleProgramOps.eval_bind, OracleProgramRecording.eval_record]
    dsimp only
    rw [AspisV8R19.OracleProgramOps.eval_bind]
    simp only [canonicalShaCampaign, eval, List.nil_append, List.append_nil, r]
  change ((eval H p).2.map (ShaFrame.verifierInvocations dc lc H)).sum = 1 ∧
    ((eval H p).2.map (fun f => f.call.isPool.toNat)).sum = 0
  rw [one]
  simp [c, ShaFrame.verifierInvocations, ShaCall.reachesVerifier, ShaCall.isPool]

#print axioms canonicalShaCampaign_charged_or_returned
#print axioms canonicalShaCampaign_invocation_cost
#print axioms canonicalShaCampaign_uniform_cost
#print axioms canonicalShaCampaign_horizon
#print axioms canonicalShaCampaign_direct_count

end AspisE2E.PortH.Night.Sha
