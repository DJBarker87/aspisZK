import E2EPortHNightCanonicalCall
import E2EPortHNightShaCampaignCharge

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas.Std AspisRefine AspisRefine.Payment AspisRefine.Stage2
open AspisR1 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

def canonicalShaCampaign {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S) :
    Nat → S → ShaHistory → Program Bytes State (List (ShaFrame R))
  | 0, _, _ => .done []
  | n + 1, state, own =>
    bind (OracleProgramRecording.record (select state own)) fun a =>
    bind (OracleProgramRecording.record (a.2.canonicalProgram dc lc)) fun r =>
    bind (canonicalShaCampaign dc lc select step n (step state a.2 r.2) (own ++ a.1)) fun rest =>
    .done (⟨a.2, r.2, a.1, r.1⟩ :: rest)

/-- Erase only the private syscall history. The driver still observes the
entire returned result and the reads it issued itself. -/
def ShaFrame.visible {R : Type} (f : ShaFrame R) :
    (c : ShaCall R) ×' (c.Answer × ShaHistory) :=
  ⟨f.call, f.answer, f.own⟩

/-- Replacing bounded stand-ins with canonical reads leaves every adaptive
selection and result at the same position in a fixed oracle world. The
complete newly recorded query history is the chronological concatenation
of own reads and canonical call reads. -/
theorem canonicalShaCampaign_trace {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (canonicalShaCampaign dc lc select step n state own)
    let old := eval H (shaCampaign dc lc select step n state own)
    run.2.map ShaFrame.visible = old.2.map ShaFrame.visible ∧
    run.1 = run.2.flatMap (fun f => f.own ++ f.syscalls) ∧
    ∀ f ∈ run.2, f.answer = f.call.run dc lc H ∧
      f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1 := by
  induction n generalizing state own with
  | zero => simp [canonicalShaCampaign, shaCampaign, eval]
  | succ n ih =>
    dsimp only
    simp only [canonicalShaCampaign, shaCampaign, eval_bind, OracleProgramRecording.eval_record]
    simp only [eval, List.append_nil]
    rw [OracleProgramRecording.eval_record]
    generalize ha : eval H (select state own) = a
    generalize hr : eval H (a.2.canonicalProgram dc lc) = r
    generalize ho : eval H (a.2.program dc lc) = o
    have spec := ShaCall.canonicalProgram_spec dc lc H a.2
    have oldSpec := ShaCall.program_spec dc lc H a.2
    rw [hr] at spec
    rw [ho] at oldSpec
    have same := spec.1.trans oldSpec.1.symm
    obtain ⟨trace, history, rows⟩ := ih (step state a.2 r.2) (own ++ a.1)
    refine ⟨?_, ?_, ?_⟩
    · rw [← same]
      exact congrArg (fun xs => ShaFrame.visible ⟨a.2, r.2, a.1, r.1⟩ :: xs) trace
    · rw [history]
      simp only [List.flatMap_cons, List.append_assoc]
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨spec.1, congrArg Prod.fst hr.symm⟩
      · exact rows f later

/-- Both directions of indexed coverage for the adaptive call frames.
An empty verifier projection or an outer failure keeps its call frame. -/
theorem canonicalShaCampaign_visible_at {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (canonicalShaCampaign dc lc select step n state own)
    let old := eval H (shaCampaign dc lc select step n state own)
    (run.2[i]?).map ShaFrame.visible = (old.2[i]?).map ShaFrame.visible := by
  intro run old
  rw [← List.getElem?_map, ← List.getElem?_map]
  exact congrArg (fun xs => xs[i]?) (canonicalShaCampaign_trace dc lc select step H n state own).1

private theorem canonicalCharges {R : Type} (dc : DataCells) (lc : LamportCells)
    (H : Oracle) (frames : List (ShaFrame R))
    (exactReads : ∀ f ∈ frames, f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1) :
    (frames.flatMap (fun f => f.own ++ f.syscalls)).length ≤
      (frames.map (fun f => f.own.length)).sum +
        2 * (frames.map (fun f => f.call.isPool.toNat)).sum +
        1585 * (frames.map (fun f => if (f.verifierHistory H).isEmpty then 0 else 1)).sum := by
  induction frames with
  | nil => simp
  | cons f rest ih =>
    have tail := ih (fun g h => exactReads g (List.mem_cons_of_mem f h))
    obtain ⟨v, cut, p, bound⟩ := (ShaCall.canonicalProgram_spec dc lc H f.call).2
    have split : f.syscalls = f.call.poolHistory H ++ v :=
      (exactReads f (List.mem_cons_self ..)).trans cut
    have suffix : f.verifierHistory H = v := by
      rw [ShaFrame.verifierHistory, split, List.drop_left]
    have charge : v.length ≤ 1585 * (if (f.verifierHistory H).isEmpty then 0 else 1) := by
      rw [suffix]
      cases v with
      | nil => decide
      | cons q qs => simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          Nat.mul_one] using bound
    simp only [List.flatMap_cons, List.length_append, split, List.map_cons, List.sum_cons,
      Nat.mul_add]
    omega

/-- Bound the actual issued SHA requests in the interpreted campaign.
The two counters count Pool positions and nonempty Stage2 histories
respectively. A call with no SHA history may still return a record. -/
theorem canonicalShaCampaign_cost {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let run := eval H (canonicalShaCampaign dc lc select step n state own)
    let kP := (run.2.map (fun f => f.call.isPool.toNat)).sum
    let kV := (run.2.map (fun f => if (f.verifierHistory H).isEmpty then 0 else 1)).sum
    run.1.length ≤ (run.2.map (fun f => f.own.length)).sum + 2 * kP + 1585 * kV := by
  dsimp only
  obtain ⟨_, chronological, rows⟩ := canonicalShaCampaign_trace dc lc select step H n state own
  rw [chronological]
  exact canonicalCharges dc lc H _ (fun f mem => (rows f mem).2)

#print axioms canonicalShaCampaign_trace
#print axioms canonicalShaCampaign_visible_at
#print axioms canonicalShaCampaign_cost

end AspisE2E.PortH.Night.Sha
