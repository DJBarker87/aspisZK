import E2EPortHG1MorningLabelledCoupling
import E2EPortHG1MorningFeedbackAlphabet

set_option autoImplicit false

namespace AspisE2E.PortH.G1.Labelled

open AspisBlitzRustCampW2 AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

variable {I A C F : Type} [DecidableEq I]


/-- Locate a differing reply before a specified missing source row.
The two tapes have identical verdicts and cumulative logs up to and
including that reply. The histories before it also agree on labels. -/
theorem fork_before_row (V : C → Program I A Bool) (label : Decorate I A C F)
    (source : C → F) (bit : F → Bool) (adv : Driver I A C F)
    (H : I → A) (n : Nat) (h : History I A C F) (x : Submission I A C Bool) :
    let model := (eval H (simulate V label adv n h)).2
    let actual := shadow V source bit adv H n h
    x ∈ actual.map Record.verdict → x ∉ model.map Record.verdict →
    (∃ r ∈ model, bit (source r.context) ≠ r.reply.1) ∨
    ∃ prior r rest tail,
      model = prior ++ r :: rest ∧
      actual.map Record.verdict = prior.map Record.verdict ++ r.verdict :: tail ∧
      r ∈ model.take (n-1) ∧
      bit (source r.context) = r.reply.1 ∧ source r.context ≠ r.reply.2 ∧
      x ∈ tail := by
  induction n generalizing h with
  | zero => simp [shadow]
  | succ n ih =>
    rw [simulate, eval_bind, eval_modelStep]
    dsimp only
    simp only [eval_bind, eval, List.append_nil, shadow, List.map_cons]
    let a := eval H (adv h.own h.feedback)
    let v := eval H (V a.2)
    let log := h.full ++ a.1 ++ v.1
    let row : Record I A C F := ⟨a.2, (v.2, label a.2 log v.2), log⟩
    let real : Record I A C F := ⟨a.2, (bit (source a.2), source a.2), log⟩
    intro hit absent
    by_cases verdict : bit (source a.2) = v.2
    · have same : real.verdict = row.verdict := by
        simp only [real, row, Record.verdict, verdict]
      have later : x ∈ (shadow V source bit adv H n (h.append a.1 real)).map Record.verdict := by
        rcases List.mem_cons.mp hit with first | late
        · exact False.elim (absent (List.mem_cons.mpr (.inl (first.trans same))))
        exact late
      by_cases feedback : source a.2 = label a.2 log v.2
      · have exactRow : real = row := by unfold real row; rw [verdict,feedback]
        rw [exactRow] at later
        rcases ih (h.append a.1 row) later (fun mem => absent (List.mem_cons_of_mem _ mem)) with
          ⟨r,mem,bad⟩ | ⟨prior,r,rest,tail,m,act,early,b,d,keep⟩
        · exact .inl ⟨r,List.mem_cons_of_mem _ mem,bad⟩
        right
        refine ⟨row :: prior,r,rest,tail,congrArg (List.cons row) m,?_,?_,b,d,keep⟩
        · have act' := congrArg (List.cons row.verdict) act
          rw [← exactRow] at act'
          exact act'.trans (by rw [exactRow]; rfl)
        · cases n with
          | zero => simp at early
          | succ n => exact List.mem_cons_of_mem _ early
      · cases n with
        | zero => simp [shadow] at later
        | succ n =>
          refine .inr ⟨[],row,_,_,rfl,?_,List.mem_cons_self,verdict,feedback,later⟩
          exact congrArg (fun head => head :: _) same
    · exact .inl ⟨row,List.mem_cons_self,verdict⟩

#print axioms fork_before_row
end AspisE2E.PortH.G1.Labelled
