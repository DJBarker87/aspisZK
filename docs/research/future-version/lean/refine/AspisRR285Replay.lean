import AspisRR284Cache

/-! Occurrence-aware replay of a recorded oracle prefix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round285
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Consume one recorded answer per query, then issue all remaining queries. -/
def replay {I A O : Type} : List (I × A) → Program I A O → Program I A O
  | [], p => p
  | _ :: _, .done o => .done o
  | (_, a) :: rest, .ask _ k => replay rest (k a)

/-- A genuine prefix is consumed exactly once; the remaining log and output agree. -/
theorem replay_prefix {I A O : Type} (H : I → A) (p : Program I A O) :
    ∀ (L tail : List (I × A)), L ++ tail = (eval H p).1 →
      eval H (replay L p) = (tail, (eval H p).2) := by
  induction p with
  | done o =>
      intro L tail h
      cases L with
      | nil => simpa [replay, eval] using h.symm
      | cons q rest => simp [eval] at h
  | ask i k ih =>
      intro L tail h
      cases L with
      | nil =>
          simp only [List.nil_append] at h
          simp only [replay, h, Prod.mk.eta]
      | cons q rest =>
          cases q with
          | mk j a =>
              simp only [List.cons_append, eval, List.cons.injEq] at h
              obtain ⟨he, ht⟩ := h
              cases he
              simpa only [replay, eval] using ih (H i) rest tail ht

#print axioms replay_prefix
end AspisRR.Round285
end
