import AspisRR285Replay

/-! Replay across a sequential boundary without repeating the prefix reads. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round286
open FS
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Replaying the complete first segment of a sequential program emits exactly the
    second segment's reads and result. -/
theorem replay_bind_boundary {I A X O : Type} (H : I → A)
    (p : Program I A X) (f : X → Program I A O) :
    eval H (Round285.replay (eval H p).1 (bind p f)) =
      eval H (f (eval H p).2) := by
  have h := Round285.replay_prefix H (bind p f) (eval H p).1
    (eval H (f (eval H p).2)).1 (by rw [eval_bind])
  rw [eval_bind] at h
  exact h

#print axioms replay_bind_boundary
end AspisRR.Round286
end
