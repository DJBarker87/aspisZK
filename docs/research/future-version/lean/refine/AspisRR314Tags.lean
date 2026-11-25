import AspisRR314Replay

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round314
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundKSC2 AspisRR.Round312

/-- Replaying the erasure of a tagged prefix preserves exactly the suffix tags. -/
theorem replayOrigin_tagged_prefix {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    ∀ xs ys, xs ++ ys = (originEval H p).1 →
      originEval H (replayOrigin (xs.map Prod.snd) p) = (ys, (originEval H p).2) := by
  induction p with
  | done o =>
      intro xs ys h
      cases xs with
      | nil => simpa [originEval, replayOrigin] using h.symm
      | cons x xs => simp [originEval] at h
  | ask a next ih =>
      intro xs ys h
      cases xs with
      | nil => simpa only [List.nil_append, List.map_nil, replayOrigin, Prod.mk.eta] using congrArg (fun z => (z, (originEval H (.ask a next)).2)) h.symm
      | cons x xs =>
          simp only [List.cons_append, originEval, List.cons.injEq] at h
          obtain ⟨hx, ht⟩ := h
          subst x
          simpa only [List.map_cons, replayOrigin, originEval] using ih (H a) xs ys ht
  | honest a next ih =>
      intro xs ys h
      cases xs with
      | nil => simpa only [List.nil_append, List.map_nil, replayOrigin, Prod.mk.eta] using congrArg (fun z => (z, (originEval H (.honest a next)).2)) h.symm
      | cons x xs =>
          simp only [List.cons_append, originEval, List.cons.injEq] at h
          obtain ⟨hx, ht⟩ := h
          subst x
          simpa only [List.map_cons, replayOrigin, originEval] using ih (H a) xs ys ht

#print axioms replayOrigin_tagged_prefix
end AspisRR.Round314
end
