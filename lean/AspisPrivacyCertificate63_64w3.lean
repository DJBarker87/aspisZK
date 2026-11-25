import AspisPrivacyCertificate63_64w2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Full native attempt result and every read, for ANY rejected prelude.
The store supplier is recovered rather than assumed. -/
theorem attempt_eval_rejected64 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (why : Rejection)
    (rejected_added : (eval H (preludeProgram14m
      (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome = .Rejected why) :
    let r := eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)
    eval H (attemptCode21 s k store) = (r.1,⟨r.2.store,preludeFailure21 why⟩) := by
  let d := attemptData7 (backbone21 s).data k store
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  obtain ⟨o,ho⟩ := afterPrelude_rejected64 H k d s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5
    why rejected_added
  have after : afterPrelude614m d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r = .done o := by
    rw [← erase_afterPrelude33 k,ho]
    rfl
  have recovery := rejected_prelude_recovery64 H d s.publicInput s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum why rejected_added
  change eval H (attemptCode21 s k store) = (r.1,⟨r.2.store,preludeFailure21 why⟩)
  simp only [attemptCode21,eval_bind,record_eval,PTOP.ComposeObligations26P.eval_done26,List.append_nil]
  change (r.1 ++ (eval H (afterPrelude614m d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r)).1,
    finishAttempt21 s d pad (r.1 ++ (eval H (afterPrelude614m d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r)).1)
      (eval H (afterPrelude614m d s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r)).2) = _
  rw [after]
  change prefixRun7 d s.publicInput r.1 s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = (r.2,none) at recovery
  change r.2.outcome = .Rejected why at rejected_added
  simp only [eval,List.append_nil,finishAttempt21,recovery,rejected_added]

#print axioms attempt_eval_rejected64
end PTOP.AspisPrivacyCertificate62
