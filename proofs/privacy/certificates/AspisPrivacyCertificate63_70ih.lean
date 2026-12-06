import AspisPrivacyCertificate63_70if
import AspisPrivacyCertificate63_70ig

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P PTOP.ComposeObligations26P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] attempt33 preludeCode

/-- On every actual rejected prelude the native physical post-prelude count is
zero. No Good, class, sampler-success or output premise is required. -/
theorem native_rejected_attempt_tail70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (target : Store) (why : Rejection)
    (rejected_added : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k target)
      s.publicInput)).2.outcome = .Rejected why) :
    (nativeAfterBlock36s H s k target .prefixTranscript).length +
      (nativeAfterBlock36s H s k target .arithmetic).length +
      (nativeAfterBlock36s H s k target .opening).length = 0 := by
  have lengthErase {O : Type} (p : Code33 O) :
      (eval (nativeLabelHash36s H) p).1.length = (eval H (erase33 p)).1.length := by
    have e := congrArg (fun r => r.1.length) (erase_eval36s H p)
    simpa only [List.length_map] using e.symm
  let b := backbone21 s
  let d := attemptData7 b.data k target
  let pad := paddingAt14m H b (padding21 s) d
  have rejected : (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Rejected why := rejected_added
  have reads := prelude_rejected_body_reads70 b.arith4 b.arith5 d s.publicInput s.history H
    s.helper pad b.encodeC2 b.maskSum why rejected
  have full : (eval (nativeLabelHash36s H) (attempt33 s k target)).1.length =
      (eval H (preludeProgram14m d s.publicInput)).1.length := by
    rw [lengthErase,erase_attempt33,attempt_body26]
    exact congrArg List.length reads
  have pre : (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1.length =
      (eval H (preludeProgram14m d s.publicInput)).1.length := by
    rw [lengthErase]
    simp only [labelledPrelude36s,erase_prelude33]
    rfl
  have layout := native_attempt_length_layout70 H s k target
  rw [full,pre] at layout
  omega

#print axioms native_rejected_attempt_tail70
end PTOP.AspisPrivacyCertificate62
