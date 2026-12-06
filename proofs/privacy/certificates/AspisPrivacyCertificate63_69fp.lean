import AspisPrivacyCertificate63_69fr
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode honestCode6

/-- The actual stopped semantic outcome fixes the native attempt tag before
all arithmetic/opening controls. ADDED branch facts are local, not Good. -/
theorem native_stopped_tag69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (ready : Ready) (why : Semantic.Stop)
    (accepted_added : (preludeRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2.outcome = .Accepted ready)
    (stopped_added : (semanticRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) ready).2.outcome = .stopped why) :
    (eval H (attemptCode21 s k st)).2.outcome = semanticFailure21 why := by
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let pad := paddingAt14m H b (padding21 s) d
  let bs := attemptInput27 H s k st
  have recovery_added := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  have execution_added : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 =
      ((preludeRun26 H bs d).2,some (semanticRun26 H bs d ready).2) := by
    have ha_added := accepted_added
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Accepted ready at ha_added
    simp only [prefixExecution9,eval_bind,ha_added,eval_done26]
    rfl
  rw [attempt_body26]
  change (finishAttempt21 s d pad
    (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1
    (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)).2).outcome = _
  exact finish_stopped_tag69 s d pad _ _ (preludeRun26 H bs d).2 ready
    (semanticRun26 H bs d ready).2 why (recovery_added.trans execution_added) accepted_added stopped_added

#print axioms native_stopped_tag69
end PTOP.AspisPrivacyCertificate62
