import AspisPrivacyCertificate63_69gb
import AspisPrivacyCertificate63_69fy
import AspisPrivacyCertificate63_69ft
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode honestCode6 PModel.offset
/-- The complete actual native suffix counts on each successful semantic
branch. ADDED facts are only its original variant and local branch outcomes. -/
theorem native_success_counts69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (ready : Ready) (sem : Semantic.Success)
    (variant_added : s.variant = 2)
    (accepted_added : (preludeRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2.outcome = .Accepted ready)
    (success_added : (semanticRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) ready).2.outcome = .success sem) :
    afterCounts69 H s k st = (2*PModel.offset 18 (18+1)+46,
      lateTagCounts69 (pathClass21 (eval H (attemptCode21 s k st)).2.outcome)) := by
  apply Prod.ext
  · exact native_success_prefix_count69 H s k st ready sem accepted_added success_added
  · let b := backbone21 s
    let d := attemptData7 b.data k st
    let pad := paddingAt14m H b (padding21 s) d
    let bs := attemptInput27 H s k st
    let body := body27 H bs d
    have recovery_added := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5
    have execution_added : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 =
        ((preludeRun26 H bs d).2,some (semanticRun26 H bs d ready).2) := by
      have ha_added := accepted_added
      change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome = .Accepted ready at ha_added
      simp only [prefixExecution9,eval_bind,ha_added,eval_done26]
      rfl
    obtain ⟨count_added,shape_added,opening_added,variant_body_added⟩ := native_body_late_control69 H s k st variant_added
    have late_added := finish_success_late_counts69 s d pad body.1 body.2
      (preludeRun26 H bs d).2 ready (semanticRun26 H bs d ready).2 sem
      (recovery_added.trans execution_added) accepted_added success_added
      (actual_no_missingData10 H bs d) variant_body_added opening_added shape_added.1 shape_added.2
    rw [attempt_body26 H s k st]
    exact count_added.trans late_added
#print axioms native_success_counts69
end PTOP.AspisPrivacyCertificate62
