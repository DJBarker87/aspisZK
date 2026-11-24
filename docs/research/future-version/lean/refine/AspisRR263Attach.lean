import AspisRR224Exp
import AspisRR228View

/-! Pointwise transport of a selected input and its verifier pass to the
single-pass experiment. This says nothing about the law of an observed replay. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round263
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.Round224
attribute [local instance] Classical.propDecidable

theorem exp_of_eval (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (before : List (Bytes × State)) (inp : Input)
    (h : eval H P = (before, inp)) :
    (eval H (FailureBound.expE D P)).1 = before ++
      (eval H (HitMass.verifier D dV_aspisR33 inp)).1 ++
      (eval H (HitMass.verifier D dV_aspisR33 inp)).1 ∧
    (eval H (FailureBound.expE D P)).2.2 =
      (eval H (HitMass.verifier D dV_aspisR33 inp)).2 := by
  have e1 := HitMass.recorded_eval D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
    (canon P) H
  have e2 := HitMass.original_eval D dV_aspisR33 (canon P) H
  have e3 : eval H (canon P) = (before, canonInput inp) := by
    rw [canon_eval, h]
  have e4 : eval H (FailureBound.expE D P) =
      (((eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon P))).1),
       (((eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon P))).2.1.statement,
         (eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon P))).2.1.proof),
        (eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon P))).2.2)) := by
    unfold FailureBound.expE FailureBound.exp AspisR33.exp HitMass.projected HitMass.annotated
    simp only [eval_bind, eval, List.append_nil]
  rw [e4, e1]
  dsimp only
  rw [e2, e3]
  simp only [verifier_canonInput]
  exact ⟨True.intro, True.intro⟩

#print axioms exp_of_eval
end AspisRR.Round263
end
