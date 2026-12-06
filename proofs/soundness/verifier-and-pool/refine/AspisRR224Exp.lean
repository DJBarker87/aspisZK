import AspisRR224Canon

/-! Round 224, item 2 (continued): the log and the acceptance bit of `expE D (prodN tape C)` against
the run of `genN`.

`HitMass.verifier D dV_aspisR33` run on the canonical input `canonInput i` is the run on `i`
(`verifier_canonInput`, from `verifier_erase_congr`).  The recorded experiment of round 33 runs the verifier twice;
so the log of `expE D (prodN tape C)` is the log of the game, then the verifier's log twice, that is the
log of `genN tape C D` followed by one more copy of `verLog`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round196 AspisRR.Round223
attribute [local instance] Classical.propDecidable

theorem verifier_canonInput (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) :
    eval H (HitMass.verifier D dV_aspisR33 (canonInput i)) =
      eval H (HitMass.verifier D dV_aspisR33 i) := by
  unfold HitMass.verifier canonInput
  exact verifier_erase_congr D i.stored H i.statement i.proof
    (R16CanonReduction.proof i.proof) (fun j _ => R16CanonReduction.erase_proof i.proof j) _

theorem exp_prodN {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).1 =
        (run H (genN tape C D)).1 ++
          (eval H (HitMass.verifier D dV_aspisR33 (run H (gameN tape C)).2.1.forgery)).1 ∧
      (eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C))).2.2 =
        ((run H (genN tape C D)).2.1).2 := by
  have ev := RoundKS1.prodN_eval tape C H
  have hres := genN_result tape C D H
  have hfull := (run_experiment_full D H (gameN tape C)).1
  have e1 := HitMass.recorded_eval D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
    (canon (RoundKS1.prodN tape C)) H
  have e2 := HitMass.original_eval D dV_aspisR33 (canon (RoundKS1.prodN tape C)) H
  have e3 : eval H (canon (RoundKS1.prodN tape C)) =
      ((eval H (RoundKS1.prodN tape C)).1, canonInput (eval H (RoundKS1.prodN tape C)).2) := by
    rw [canon_eval]
  have e4 : eval H (AspisR33.FailureBound.expE D (RoundKS1.prodN tape C)) =
      (((eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon (RoundKS1.prodN tape C)))).1),
       (((eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon (RoundKS1.prodN tape C)))).2.1.statement,
         (eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon (RoundKS1.prodN tape C)))).2.1.proof),
        (eval H (HitMass.recorded D dV_aspisR33 (BinCompiledRunWordStability.wordsFromRun D)
          (canon (RoundKS1.prodN tape C)))).2.2)) := by
    unfold AspisR33.FailureBound.expE AspisR33.FailureBound.exp AspisR33.exp HitMass.projected
      HitMass.annotated
    simp only [eval_bind, eval, List.append_nil]
  rw [e4, e1]
  dsimp only
  rw [e2, e3, ev]
  simp only [verifier_canonInput]
  constructor
  · rw [genN_eq, hfull]
    simp only [verLog, List.append_assoc, gameN]
  · rw [hres]
    rfl

#print axioms verifier_canonInput
#print axioms exp_prodN
end AspisRR.Round224
end
