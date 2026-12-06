import AspisRR314Eval
import AspisRR312Segment

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round314
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round296 AspisRR.RoundKSC2 AspisRR.Round312

/-- Consecutive marked segments share their marked prefix; the intervening
verifier reads are marked as asks only inside the recomputed segment. -/
theorem originSegment_next_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail, (originEval H (originSegment sample code nc pc D C j h (i+1))).1 =
      (originEval H (originSegment sample code nc pc D C j h i)).1 ++
      ((eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1.map (fun x => (true,x))) ++ tail := by
  induction C generalizing j h i with
  | stop => simp [originSegment, originEval] at hi
  | ask a f ih =>
      simp only [originSegment, originEval] at hi ⊢
      obtain ⟨tail, ht⟩ := ih (H a) _ _ _ hi
      exact ⟨tail, by rw [ht]; simp only [List.cons_append]⟩
  | call f ih =>
      simp only [originSegment, originEval_bind, originEval_mark, track_eval] at hi ⊢
      obtain ⟨tail, ht⟩ := ih _ _ _ _ hi
      exact ⟨tail, by rw [ht]; simp only [List.append_assoc]⟩
  | submit P f ih =>
      cases i with
      | zero =>
          simp only [originSegment, originEval_bind, originEval_mark, track_eval,
            originEval, List.append_nil, Option.some.injEq] at hi ⊢
          subst inp
          exact ⟨_, by simp only [List.append_assoc]; rfl⟩
      | succ i =>
          simp only [originSegment, originEval_bind, originEval_mark, track_eval] at hi ⊢
          obtain ⟨tail, ht⟩ := ih _ _ _ _ hi
          exact ⟨tail, by rw [ht]; simp only [List.append_assoc]⟩

#print axioms originSegment_next_prefix
end AspisRR.Round314
end
