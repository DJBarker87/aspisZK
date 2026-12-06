import AspisRR318Prover

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)
theorem originSegmentAt_next_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail, (originEval H (originSegmentAt sample code nc pc D d C j h (i+1))).1 =
      (originEval H (originSegmentAt sample code nc pc D d C j h i)).1 ++
      ((eval H (AspisR33.HitMass.verifier D d inp)).1.map (fun x => (true,x))) ++ tail := by
  induction C generalizing j h i with
  | stop => simp [originSegmentAt, originEval] at hi
  | ask a f ih =>
      simp only [originSegmentAt, originEval] at hi ⊢
      obtain ⟨tail, ht⟩ := ih (H a) _ _ _ hi
      exact ⟨tail, by rw [ht]; simp only [List.cons_append]⟩
  | call f ih =>
      simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval] at hi ⊢
      obtain ⟨tail, ht⟩ := ih _ _ _ _ hi
      exact ⟨tail, by rw [ht]; simp only [List.append_assoc]⟩
  | submit P f ih =>
      cases i with
      | zero =>
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
            originEval, List.append_nil, Option.some.injEq] at hi ⊢
          subst inp
          exact ⟨_, by simp only [List.append_assoc]; rfl⟩
      | succ i =>
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval] at hi ⊢
          obtain ⟨tail, ht⟩ := ih _ _ _ _ hi
          exact ⟨tail, by rw [ht]; simp only [List.append_assoc]⟩


#print axioms originSegmentAt_next_prefix

end AspisRR.Round318
end
