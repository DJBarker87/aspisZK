import AspisRR297Prover

/-! Consecutive counted submission boundaries in the model. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round298
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296

theorem counted_next_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (eval H (countedSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail, (eval H (countedSegment sample code nc pc D C j h (i+1))).1 =
      (eval H (countedSegment sample code nc pc D C j h i)).1 ++
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 ++ tail := by
  induction C generalizing j h i with
  | stop => simp [countedSegment, eval] at hi
  | ask a f ih =>
    simp only [countedSegment, eval] at hi ⊢
    obtain ⟨tail, ht⟩ := ih (H a) _ _ _ hi
    exact ⟨tail, by rw [ht]; simp only [List.cons_append]⟩
  | call f ih =>
    simp only [countedSegment, eval_bind, track_eval] at hi ⊢
    obtain ⟨tail, ht⟩ := ih _ _ _ _ hi
    exact ⟨tail, by rw [ht]; simp only [List.append_assoc]⟩
  | submit P f ih =>
    cases i with
    | zero =>
      simp only [countedSegment, eval_bind, track_eval, eval, List.append_nil, Option.some.injEq] at hi ⊢
      subst inp
      exact ⟨_, by simp only [List.append_assoc]; rfl⟩
    | succ i =>
      simp only [countedSegment, eval_bind, track_eval] at hi ⊢
      obtain ⟨tail, ht⟩ := ih _ _ _ _ hi
      exact ⟨tail, by rw [ht]; simp only [List.append_assoc]⟩

#print axioms counted_next_prefix
end AspisRR.Round298
end
