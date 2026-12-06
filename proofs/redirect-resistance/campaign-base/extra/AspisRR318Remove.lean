import AspisRR318Next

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
/-- Replaying the actual previous boundary removes its verifier tags as well
as its marked adversary and honest tags. -/
theorem originSegmentAt_replay_next {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail,
      let p := originSegmentAt sample code nc pc D d C j h i
      let next := originSegmentAt sample code nc pc D d C j h (i+1)
      let prior := (originEval H p).1 ++
        ((eval H (AspisR33.HitMass.verifier D d inp)).1.map (fun x => (true,x)))
      (originEval H next).1 = prior ++ tail ∧
      originEval H (replayOrigin (prior.map Prod.snd) next) = (tail, (originEval H next).2) := by
  obtain ⟨tail, ht⟩ := originSegmentAt_next_prefix sample code nc pc D d C j h i H inp hi
  refine ⟨tail, ?_, ?_⟩
  · simpa only [List.append_assoc] using ht
  · apply replayOrigin_tagged_prefix
    simpa only [List.append_assoc] using ht.symm


#print axioms originSegmentAt_replay_next

end AspisRR.Round318
end
