import AspisRR315ReplayCount
import AspisRR314Remove

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round315
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round312 AspisRR.Round314
open AspisRR.RoundKSC1 AspisRR.RoundKSC2

theorem askCount_verifier (xs : List (Bytes × State)) :
    askCount (xs.map (fun x => (true,x))) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [askCount, ih, Nat.add_comm]

theorem originSegment_boundary_askCount {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail,
      let p := originSegment sample code nc pc D C j h i
      let next := originSegment sample code nc pc D C j h (i+1)
      let v := (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      askCount (originEval H next).1 = askCount (originEval H p).1 + v.length + askCount tail ∧
      (originEval H (replayOrigin (((originEval H p).1 ++ v.map (fun x => (true,x))).map Prod.snd) next)).1 = tail := by
  obtain ⟨tail, htrace, hreplay⟩ := originSegment_replay_next sample code nc pc D C j h i H inp hi
  refine ⟨tail, ?_, ?_⟩
  · rw [htrace, askCount_append, askCount_append, askCount_verifier]
  · exact congrArg Prod.fst hreplay

#print axioms askCount_verifier
#print axioms originSegment_boundary_askCount
end AspisRR.Round315
end
