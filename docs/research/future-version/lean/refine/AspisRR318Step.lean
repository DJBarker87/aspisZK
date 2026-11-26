import AspisRR318Fuel
import AspisRR318Remove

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
/-- Advancing one submission spends precisely its remaining adversary-read fuel. -/
theorem next_ask_fuelAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    askCount (originEval H (originSegmentAt sample code nc pc D d C j h (i+1))).1 +
      remainingAsksAt sample code nc pc D d H C j h (i+1) =
    askCount (originEval H (originSegmentAt sample code nc pc D d C j h i)).1 +
      (eval H (AspisR33.HitMass.verifier D d inp)).1.length +
      remainingAsksAt sample code nc pc D d H C j h i := by
  induction C generalizing j h i with
  | stop => simp [originSegmentAt, originEval] at hi
  | ask a f ih =>
      simp only [originSegmentAt, originEval] at hi
      have he := ih (H a) j _ i hi
      simp only [originSegmentAt, originEval, askCount, remainingAsksAt]
      omega
  | call f ih =>
      simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval] at hi
      have he := ih _ _ _ _ hi
      simpa only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
        askCount_append, askCount_honest, zero_add, remainingAsksAt] using he
  | submit P f ih =>
      cases i with
      | zero =>
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
            originEval, Option.some.injEq] at hi
          subst inp
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
            originEval, List.append_nil, askCount_append, askCount_verifier, remainingAsksAt]
          have he := first_ask_fuelAt sample code nc pc D d (f
            (eval H (AspisR33.HitMass.verifier D d (eval H P).2)).2) j
            (eval H (track (AspisR33.HitMass.verifier D d (eval H P).2)
              (eval H (track P h)).2.2)).2.2 H
          simp only [track_eval] at he
          omega
      | succ i =>
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval] at hi
          have he := ih _ _ _ _ hi
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
            askCount_append, askCount_verifier, remainingAsksAt]
          omega

/-- The marked suffix between actual boundaries is paid from the remaining fuel. -/
theorem next_tail_fuelAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail,
      let p := originSegmentAt sample code nc pc D d C j h i
      let next := originSegmentAt sample code nc pc D d C j h (i+1)
      let v := (eval H (AspisR33.HitMass.verifier D d inp)).1
      (originEval H next).1 = (originEval H p).1 ++ v.map (fun x => (true,x)) ++ tail ∧
      originEval H (replayOrigin ((originEval H p).1.map Prod.snd ++ v) next) =
        (tail, (originEval H next).2) ∧
      askCount tail + remainingAsksAt sample code nc pc D d H C j h (i+1) =
        remainingAsksAt sample code nc pc D d H C j h i := by
  obtain ⟨tail, ht, hr⟩ := originSegmentAt_replay_next sample code nc pc D d C j h i H inp hi
  have he := next_ask_fuelAt sample code nc pc D d C j h i H inp hi
  refine ⟨tail, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using ht
  · simpa only [List.map_append, List.map_map,
      show (Prod.snd ∘ (fun x : Bytes × State => (true,x))) = id from rfl, List.map_id] using hr
  · rw [ht, askCount_append, askCount_append, askCount_verifier] at he
    omega


#print axioms next_ask_fuelAt

#print axioms next_tail_fuelAt

end AspisRR.Round318
end
