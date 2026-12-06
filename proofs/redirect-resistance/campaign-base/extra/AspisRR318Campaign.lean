import AspisRR318Step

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
theorem originSegmentAt_present {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp := by
  obtain ⟨inp, he⟩ := countedSegmentAt_present (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i H hi
  have hx := eraseOrigin_eval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)
  rw [erase_originSegmentAt] at hx
  exact ⟨inp, by simpa only [hx] using he⟩

theorem marked_nextAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i+1)
    (hi : (originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i+1 < k) :
    ∃ tail next,
      let p := originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i
      let pn := originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial (i+1)
      let L := (originEval H p).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1
      originEval H (originProdNKAt tape C D d fallback L verdicts) = (tail,next) ∧
      L ++ tail.map Prod.snd = (originEval H pn).1.map Prod.snd ∧
      (originEval H pn).2 = some next ∧
      askCount tail + remainingAsksAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial (i+1) =
        remainingAsksAt (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial i := by
  obtain ⟨tail, ht, hr, hf⟩ := next_tail_fuelAt (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i H inp hi
  obtain ⟨next, hn⟩ := originSegmentAt_present tape C D d (i+1) H hk
  refine ⟨tail, next, ?_, ?_, hn, hf⟩
  · simp only [originProdNKAt, hv, originEval_bind, hr, hn, originEval, List.append_nil,
      Option.getD_some]
  · rw [ht, List.map_append, List.map_append, List.map_map]
    simp only [show (Prod.snd ∘ (fun x : Bytes × State => (true,x))) = id from rfl,
      List.map_id, List.append_assoc]

/-- All subsequent segments are paid by the structural remaining ask count. -/
theorem campaign_tail_asks_leAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp →
    i+m < k →
    segmentAsks (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) m
      ((originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 ≤
      remainingAsksAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial i := by
  intro m
  induction m with
  | zero => intro i verdicts inp hv hi hk; simp [campOriginsAt, eval, segmentAsks]
  | succ m ih =>
      intro i verdicts inp hv hi hk
      obtain ⟨tail, next, he, ht, hn, hf⟩ := marked_nextAt tape C D d fallback H i verdicts inp hv hi (by omega)
      have hb := ih (i+1)
        (verdicts ++ [(next, (eval H (AspisR33.HitMass.verifier D d next)).2)]) next
        (by simp [hv]) hn (by omega)
      simp only [campOriginsAt, eval_bind, recordOrigin_eval, he, OracleProgramRecording.eval_record,
        eval, List.append_nil, segmentAsks]
      rw [← List.append_assoc, ht]
      omega


#print axioms originSegmentAt_present

#print axioms marked_nextAt

#print axioms campaign_tail_asks_leAt

end AspisRR.Round318
end
