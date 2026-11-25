import AspisRR319Route

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round319
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.RoundKSC3 AspisRR.Round318
open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisCharge40
open DecodedFirstReadUnionBound AspisRR.Round216
open AspisRR.Round312 AspisRR.Round314 AspisRR.Round315 AspisRR.Round316
attribute [local instance] Classical.propDecidable

/-- All later route charges telescope to one chronological marked prefix. -/
theorem campaign_tail_route_exact (dec : AspisRows40.Starts.BDec) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (markedPrefix tape C D d i)).2 = some inp → i+m < k →
    routeWeightDec dec emptyTable (originEval H (markedPrefix tape C D d i)).1 +
      segmentRouteDec dec
        (applyTrace emptyTable ((originEval H (markedPrefix tape C D d i)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1))
        (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) m
          ((originEval H (markedPrefix tape C D d i)).1.map Prod.snd ++
            (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix tape C D d (i+m))).1 := by
  intro m
  induction m with
  | zero => intro i verdicts inp hv hi hk; simp [campOriginsAt, eval, segmentRouteDec]
  | succ m ih =>
      intro i verdicts inp hv hi hk
      obtain ⟨tail, next, he, ht, hn, hf⟩ :=
        marked_nextAt tape C D d fallback H i verdicts inp hv hi (by omega)
      obtain ⟨tail', hp, hr⟩ := originSegmentAt_replay_next
        (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i H inp hi
      have htail : tail' = tail := by
        have he' : originEval H (originProdNKAt tape C D d fallback
            ((originEval H (markedPrefix tape C D d i)).1.map Prod.snd ++
              (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts) = (tail', next) := by
          simp only [originProdNKAt, hv, List.map_append, List.map_map,
            show (Prod.snd ∘ (fun x : Bytes × State => (true,x))) = id from rfl,
            List.map_id] at hr
          simp only [originProdNKAt, hv, originEval_bind, hr, hn, originEval,
            Option.getD_some, List.append_nil]
        exact congrArg Prod.fst (he'.symm.trans he)
      subst tail'
      have hw := route_boundary dec emptyTable
        (originEval H (markedPrefix tape C D d i)).1 tail
        (eval H (AspisR33.HitMass.verifier D d inp)).1
      rw [← hp] at hw
      have hb := ih (i+1)
        (verdicts ++ [(next, (eval H (AspisR33.HitMass.verifier D d next)).2)]) next
        (by simp [hv]) hn (by omega)
      simp only [campOriginsAt, eval_bind, recordOrigin_eval, he,
        OracleProgramRecording.eval_record, eval, List.append_nil, segmentRouteDec]
      rw [← List.append_assoc, ht]
      simp only [← applyTrace_append] at hb ⊢
      rw [ht]
      have hidx : i+1+m = i+(m+1) := by omega
      rw [hidx] at hb
      linarith

/-- Each honest-origin occurrence is charged exactly once across all replayed segments. -/
theorem campaign_route_exact (dec : AspisRows40.Starts.BDec) {n m : Nat}
    (tape : Nat → State) (C : CampNK n (m+1)) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec dec emptyTable
      (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) (m+1) [] [])).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix tape C D d m)).1 := by
  obtain ⟨inp, hi⟩ := originSegmentAt_present tape C D d 0 H (by omega)
  have hb := campaign_tail_route_exact dec tape C D d fallback H m 0
    [(inp, (eval H (AspisR33.HitMass.verifier D d inp)).2)] inp
    (by simp) hi (by omega)
  simp only [campOriginsAt, eval_bind, recordOrigin_eval, originProdNKAt, replayOrigin,
    originEval_bind, originEval, eval, List.length_nil, List.append_nil, List.nil_append, hi,
    Option.getD_some, OracleProgramRecording.eval_record, segmentRouteDec]
  simpa only [markedPrefix, Nat.zero_add, applyTrace_append] using hb

#print axioms campaign_tail_route_exact
#print axioms campaign_route_exact
end AspisRR.Round319
end
