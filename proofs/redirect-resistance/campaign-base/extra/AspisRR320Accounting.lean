import AspisRR320Model
import AspisRR319Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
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

theorem originSegmentAt_present (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp := by
  obtain ⟨inp, he⟩ := countedSegmentAt_present (Round196.sampleN tape)
    (callCodeN node tape) Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i H hi
  have hx := eraseOrigin_eval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
    Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)
  rw [erase_originSegmentAt] at hx
  exact ⟨inp, by simpa only [hx] using he⟩

theorem marked_nextAt (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i+1)
    (hi : (originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i+1 < k) :
    ∃ tail next,
      let p := originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i
      let pn := originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial (i+1)
      let L := (originEval H p).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1
      originEval H (originProdNK node tape C D d fallback L verdicts) = (tail,next) ∧
      L ++ tail.map Prod.snd = (originEval H pn).1.map Prod.snd ∧
      (originEval H pn).2 = some next ∧
      askCount tail + remainingAsksAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial (i+1) =
        remainingAsksAt (Round196.sampleN tape) (callCodeN node tape)
          Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial i := by
  obtain ⟨tail, ht, hr, hf⟩ := next_tail_fuelAt (Round196.sampleN tape) (callCodeN node tape)
    Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i H inp hi
  obtain ⟨next, hn⟩ := originSegmentAt_present node tape C D d (i+1) H hk
  refine ⟨tail, next, ?_, ?_, hn, hf⟩
  · simp only [originProdNK, hv, originEval_bind, hr, hn, originEval, List.append_nil,
      Option.getD_some]
  · rw [ht, List.map_append, List.map_append, List.map_map]
    simp only [show (Prod.snd ∘ (fun x : Bytes × State => (true,x))) = id from rfl,
      List.map_id, List.append_assoc]

/-- All subsequent segments are paid by the structural remaining ask count. -/
theorem campaign_tail_asks_leAt (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp →
    i+m < k →
    segmentAsks (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) m
      ((originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 ≤
      remainingAsksAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial i := by
  intro m
  induction m with
  | zero => intro i verdicts inp hv hi hk; simp [campOriginsAt, eval, segmentAsks]
  | succ m ih =>
      intro i verdicts inp hv hi hk
      obtain ⟨tail, next, he, ht, hn, hf⟩ := marked_nextAt node tape C D d fallback H i verdicts inp hv hi (by omega)
      have hb := ih (i+1)
        (verdicts ++ [(next, (eval H (AspisR33.HitMass.verifier D d next)).2)]) next
        (by simp [hv]) hn (by omega)
      simp only [campOriginsAt, eval_bind, recordOrigin_eval, he, OracleProgramRecording.eval_record,
        eval, List.append_nil, segmentAsks]
      rw [← List.append_assoc, ht]
      omega



/-- Campaign-wide telescoping for the decision actually used by originSegmentAt. -/
theorem segmentAsks_matched_leAt (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNK node tape C D d fallback) k [] [])).2.2 ≤
      askReadsAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial := by
  cases k with
  | zero => simp [campOriginsAt, eval, segmentAsks]
  | succ m =>
      obtain ⟨inp, hi⟩ := originSegmentAt_present node tape C D d 0 H (by omega)
      have hb := campaign_tail_asks_leAt node tape C D d fallback H m 0
        [(inp, (eval H (AspisR33.HitMass.verifier D d inp)).2)] inp
        (by simp) hi (by omega)
      have hf := first_ask_fuelAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial H
      simp only [campOriginsAt, eval_bind, recordOrigin_eval, originProdNK, replayOrigin,
        originEval_bind, originEval, eval, List.length_nil, List.append_nil, List.nil_append, hi,
        Option.getD_some, OracleProgramRecording.eval_record, segmentAsks]
      omega

/-- Only the original read-count budget is required for the matched count. -/
theorem segmentAsks_matched_budgetAt (node : NodeAddress) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK node C D d Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNK node (Round196.extTape t) C D d fallback) k [] [])).2.2 ≤ Q_H :=
  (segmentAsks_matched_leAt node (Round196.extTape t) C D d fallback H).trans (budget t ht H)



/-- All later route charges telescope to one chronological marked prefix. -/
theorem campaign_tail_route_exact (node : NodeAddress) (dec : AspisRows40.Starts.BDec) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (markedPrefix node tape C D d i)).2 = some inp → i+m < k →
    routeWeightDec dec emptyTable (originEval H (markedPrefix node tape C D d i)).1 +
      segmentRouteDec dec
        (applyTrace emptyTable ((originEval H (markedPrefix node tape C D d i)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1))
        (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) m
          ((originEval H (markedPrefix node tape C D d i)).1.map Prod.snd ++
            (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix node tape C D d (i+m))).1 := by
  intro m
  induction m with
  | zero => intro i verdicts inp hv hi hk; simp [campOriginsAt, eval, segmentRouteDec]
  | succ m ih =>
      intro i verdicts inp hv hi hk
      obtain ⟨tail, next, he, ht, hn, hf⟩ :=
        marked_nextAt node tape C D d fallback H i verdicts inp hv hi (by omega)
      obtain ⟨tail', hp, hr⟩ := originSegmentAt_replay_next
        (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i H inp hi
      have htail : tail' = tail := by
        have he' : originEval H (originProdNK node tape C D d fallback
            ((originEval H (markedPrefix node tape C D d i)).1.map Prod.snd ++
              (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts) = (tail', next) := by
          simp only [originProdNK, hv, List.map_append, List.map_map,
            show (Prod.snd ∘ (fun x : Bytes × State => (true,x))) = id from rfl,
            List.map_id] at hr
          simp only [originProdNK, hv, originEval_bind, hr, hn, originEval,
            Option.getD_some, List.append_nil]
        exact congrArg Prod.fst (he'.symm.trans he)
      subst tail'
      have hw := Round319.route_boundary dec emptyTable
        (originEval H (markedPrefix node tape C D d i)).1 tail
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
theorem campaign_route_exact (node : NodeAddress) (dec : AspisRows40.Starts.BDec) {n m : Nat}
    (tape : Nat → State) (C : CampNK n (m+1)) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec dec emptyTable
      (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) (m+1) [] [])).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix node tape C D d m)).1 := by
  obtain ⟨inp, hi⟩ := originSegmentAt_present node tape C D d 0 H (by omega)
  have hb := campaign_tail_route_exact node dec tape C D d fallback H m 0
    [(inp, (eval H (AspisR33.HitMass.verifier D d inp)).2)] inp
    (by simp) hi (by omega)
  simp only [campOriginsAt, eval_bind, recordOrigin_eval, originProdNK, replayOrigin,
    originEval_bind, originEval, eval, List.length_nil, List.append_nil, List.nil_append, hi,
    Option.getD_some, OracleProgramRecording.eval_record, segmentRouteDec]
  simpa only [markedPrefix, Nat.zero_add, applyTrace_append] using hb


#print axioms originSegmentAt_present
#print axioms marked_nextAt
#print axioms campaign_tail_asks_leAt
#print axioms segmentAsks_matched_leAt
#print axioms segmentAsks_matched_budgetAt
#print axioms campaign_tail_route_exact
#print axioms campaign_route_exact
end AspisRR.Round320
end
