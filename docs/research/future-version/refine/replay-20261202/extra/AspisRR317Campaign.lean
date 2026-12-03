import AspisRR317Step
import AspisRR312Prover
import AspisRR300Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round317
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316


/-- Origin recording with an explicit verifier decision, for matching executions. -/
def campOriginsAt (D : LiteralByteProtocol.Decoder) (d : Decision) (A : OriginAdv) :
    Nat → List (Bytes × State) → List (Input × Bool) →
      Program Bytes State (List (List (Bytes × State) × (Input × Bool)) × Segments)
  | 0, _, _ => .done ([],[])
  | n+1, L, h =>
      bind (recordOrigin (A L h)) fun rp =>
        bind (OracleProgramRecording.record (AspisR33.HitMass.verifier D d rp.1)) fun rv =>
          bind (campOriginsAt D d A n (L ++ (rp.2.map Prod.snd ++ rv.1)) (h ++ [(rp.1,rv.2)])) fun rest =>
            .done ((L ++ (rp.2.map Prod.snd ++ rv.1),(rp.1,rv.2))::rest.1,
              (rp.2,rv.1)::rest.2)

theorem originSegment_present {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp := by
  obtain ⟨inp, he⟩ := Round296.countedSegment_present (Round196.sampleN tape)
    (Round196.callCodeN tape) Round155.tape Round155.tape D C 0 Round168.Fixed.initial i H hi
  have hx := eraseOrigin_eval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)
  rw [erase_originSegment] at hx
  exact ⟨inp, by simpa only [hx] using he⟩

theorem marked_next {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i+1)
    (hi : (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i+1 < k) :
    ∃ tail next,
      let p := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i
      let pn := originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial (i+1)
      let L := (originEval H p).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
      originEval H (originProdNK tape C D fallback L verdicts) = (tail,next) ∧
      L ++ tail.map Prod.snd = (originEval H pn).1.map Prod.snd ∧
      (originEval H pn).2 = some next ∧
      askCount tail + remainingAsks (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D H C 0 Round168.Fixed.initial (i+1) =
        remainingAsks (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D H C 0 Round168.Fixed.initial i := by
  obtain ⟨tail, ht, hr, hf⟩ := next_tail_fuel (Round196.sampleN tape) (Round196.callCodeN tape)
    Round155.tape Round155.tape D C 0 Round168.Fixed.initial i H inp hi
  obtain ⟨next, hn⟩ := originSegment_present tape C D (i+1) H hk
  refine ⟨tail, next, ?_, ?_, hn, hf⟩
  · simp only [originProdNK, hv, originEval_bind, hr, hn, originEval, List.append_nil,
      Option.getD_some]
  · rw [ht, List.map_append, List.map_append, List.map_map]
    simp only [show (Prod.snd ∘ (fun x : Bytes × State => (true,x))) = id from rfl,
      List.map_id, List.append_assoc]

/-- All subsequent segments are paid by the structural remaining ask count. -/
theorem campaign_tail_asks_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp →
    i+m < k →
    segmentAsks (eval H (campOriginsAt D AspisR33.dV_aspisR33 (originProdNK tape C D fallback) m
      ((originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) verdicts)).2.2 ≤
      remainingAsks (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D H C 0 Round168.Fixed.initial i := by
  intro m
  induction m with
  | zero => intro i verdicts inp hv hi hk; simp [campOriginsAt, eval, segmentAsks]
  | succ m ih =>
      intro i verdicts inp hv hi hk
      obtain ⟨tail, next, he, ht, hn, hf⟩ := marked_next tape C D fallback H i verdicts inp hv hi (by omega)
      have hb := ih (i+1)
        (verdicts ++ [(next, (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 next)).2)]) next
        (by simp [hv]) hn (by omega)
      simp only [campOriginsAt, eval_bind, recordOrigin_eval, he, OracleProgramRecording.eval_record,
        eval, List.append_nil, segmentAsks]
      rw [← List.append_assoc, ht]
      omega

#print axioms originSegment_present
#print axioms marked_next
#print axioms campaign_tail_asks_le
end AspisRR.Round317
end
