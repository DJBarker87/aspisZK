import AspisCampaignFinalRowReplay
import AspisFinalRounds
import AspisRelationEquality

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8R15.ExactTowerBase
attribute [local irreducible] FinalRows.causalState

/-- Native scalar equality preserves the sample and continuation used by the
certificate schedule; it need not identify unused block coordinates. -/
theorem scalar_preserves_schedule (H J : Oracle) (s : State) (row : U8)
    (bound : row.val < 96) (payload : Slice U8)
    (same : transcript.Transcript.scalar_k (dig J) ⟨bytesOf s,()⟩ row payload =
      transcript.Transcript.scalar_k (dig H) ⟨bytesOf s,()⟩ row payload) :
    (R0P.SemSource.qm31Sample (finalRoundDuplex J s row payload).1,
      (finalRoundDuplex J s row payload).2) =
    (R0P.SemSource.qm31Sample (finalRoundDuplex H s row payload).1,
      (finalRoundDuplex H s row payload).2) := by
  obtain ⟨qh,hh,_,eh⟩ := final_round_scalar_refines H s row bound payload
  obtain ⟨qj,hj,_,ej⟩ := final_round_scalar_refines J s row bound payload
  rw [hh,hj] at same
  have he := Prod.mk.inj (Result.ok_injective same)
  apply Prod.ext
  · rw [← ej,← eh,he.1]
  · have hb := congrArg (fun t : Transcript.T => FinalRows.stateOfBytes t.state) he.2
    simpa only [FinalRows.state_roundtrip] using hb

/-- All certificate outcomes replay at their causal entry. Payloads and
successor states are derived from Context and the literal certificate slice. -/
theorem certificate_schedule_model_replay
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (H : Oracle) (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (p : verifier.Prepared) (g : Join.G) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i)
    (certificate : Slice U8) (hc : Join.CertificateSlice proof certificate)
    (n b : Nat) (hb : b+n ≤ 6) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    let st := FinalRows.causalState D (AspisRows40.Protocol.protocol D).extract mpub
      (codecModelBytes proof) parsed H (34+b)
    finalRoundSchedule J certificate n b st = finalRoundSchedule H certificate n b st := by
  dsimp only
  let J := replayOracle (SourceObservations.modelRun D input H).1
  let X := (AspisRows40.Protocol.protocol D).extract
  let st := FinalRows.causalState D X mpub (codecModelBytes proof) parsed H
  change finalRoundSchedule J certificate n b (st (34+b)) = finalRoundSchedule H certificate n b (st (34+b))
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    change finalRoundSchedule J certificate (n+1) b (st (34+b)) = _
    rw [finalRoundSchedule,finalRoundSchedule]
    split
    · cases epair : finalRoundPairModel (finalRoundBytes certificate b) with
      | none => rfl
      | some pair =>
        obtain ⟨m,hm,hf⟩ := FinalRows.context_certificate_messages D X pub proof H mpub parsed p g q i ctx certificate hc b (by omega)
        have hr : (finalRoundRow b).val = 34+b := by
          simp only [finalRoundRow,U8.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega : 34+b < 256)]
        have scalar := final_scalar_model_replay D pub proof input image H mpub parsed ctx.1 ctx.2.1
          (34+b) (by omega) (by omega) (finalRoundRow b) hr (finalRoundBytes certificate b) m hm hf
        have duplex := scalar_preserves_schedule H J (st (34+b)) (finalRoundRow b) (by omega) _ scalar
        have next := (FinalRows.causal_final_step D X mpub (codecModelBytes proof) parsed H q
          (34+b) (by omega) (by omega) (finalRoundRow b) hr (finalRoundBytes certificate b) m hm hf).2
        have tail := ih (b+1) (by omega)
        rw [congrArg Prod.snd duplex]
        change (match finalRoundSchedule J certificate n (b+1) _ with
          | .abort => .abort | .parse s => .parse s
          | .done rs s => .done ((R0P.SemSource.qm31Sample (finalRoundDuplex J (st (34+b)) (finalRoundRow b) (finalRoundBytes certificate b)).1,pair)::rs) s) = _
        rw [congrArg Prod.fst duplex]
        have next' : (finalRoundDuplex H (st (34+b)) (finalRoundRow b) (finalRoundBytes certificate b)).2 = st (34+(b+1)) := by
          simpa only [show 34+(b+1) = (34+b)+1 by omega] using next.symm
        rw [next',tail]
    · rfl

/-- Canonical source outputs make equality of the small source schedules an
exact Result equality, including Parse and abort alternatives. -/
theorem final_rounds_of_schedule_eq (H J : Oracle) (s : State) (certificate : Slice U8)
    (current : aspis_core.field.wide_exact.WideExact) (hc : CanonE current)
    (same : finalRoundSchedule J certificate 6 0 s = finalRoundSchedule H certificate 6 0 s) :
    verifier.candidate.one_tx.final_rounds (dig J) ⟨bytesOf s,()⟩ certificate current =
      verifier.candidate.one_tx.final_rounds (dig H) ⟨bytesOf s,()⟩ certificate current := by
  have hh := final_rounds_refines H s certificate current hc
  have hj := final_rounds_refines J s certificate current hc
  rw [same] at hj
  cases sched : finalRoundSchedule H certificate 6 0 s with
  | abort => simp only [sched] at hh hj; exact hj.trans hh.symm
  | parse s' => simp only [sched] at hh hj; exact hj.trans hh.symm
  | done rs s' =>
    simp only [sched] at hh hj
    obtain ⟨zh,rh,hh,czh,crh,_,ezh,erh⟩ := hh
    obtain ⟨zj,rj,hj,czj,crj,_,ezj,erj⟩ := hj
    have ez : zj = zh := Relation.absE_injective_on _ _ czj czh (ezj.trans ezh.symm)
    have er : rj = rh := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · simp
      · intro j hj hh
        exact Relation.absQM31_injective_on _ _ (crj ⟨j,by simpa using hj⟩)
          (crh ⟨j,by simpa using hh⟩) ((erj ⟨j,by simpa using hj⟩).trans (erh ⟨j,by simpa using hh⟩).symm)
    rw [hj,hh,ez,er]

set_option pp.fullNames true
#check @scalar_preserves_schedule
#print axioms scalar_preserves_schedule
#check @certificate_schedule_model_replay
#print axioms certificate_schedule_model_replay
#check @final_rounds_of_schedule_eq
#print axioms final_rounds_of_schedule_eq
end AspisCampaign.SemanticCode
end
