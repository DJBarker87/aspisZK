import AspisCampaignCertificateReplay
import AspisFinalClaimsRow
import AspisFinalSumcheckStagesCut
import AspisGeomSavedState

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisV8R15.ExactTowerBase
attribute [local irreducible] AspisR33.transcriptR33

/-- At the computed claims supplied by the accepted arithmetic, all digest
operations in the actual final check replay from the same model log. -/
theorem context_final_check_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input) (image : Stage2.InputImage pub proof input)
    (H : Oracle) (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (p : verifier.Prepared) (g : Join.G) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D (AspisRows40.Protocol.protocol D).extract pub proof H mpub parsed p g q i)
    (message certificate : Slice U8) (hc : Join.CertificateSlice proof certificate)
    (claim rhs : aspis_core.field.wide_exact.WideExact) (cc : CanonE claim) (cr : CanonE rhs)
    (ec : absE claim = i.data.p1.eval i.data.alpha1)
    (er : absE rhs = AspisFuture.StageD.rhs2Of LiteralOpeningView.eK
      (SelectedChallengeMap.rhoOf i.rho) (QueryResidualBridge.values i.data q))
    (geometry : verifier.QueryGeometry)
    (success : verifier.candidate.one_tx.final_sumcheck_checks (dig H) p message claim rhs
      geometry certificate () .NONE = .ok (.Ok ())) :
    let J := replayOracle (SourceObservations.modelRun D input H).1
    verifier.candidate.one_tx.final_sumcheck_checks (dig J) p message claim rhs
      geometry certificate () .NONE =
      verifier.candidate.one_tx.final_sumcheck_checks (dig H) p message claim rhs
        geometry certificate () .NONE := by
  dsimp only
  let J := replayOracle (SourceObservations.modelRun D input H).1
  let X := (AspisRows40.Protocol.protocol D).extract
  let st := FinalRows.causalState D X mpub (codecModelBytes proof) parsed H
  have saved := (Messages.context_saved_state_rho ContractNe ContractMap D X pub proof H mpub parsed p g q i ctx).1
  have modelSaved := FinalRows.context_model_saved_state D X pub proof H mpub parsed p g q i ctx
  change st 33 = i.state32 at modelSaved
  have pstate : p.state = bytesOf (st 33) := saved.trans (congrArg bytesOf modelSaved.symm)
  have msg := FinalRows.context_claims_message D X pub proof H mpub parsed p g q i ctx claim rhs ec er
  obtain ⟨raw,hraw,_,frame⟩ := Messages.claims_supplier claim rhs cc cr
  let m := AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload (absE claim) (absE rhs))
    (AspisR33.claimsPayload_length _ _)
  have hm : (AspisR33.protocolR33 D X).msg (codecModelBytes proof)
      (Messages.msgsOf D X mpub (codecModelBytes proof) parsed H) 33
      (FinalRows.causalPrefix D X mpub (codecModelBytes proof) parsed H 33) = .payload m := by
    rw [AspisR33.message_33,← Messages.row33_consistent,msg]
    rfl
  have scalarEq := final_scalar_model_replay D pub proof input image H mpub parsed ctx.1 ctx.2.1
    33 (by omega) (by omega) 33#u8 rfl (Array.to_slice raw) m hm frame.symm
  have next := (FinalRows.causal_final_step D X mpub (codecModelBytes proof) parsed H q
    33 (by omega) (by omega) 33#u8 rfl (Array.to_slice raw) m hm frame.symm).2
  change st 34 = (finalRoundDuplex H (st 33) 33#u8 (Array.to_slice raw)).2 at next
  obtain ⟨t,payload,lam,t1,scaled,initial,current,r,t2,eq,digits,fv,w,al,wv,qw,product,embedded,
    combined,tested,ht,hpayload,hlam,hscaled,hinitial,hrounds,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    final_sumcheck_success_stages (dig H) p message certificate claim rhs geometry () .NONE success
  have et : t = (⟨bytesOf (st 33),()⟩ : Transcript.T) := by
    simpa only [transcript.Transcript.resume,pstate,bind_ok,Result.ok.injEq] using ht.symm
  subst t
  have ep : payload = raw := Result.ok_injective (hpayload.symm.trans hraw)
  subst payload
  simp only [verifier.candidate.one_tx.ROW_CLAIMS] at hlam
  obtain ⟨l,hl,cl,el⟩ := final_round_scalar_refines H (st 33) 33#u8 (by decide) (Array.to_slice raw)
  have epair := Prod.mk.inj (Result.ok_injective (hlam.symm.trans hl))
  have et1 : t1 = (⟨bytesOf (st 34),()⟩ : Transcript.T) := by
    rw [next]
    exact epair.2
  obtain ⟨scaled',hs',cs,es⟩ := wide_mul_qm31_refines rhs lam cr
  have es' : scaled' = scaled := Result.ok_injective (hs'.symm.trans hscaled)
  have cscaled : CanonE scaled := es' ▸ cs
  obtain ⟨initial',hi',ci,ei⟩ := wide_add_refines claim scaled cc cscaled
  have ei' : initial' = initial := Result.ok_injective (hi'.symm.trans hinitial)
  have cinitial : CanonE initial := ei' ▸ ci
  have schedule := certificate_schedule_model_replay D pub proof input image H mpub parsed p g q i ctx certificate hc 6 0 (by omega)
  have roundsEq := final_rounds_of_schedule_eq H J (st 34) certificate initial cinitial schedule
  rw [← et1] at roundsEq
  rw [Parser.final_sumcheck_stages,Parser.final_sumcheck_stages]
  unfold Parser.finalSumcheckStages
  simp only [transcript.Transcript.resume,pstate,bind_tc_eq,bind_ok]
  rw [hraw]
  simp only [bind_ok,uncurry,lift,verifier.candidate.one_tx.ROW_CLAIMS]
  change Aeneas.Std.bind (transcript.Transcript.scalar_k (dig J) ⟨bytesOf (st 33),()⟩
    33#u8 (Array.to_slice raw)) _ = _
  rw [scalarEq]
  rw [hlam]
  simp only [bind_ok,uncurry]
  rw [hscaled]
  simp only [bind_ok]
  rw [hinitial]
  simp only [bind_ok]
  rw [roundsEq]

set_option pp.fullNames true
#check @context_final_check_replay
#print axioms context_final_check_replay
end AspisCampaign.SemanticCode
end
