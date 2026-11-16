import AspisFinalSumcheckStagesCut
import AspisFinalRounds
import AspisFinalMessage
import AspisFinalQueryModel
import AspisJoinInterface

set_option maxHeartbeats 1600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisFuture.StageD
open aspis_r1_cost_probe
open verifier.candidate.one_tx

/-- Actual final-stage value composition with WeightsEndpoint as the existing
separate hypothesis. This exposes its source/reader domain explicitly; the
Context-to-domain and transcript-row identifications are separate obligations. -/
theorem final_sumcheck_value (H : Oracle) (s : State) (p : verifier.Prepared)
    (hs : p.state = bytesOf s) (message certificate : Slice U8)
    (claim rhs : aspis_core.field.wide_exact.WideExact) (cc : CanonE claim) (crhs : CanonE rhs)
    (geometry : verifier.QueryGeometry)
    (hgeometry : verifier.QueryGeometry.for_range p.queries 0#usize 22#usize = .ok (.Ok geometry))
    (hq : ∀ j : Fin 22, (p.queries.val.getD j.val 0#u32).val < 262144)
    (crho : CanonQM31 p.rho) (d : Relation.ModelData)
    (em : ∀ j : Fin 64, finalMessageModel message j.val = d.f j)
    (hwts : Join.WeightsEndpoint p d)
    (h : final_sumcheck_checks (dig H) p message claim rhs geometry certificate () .NONE = .ok (.Ok ())) :
    let q : Fin 22 → Fin 262144 := fun j => ⟨(p.queries.val.getD j.val 0#u32).val,hq j⟩
    ∃ payload lam r rounds state,
      claims_bytes claim rhs = .ok payload ∧
      transcript.Transcript.scalar_k (dig H) ⟨bytesOf s,()⟩ ROW_CLAIMS (Array.to_slice payload) =
        .ok (lam,(⟨bytesOf (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice payload)).2,()⟩ : Transcript.T)) ∧
      CanonQM31 lam ∧
      finalRoundSchedule H certificate 6 0
        (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice payload)).2 = .done rounds state ∧
      rounds.length = 6 ∧ finalRoundCanon r ∧ r.val.map absQM31 = rounds.map Prod.fst ∧
      AspisAcceptance.FinalCheck LiteralOpeningView.eK rounds (absE claim) (absE rhs)
        (absQM31 lam) (absQM31 p.rho) d q := by
  classical
  dsimp only
  obtain ⟨t,payload,lam,t1,scaled,initial,current,r,t2,eq,digits,fv,w,al,wv,qw,product,embedded,
    combined,tested,ht,hpayload,hlam,hscaled,hinitial,hrounds,heq,hfv,hw,hal,hwv,hqw,hproduct,
    hembedded,hcombined,htested,hcompare⟩ :=
      final_sumcheck_success_stages (dig H) p message certificate claim rhs geometry () .NONE h
  have et : t = (⟨bytesOf s,()⟩ : Transcript.T) := by
    simpa only [transcript.Transcript.resume,hs,bind_ok,Result.ok.injEq] using ht.symm
  subst t
  obtain ⟨lam',hlam',clam,elam⟩ := final_round_scalar_refines H s ROW_CLAIMS
    (by simp [ROW_CLAIMS]) (Array.to_slice payload)
  have same := Result.ok.injEq.mp (hlam.symm.trans hlam')
  have el : lam = lam' := congrArg Prod.fst same
  have et1 : t1 = _ := congrArg Prod.snd same
  subst lam'
  subst t1
  obtain ⟨scaled',hs',cs,es⟩ := wide_mul_qm31_refines rhs lam crhs
  have ee := Result.ok.injEq.mp (hs'.symm.trans hscaled)
  subst scaled'
  obtain ⟨initial',hi',ci,ei⟩ := wide_add_refines claim scaled cc cs
  have ee := Result.ok.injEq.mp (hi'.symm.trans hinitial)
  subst initial'
  have fr := final_rounds_refines H
    (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice payload)).2 certificate initial ci
  cases hschedule : finalRoundSchedule H certificate 6 0
      (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice payload)).2 with
  | abort =>
    simp only [hschedule] at fr
    rw [fr] at hrounds
    simp at hrounds
  | parse state =>
    simp only [hschedule] at fr
    rw [fr] at hrounds
    simp at hrounds
  | done rounds state =>
    simp only [hschedule] at fr
    obtain ⟨current',r',hfr,ccurrent,cr,hlen,ecurrent,er⟩ := fr
    have epair := Result.ok.injEq.mp (hfr.symm.trans hrounds)
    have ecr := congrArg Prod.fst epair
    have same : current' = current ∧ r' = r := by
      have ep := core.result.Result.Ok.inj ecr
      exact ⟨congrArg Prod.fst ep,congrArg Prod.snd ep⟩
    rcases same with ⟨ecurrentSame,erSame⟩
    subst current'
    subst r'
    have erounds : r.val.map absQM31 = rounds.map Prod.fst := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj hj'
        have hj6 : j < 6 := by simpa using hj
        simpa only [List.getElem_map,List.getD,List.getElem?_eq_getElem hj',Option.getD_some] using er ⟨j,hj6⟩
    have cr' : ∀ k : Fin 6, CanonQM31 (finalChallengeAt r k.val) := by
      intro k
      simpa [finalChallengeAt,List.getD,List.getElem?_eq_getElem (show k.val < r.val.length by simp)] using cr k
    obtain ⟨eq0,digits0,heq0,ceq0,_⟩ := final_message_table_fold
      (algebraMap QM31Exact AspisWideTower.WideExact) r cr' (fun _ : Fin 64 => 0)
    have ep0 := Result.ok.injEq.mp (heq0.symm.trans heq)
    have eeq0 : eq0 = eq := congrArg Prod.fst ep0
    have edigits0 : digits0 = digits := congrArg Prod.snd ep0
    subst eq0
    subst digits0
    have cm : finalMessageCanonical message := by
      by_contra hcm
      rw [final_message_at_invalid message eq ceq0 hcm] at hfv
      simp at hfv
    obtain ⟨eq',digits',fv',heq',hfv',cfv,efv⟩ := final_message_at_fold_refines r cr' message cm
    have eqpair := Result.ok.injEq.mp (heq'.symm.trans heq)
    have eeq : eq' = eq := congrArg Prod.fst eqpair
    have edigits : digits' = digits := congrArg Prod.snd eqpair
    subst eq'
    subst digits'
    have ev := core.result.Result.Ok.inj (Result.ok.injEq.mp (hfv'.symm.trans hfv))
    subst fv'
    have fields : (fun j : Fin 64 => finalMessageModel message j.val) = d.f := funext em
    rw [fields] at efv
    have crm : ∀ x ∈ r.val, CanonQM31 x := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
      exact cr ⟨j,by simpa using hj⟩
    obtain ⟨cwv,ewv⟩ := hwts r eq digits w al wv crm heq hw hal hwv
    obtain ⟨g',qw',hg',hqw',cqw,eqw⟩ := final_query_geometry_fold_refines
      LiteralOpeningView.eK p p.queries hq r cr' crho
    have eg := core.result.Result.Ok.inj (Result.ok.injEq.mp (hg'.symm.trans hgeometry))
    subst g'
    have ew := core.result.Result.Ok.inj (Result.ok.injEq.mp (hqw'.symm.trans hqw))
    subst qw'
    obtain ⟨product',hprod',cprod,eprod⟩ := qm31_mul_refines qw lam cqw clam
    have ee := Result.ok.injEq.mp (hprod'.symm.trans hproduct)
    subst product'
    obtain ⟨embedded',hemb',cemb,eemb⟩ := wide_from_qm31_refines product
    have ee := Result.ok.injEq.mp (hemb'.symm.trans hembedded)
    subst embedded'
    obtain ⟨combined',hcomb',ccomb,ecomb⟩ := wide_add_refines wv embedded cwv cemb
    have ee := Result.ok.injEq.mp (hcomb'.symm.trans hcombined)
    subst combined'
    obtain ⟨tested',htest',ctest,etest⟩ := wide_mul_refines fv combined cfv ccomb
    have ee := Result.ok.injEq.mp (htest'.symm.trans htested)
    subst tested'
    rw [Relation.wide_ne_refines tested current ctest ccurrent] at hcompare
    have echeck : absE tested = absE current := by simpa using hcompare
    refine ⟨payload,lam,r,rounds,state,hpayload,hlam',clam,hschedule,hlen,cr,erounds,?_⟩
    unfold AspisAcceptance.FinalCheck
    rw [← erounds]
    have ec0 : absE initial = AspisAcceptance.claim0 LiteralOpeningView.eK (absE claim) (absE rhs) (absQM31 lam) := by
      rw [ei,es]
      unfold AspisAcceptance.claim0
      change absE claim + absE rhs * _ = absE claim + _ * absE rhs
      ring
    rw [ec0] at ecurrent
    rw [← ecurrent,← echeck,etest,ecomb,ewv,eemb,eprod,map_mul,eqw,efv]
    change _ * (_ + _ * _) = _ * (_ + _ * _)
    ring

#print axioms final_sumcheck_value
end AspisRefine
