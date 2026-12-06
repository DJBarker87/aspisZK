import AspisFinalSumcheckValue
import AspisWeightsMle
import AspisWeightsEndpointInputs
import AspisCodecClaims

/-! Reverse final composition on the same prepared/model representation domain.
All native final-stage producers are constructed. The existing WeightsEndpoint
identifies their mathematical output; it does not supply producer success. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisBlitzRustConvW2
open Aeneas Aeneas.Std AspisX1 AspisRefine
open AspisV8R15.ExactTowerBase AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisFuture.StageD aspis_r1_cost_probe verifier.candidate.one_tx

/-- FinalCheck implies actual native final_sumcheck_checks success. No final
arithmetic, weights, message evaluation or certificate-call success is assumed. -/
theorem final_sumcheck_converse (H : Oracle) (s : State) (p : verifier.Prepared)
    (hs : p.state = bytesOf s) (message certificate : Slice U8)
    (claim rhs : aspis_core.field.wide_exact.WideExact) (cc : CanonE claim) (crhs : CanonE rhs)
    (geometry : verifier.QueryGeometry)
    (hgeometry : verifier.QueryGeometry.for_range p.queries 0#usize 22#usize = .ok (.Ok geometry))
    (hq : ∀ j : Fin 22, (p.queries.val.getD j.val 0#u32).val < 262144)
    (crho : CanonQM31 p.rho) (d : Relation.ModelData)
    (em : ∀ j : Fin 64, finalMessageModel message j.val = d.f j)
    (cm : finalMessageCanonical message)
    (variant : p.variant = transport.Variant.S2)
    (csem : ∀ j, CanonQM31 (Relation.arrayAt p.semantic_alpha j))
    (cz : ∀ j, CanonQM31 (Relation.arrayAt p.z j).x ∧ CanonQM31 (Relation.arrayAt p.z j).y)
    (ca : ∀ j, CanonE (Relation.arrayAt p.alpha j)) (ck : CanonE p.kappa)
    (hwts : Join.WeightsEndpoint p d)
    (rounds : List (QM31Exact × AspisWideTower.WideExact × AspisWideTower.WideExact)) (state : State)
    (schedule : finalRoundSchedule H certificate 6 0
      (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice (codecClaimsBytes claim rhs))).2 = .done rounds state)
    (check : AspisAcceptance.FinalCheck LiteralOpeningView.eK rounds (absE claim) (absE rhs)
      (R0P.SemSource.qm31Sample
        (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice (codecClaimsBytes claim rhs))).1)
      (absQM31 p.rho) d (fun j => ⟨(p.queries.val.getD j.val 0#u32).val,hq j⟩)) :
    final_sumcheck_checks (dig H) p message claim rhs geometry certificate () .NONE = .ok (.Ok ()) := by
  classical
  let payload := codecClaimsBytes claim rhs
  have hpayload := claims_bytes_returns claim rhs
  obtain ⟨lam,hlam,clam,elam⟩ := final_round_scalar_refines H s ROW_CLAIMS
    (by simp [ROW_CLAIMS]) (Array.to_slice payload)
  obtain ⟨scaled,hscaled,cscaled,escaled⟩ := wide_mul_qm31_refines rhs lam crhs
  obtain ⟨initial,hinitial,cinitial,einitial⟩ := wide_add_refines claim scaled cc cscaled
  have fr := final_rounds_refines H
    (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice payload)).2 certificate initial cinitial
  rw [schedule] at fr
  obtain ⟨current,r,hrounds,ccurrent,cr,hlen,ecurrent,er⟩ := fr
  have erounds : r.val.map absQM31 = rounds.map Prod.fst := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hj'
      have hj6 : j < 6 := by simpa using hj
      simpa only [List.getElem_map,List.getD,List.getElem?_eq_getElem hj',Option.getD_some] using er ⟨j,hj6⟩
  have cr' : ∀ j : Fin 6, CanonQM31 (finalChallengeAt r j.val) := by
    intro j
    simpa [finalChallengeAt,List.getD,j.isLt] using cr j
  obtain ⟨eq,digits,fv,heq,hfv,cfv,efv⟩ := final_message_at_fold_refines r cr' message cm
  obtain ⟨eq',digits',heq',ceq,cdigits⟩ := final_equality_tables_refines r cr'
  have same := Result.ok_injective (heq'.symm.trans heq)
  have e1 : eq' = eq := congrArg Prod.fst same
  have e2 : digits' = digits := congrArg Prod.snd same
  subst eq'
  subst digits'
  obtain ⟨w,hw,hvariant,cf,cx,ex,cp,ep,ef⟩ := weights_new_refines p.variant p.semantic_alpha csem p.z cz
  obtain ⟨wv,hwv,cwv,ewv0⟩ := weights_mle_at_refines w (hvariant.trans variant) cf cx
    (Relation.arrayAt p.alpha ⟨0,by scalar_tac⟩) (Relation.arrayAt p.alpha ⟨1,by scalar_tac⟩) p.kappa
    (ca _) (ca _) ck eq (fun j => by simpa [finalEqAt,Relation.arrayAt,List.getD,j.isLt] using (ceq j).1)
    digits (fun d m => (cdigits d m).1)
  have hal := weights_alpha_prefix p.alpha
  have hwv' : weights.Weights.mle_at w (Array.to_slice p.alpha) p.kappa eq digits = .ok (.Ok wv) := by
    conv_lhs => rw [weights_array_two_eta p.alpha]
    exact hwv
  have crm : ∀ x ∈ r.val, CanonQM31 x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    exact cr ⟨j,by simpa using hj⟩
  have ewv := (hwts r eq digits w (Array.to_slice p.alpha) wv crm heq hw hal hwv').2
  obtain ⟨g,qw,hg,hqw,cqw,eqw⟩ := final_query_geometry_fold_refines
    LiteralOpeningView.eK p p.queries hq r cr' crho
  have eg := core.result.Result.Ok.inj (Result.ok_injective (hg.symm.trans hgeometry))
  subst g
  obtain ⟨product,hproduct,cproduct,eproduct⟩ := qm31_mul_refines qw lam cqw clam
  obtain ⟨embedded,hembedded,cembedded,eembedded⟩ := wide_from_qm31_refines product
  obtain ⟨combined,hcombined,ccombined,ecombined⟩ := wide_add_refines wv embedded cwv cembedded
  obtain ⟨tested,htested,ctested,etested⟩ := wide_mul_refines fv combined cfv ccombined
  have fields : (fun j : Fin 64 => finalMessageModel message j.val) = d.f := funext em
  rw [fields] at efv
  have ec0 : absE initial = AspisAcceptance.claim0 LiteralOpeningView.eK (absE claim) (absE rhs) (absQM31 lam) := by
    rw [einitial,escaled]
    unfold AspisAcceptance.claim0
    change absE claim + absE rhs * _ = absE claim + _ * absE rhs
    ring
  rw [ec0] at ecurrent
  have echeck : absE tested = absE current := by
    rw [etested,ecombined,ewv,eembedded,eproduct,map_mul,eqw,efv,erounds,ecurrent]
    rw [elam]
    unfold AspisAcceptance.FinalCheck at check
    convert check.symm using 1 <;> ring
  have compare : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact tested current = .ok false := by
    rw [Relation.wide_ne_refines tested current ctested ccurrent]
    simp only [echeck,ne_eq,not_true_eq_false,decide_false]
  dsimp only [payload] at hlam hrounds
  rw [Parser.final_sumcheck_stages]
  unfold Parser.finalSumcheckStages
  have ht : transcript.Transcript.resume (dig H) () p.state = .ok (⟨bytesOf s,()⟩ : Transcript.T) := by
    simp [transcript.Transcript.resume,hs]
  simp only [ht,hpayload,hlam,hscaled,hinitial,hrounds,heq,hfv,hw,hal,hwv',hqw,hproduct,
    hembedded,hcombined,htested,compare,Hook.note,lift,bind_tc_eq,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,uncurry,Bool.false_eq_true,ite_false]

#check final_sumcheck_converse
#print axioms final_sumcheck_converse
end AspisBlitzRustConvW2
