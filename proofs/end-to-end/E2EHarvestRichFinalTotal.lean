import E2EHarvestRichPositionCells
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open AspisV8R15.ExactTowerBase AspisFuture.StageD verifier.candidate.one_tx
set_option linter.unusedSimpArgs false
theorem final_sumcheck_total (H : Oracle) (s : State) (p : verifier.Prepared)
    (hs : p.state = bytesOf s) (message certificate : Slice U8)
    (claim rhs : aspis_core.field.wide_exact.WideExact) (cc : CanonE claim) (crhs : CanonE rhs)
    (geometry : verifier.QueryGeometry)
    (hgeometry : verifier.QueryGeometry.for_range p.queries 0#usize 22#usize = .ok (.Ok geometry))
    (hq : ∀ j : Fin 22, (p.queries.val.getD j.val 0#u32).val < 262144)
    (crho : CanonQM31 p.rho)
    (cm : finalMessageCanonical message)
    (variant : p.variant = transport.Variant.S2)
    (csem : ∀ j, CanonQM31 (Relation.arrayAt p.semantic_alpha j))
    (cz : ∀ j, CanonQM31 (Relation.arrayAt p.z j).x ∧ CanonQM31 (Relation.arrayAt p.z j).y)
    (ca : ∀ j, CanonE (Relation.arrayAt p.alpha j)) (ck : CanonE p.kappa)
    (rounds : List (QM31Exact × AspisWideTower.WideExact × AspisWideTower.WideExact)) (state : State)
    (schedule : finalRoundSchedule H certificate 6 0
      (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice (codecClaimsBytes claim rhs))).2 = .done rounds state)
:
    final_sumcheck_checks (dig H) p message claim rhs geometry certificate () .NONE = .ok (.Ok ()) ∨
    final_sumcheck_checks (dig H) p message claim rhs geometry certificate () .NONE =
      .ok (.Err verifier.Error.Relation) := by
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
  obtain ⟨g,qw,hg,hqw,cqw,eqw⟩ := final_query_geometry_fold_refines
    LiteralOpeningView.eK p p.queries hq r cr' crho
  have eg := core.result.Result.Ok.inj (Result.ok_injective (hg.symm.trans hgeometry))
  subst g
  obtain ⟨product,hproduct,cproduct,eproduct⟩ := qm31_mul_refines qw lam cqw clam
  obtain ⟨embedded,hembedded,cembedded,eembedded⟩ := wide_from_qm31_refines product
  obtain ⟨combined,hcombined,ccombined,ecombined⟩ := wide_add_refines wv embedded cwv cembedded
  obtain ⟨tested,htested,ctested,etested⟩ := wide_mul_refines fv combined cfv ccombined

  have compare := Relation.wide_ne_refines tested current ctested ccurrent
  dsimp only [payload] at hlam hrounds
  rw [Parser.final_sumcheck_stages]
  unfold Parser.finalSumcheckStages
  have ht : transcript.Transcript.resume (dig H) () p.state = .ok (⟨bytesOf s,()⟩ : Transcript.T) := by
    simp [transcript.Transcript.resume,hs]
  simp only [ht,hpayload,hlam,hscaled,hinitial,hrounds,heq,hfv,hw,hal,hwv',hqw,hproduct,
    hembedded,hcombined,htested,compare,Hook.note,lift,bind_tc_eq,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,uncurry,Bool.false_eq_true,ite_false]
  split <;> simp

#print axioms final_sumcheck_total

end AspisE2E.PortH.G1.Labelled
