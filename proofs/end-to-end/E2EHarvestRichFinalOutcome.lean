import E2EHarvestRichFinalTotal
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
def scheduleStatus : FinalRoundOutcome → Option Bool
  | .abort => none
  | .parse _ => some false
  | .done _ _ => some true

theorem status_fixed (H K : Oracle) (cert : Slice U8) (n b : Nat) (s t : State) :
    scheduleStatus (finalRoundSchedule H cert n b s) =
      scheduleStatus (finalRoundSchedule K cert n b t) := by
  induction n generalizing b s t with
  | zero => rfl
  | succ n ih =>
    rw [finalRoundSchedule,finalRoundSchedule]
    split
    · cases pair : finalRoundPairModel (finalRoundBytes cert b) with
      | none => rfl
      | some z =>
        obtain ⟨u,v⟩ := z
        have same := ih (b+1)
          (finalRoundDuplex H s (finalRoundRow b) (finalRoundBytes cert b)).2
          (finalRoundDuplex K t (finalRoundRow b) (finalRoundBytes cert b)).2
        cases h : finalRoundSchedule H cert n (b+1)
          (finalRoundDuplex H s (finalRoundRow b) (finalRoundBytes cert b)).2 <;>
          cases k : finalRoundSchedule K cert n (b+1)
            (finalRoundDuplex K t (finalRoundRow b) (finalRoundBytes cert b)).2 <;>
          simp only [h,k,scheduleStatus] at same ⊢ <;> exact same
    · rfl

def finalStatus (flag : Option Bool) (r : Result MerkleResult) : Prop :=
  match flag with
  | none => r = .fail .panic
  | some false => r = .ok (.Err verifier.Error.Parse)
  | some true => r = .ok (.Ok ()) ∨ r = .ok (.Err verifier.Error.Relation)

theorem final_outcome (H : Oracle) (s : State) (p : verifier.Prepared)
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
    (ca : ∀ j, CanonE (Relation.arrayAt p.alpha j)) (ck : CanonE p.kappa) :
    finalStatus (scheduleStatus (finalRoundSchedule H certificate 6 0 s))
      (final_sumcheck_checks (dig H) p message claim rhs geometry certificate () .NONE) := by
  classical
  let payload := codecClaimsBytes claim rhs
  have hpayload := claims_bytes_returns claim rhs
  obtain ⟨lam,hlam,clam,elam⟩ := final_round_scalar_refines H s ROW_CLAIMS
    (by simp [ROW_CLAIMS]) (Array.to_slice payload)
  obtain ⟨scaled,hscaled,cscaled,escaled⟩ := wide_mul_qm31_refines rhs lam crhs
  obtain ⟨initial,hinitial,cinitial,einitial⟩ := wide_add_refines claim scaled cc cscaled
  have fr := final_rounds_refines H
    (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice payload)).2 certificate initial cinitial

  let next := (finalRoundDuplex H s ROW_CLAIMS (Array.to_slice payload)).2
  rw [status_fixed H H certificate 6 0 s next]
  have ht : transcript.Transcript.resume (dig H) () p.state = .ok (⟨bytesOf s,()⟩ : Transcript.T) := by
    simp [transcript.Transcript.resume,hs]
  cases e : finalRoundSchedule H certificate 6 0 next with
  | done rounds state =>
    exact final_sumcheck_total H s p hs message certificate claim rhs cc crhs geometry hgeometry
      hq crho cm variant csem cz ca ck rounds state e
  | abort =>
    rw [show finalRoundSchedule H certificate 6 0 _ = .abort from e] at fr
    simp only [scheduleStatus,finalStatus,final_sumcheck_stages,finalSumcheckStages,
      ht,hpayload,hlam,hscaled,hinitial,fr,lift,bind_ok,uncurry,bind_fail,payload]
  | parse state =>
    rw [show finalRoundSchedule H certificate 6 0 _ = .parse state from e] at fr
    simp only [scheduleStatus,finalStatus,final_sumcheck_stages,finalSumcheckStages,
      ht,hpayload,hlam,hscaled,hinitial,fr,lift,bind_tc_eq,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,payload]
    rfl

#print axioms status_fixed
#print axioms final_outcome

end AspisE2E.PortH.G1.Labelled
