import E2EHarvestRichClaimsAgreement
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

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisFuture.StageD verifier.candidate.one_tx

theorem sumcheck_agreement (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H K : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (other : Join.Context D X pub proof K mpub parsed p g q i)
    (certificate : Slice U8) (hc : Join.CertificateSlice proof certificate)
    (eq : Messages.transcript D X mpub (codecModelBytes proof) parsed K 40 =
          Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)
    (claim rhs : aspis_core.field.wide_exact.WideExact) (cc : CanonE claim) (cr : CanonE rhs)
    (ec : absE claim = i.data.p1.eval i.data.alpha1)
    (er : absE rhs = rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
      (QueryResidualBridge.values i.data q))
    (message : Slice U8) (geo : verifier.QueryGeometry) :
    final_sumcheck_checks (dig H) p message claim rhs geo certificate () .NONE =
    final_sumcheck_checks (dig K) p message claim rhs geo certificate () .NONE := by
  obtain ⟨lam,s,cl,hl,kl,sched⟩ := claims_agreement D X pub proof H K mpub parsed p g q i
    ctx other certificate hc eq claim rhs cc cr ec er
  obtain ⟨scaled,mul,cs,_⟩ := wide_mul_qm31_refines rhs lam cr
  obtain ⟨initial,add,ci,_⟩ := wide_add_refines claim scaled cc cs
  have done := certificate_agreement H K s certificate initial ci sched
  simp only [final_sumcheck_stages,finalSumcheckStages,transcript.Transcript.resume,
    claims_bytes_returns,lift,uncurry,bind_tc_eq,bind_ok,hl,kl,mul,add,done]

#print axioms sumcheck_agreement

end AspisE2E.PortH.G1.Labelled
