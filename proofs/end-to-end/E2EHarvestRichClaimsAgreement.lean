import E2EHarvestRichCertificateAgreement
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

theorem claims_agreement (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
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
      (QueryResidualBridge.values i.data q)) :
    ∃ lam s, CanonQM31 lam ∧
      transcript.Transcript.scalar_k (dig H) ⟨p.state,()⟩ ROW_CLAIMS (Array.to_slice (codecClaimsBytes claim rhs)) =
        .ok (lam,⟨bytesOf s,()⟩) ∧
      transcript.Transcript.scalar_k (dig K) ⟨p.state,()⟩ ROW_CLAIMS (Array.to_slice (codecClaimsBytes claim rhs)) =
        .ok (lam,⟨bytesOf s,()⟩) ∧
      finalRoundSchedule H certificate 6 0 s = finalRoundSchedule K certificate 6 0 s := by
  obtain ⟨r,m,c,hr,he,_,ho⟩ := FinalRows.context_claims_row D X pub proof H mpub parsed p g q i ctx claim rhs cc cr ec er
  obtain ⟨r',m',c',hr',ke,_,ko⟩ := FinalRows.context_claims_row D X pub proof K mpub parsed p g q i other claim rhs cc cr ec er
  have hs := FinalRows.causal_state_of_entry D X mpub _ parsed H q 33 (by decide) _ _ he
  have ks := FinalRows.causal_state_of_entry D X mpub _ parsed K q 33 (by decide) _ _ ke
  rw [eq] at ke
  have e := (Prod.mk.inj (Option.some.inj (he.symm.trans ke))).2
  subst c'
  have rh := Result.ok_injective (hr.symm.trans (claims_bytes_returns claim rhs))
  have rk := Result.ok_injective (hr'.symm.trans (claims_bytes_returns claim rhs))
  subst r r'
  obtain ⟨l,hl,cl,_⟩ := final_round_scalar_refines H i.state32 33#u8 (by decide) (Array.to_slice (codecClaimsBytes claim rhs))
  obtain ⟨t,kt,ct,_⟩ := final_round_scalar_refines K i.state32 33#u8 (by decide) (Array.to_slice (codecClaimsBytes claim rhs))
  simp only [FinalRows.observed,FinalRows.resumed,transcript.Transcript.resume,bind_tc_eq,bind_ok,hl,kt,
    FinalRows.state_roundtrip,Result.ok.injEq] at ho ko
  have diff := TranscriptView.Value.ordinary.inj (Prod.mk.inj (ho.trans ko.symm)).1
  have same := Relation.absQM31_injective_on l t cl ct (by
    exact (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact).injective diff)
  have saved := (Messages.context_saved_state_rho D X pub proof H mpub parsed p g q i ctx).1
  refine ⟨l,c.2,cl,?_,?_,shared_schedule D X pub proof H K mpub parsed p g q i ctx other certificate hc eq 6 0 (by decide) _ hs ks⟩
  · rw [saved,ROW_CLAIMS,hl,congrArg Prod.snd ho]
  · rw [saved,ROW_CLAIMS,kt,congrArg Prod.snd ko,same]

#print axioms claims_agreement

end AspisE2E.PortH.G1.Labelled
