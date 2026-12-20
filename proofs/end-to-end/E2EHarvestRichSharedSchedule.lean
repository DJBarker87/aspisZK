import E2EHarvestRichReaderContext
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
theorem shared_schedule (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H K : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (other : Join.Context D X pub proof K mpub parsed p g q i)
    (certificate : Slice U8) (hc : Join.CertificateSlice proof certificate)
    (eq : Messages.transcript D X mpub (codecModelBytes proof) parsed K 40 =
          Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)
    (n b : Nat) (hb : b+n ≤ 6) (s : State)
    (hs : FinalRows.causalState D X mpub (codecModelBytes proof) parsed H (34+b) = s)
    (ks : FinalRows.causalState D X mpub (codecModelBytes proof) parsed K (34+b) = s) :
    finalRoundSchedule H certificate n b s = finalRoundSchedule K certificate n b s := by
  induction n generalizing b s with
  | zero => simp only [finalRoundSchedule]
  | succ n ih =>
    have hr : (finalRoundRow b).val = 34+b := by
      simp only [finalRoundRow,U8.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega : 34+b < 256)]
    obtain ⟨m,hm,hf⟩ := FinalRows.context_certificate_messages D X pub proof H mpub parsed p g q i ctx certificate hc b (by omega)
    obtain ⟨k,km,kf⟩ := FinalRows.context_certificate_messages D X pub proof K mpub parsed p g q i other certificate hc b (by omega)
    obtain ⟨he,hn⟩ := FinalRows.causal_final_step D X mpub (codecModelBytes proof) parsed H q (34+b)
      (by omega) (by omega) _ hr _ m hm hf
    obtain ⟨ke,kn⟩ := FinalRows.causal_final_step D X mpub (codecModelBytes proof) parsed K q (34+b)
      (by omega) (by omega) _ hr _ k km kf
    rw [hs] at he hn
    rw [ks,eq] at ke
    rw [ks] at kn
    have same := Prod.mk.inj (Prod.mk.inj (Option.some.inj (he.symm.trans ke))).2
    have val := congrArg SelectedChallengeMap.rhoOf (TranscriptView.Value.ordinary.inj same.1)
    simp only [SelectedChallengeMap.semChal_re] at val
    have tail := ih (b+1) (by omega) _ hn (kn.trans same.2.symm)
    simp only [finalRoundSchedule,tail,val,← same.2]
#print axioms shared_schedule

end AspisE2E.PortH.G1.Labelled
