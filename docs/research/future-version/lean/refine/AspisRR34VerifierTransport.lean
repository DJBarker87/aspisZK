import AspisRR34FreshPrefix

/-! One charged verifier prefix on the ORIGINAL RR log. Terminal completion
reads stay in that log; they are not scanned as additional verifier starts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round34
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 AspisRR.VerifierPrefix

/-- The prefix used by Round32 is literally a prefix of the original RR log,
with its canonical verifier trace identified by program equality. -/
theorem row_prefix_original (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    ∃ tail, (eval H (HitMass.original D dV_aspisR33 P)).1 =
      (eval H (Round32.rowCampaign D P)).1 ++ tail := by
  obtain ⟨tail,ht⟩ := FinalRun.original_split D (canon P) H
  rw [Round32.rowCampaign_trace, ChargePrefix.charged_eval, ChargePrefix.base_eval]
  exact ⟨tail, (canonical_original D dV_aspisR33 P H).1.symm.trans ht⟩

def rrVerifierScore (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (r : Run) : ℚ :=
  score (eval (OracleProgramReplay.oracleOf r.1)
    (Round32.rowCampaign D (forgeryProver P))).2

/-- No restriction on prior simulator, sampler, rejected, or adversary reads.
This is ONE verifierCharge40 for the recovered row-prefix observable. -/
theorem rr_verifier_one_charge (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) :
    lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable (rrVerifierScore D P) ≤
      AspisRowStarts40.verifierCharge40 := by
  have law : lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable (rrVerifierScore D P) =
      lazyMean (Round32.rowCampaign D (forgeryProver P)) emptyTable (fun r => score r.2) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    unfold rrVerifierScore
    have replay := OracleProgramReplay.eval_oracleOf H
      (Round32.rowCampaign D (forgeryProver P))
      (eval H (AspisRR.experiment D dV_aspisR33 P)).1
      (FS.eval_consistent H _) (by
        intro a ha
        have logs := congrArg Prod.fst (original_view D dV_aspisR33 P H)
        change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
          (eval H (HitMass.original D dV_aspisR33 (forgeryProver P))).1 at logs
        obtain ⟨tail,ht⟩ := row_prefix_original D (forgeryProver P) H
        rw [logs, ht, List.map_append]
        exact List.mem_append_left _ ha)
    rw [replay]
  rw [law]
  exact campaign_mass D (canon (forgeryProver P)) _

#print axioms row_prefix_original
#print axioms rr_verifier_one_charge
#check @rr_verifier_one_charge
end AspisRR.Round34
end
