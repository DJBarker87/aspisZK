import AspisRR28VerifierPrefixMass
import AspisR33CleanJoin

/-! The accepted-failure reduction uses the recovered CHARGED PREFIX, not
all starts in the terminal Merkle completion. Its verifier arm has ONE row
charge. All actual terminal reads remain in projected and in kappa's budget.
This is a model reduction, not source refinement or a FreshKS bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round32
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisRR.VerifierPrefix
attribute [local instance] Classical.propDecidable

def rowCampaign (D : LiteralByteProtocol.Decoder) (P : Prover) :=
  campaign D (canon P) (fun _ _ => (Program.done () : Program Bytes State Unit))

/-- Exact prefix trace: both programs retain every prior occurrence. -/
theorem rowCampaign_trace (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    (eval H (rowCampaign D P)).1 = (eval H (AspisR33.ChargePrefix.charged D P)).1 := by
  simp only [rowCampaign, campaign, suffix, VerifierPrefix.rows, eval_bind, AspisRR.Operational.track_eval,
    eval, List.append_nil, AspisR33.ChargePrefix.charged_eval,
    AspisR33.ChargePrefix.base_trace]
  rfl

/-- Reconstruct only public oracle reads from the full actual recorded run.
No private tape or future-event budget enters this definition. -/
def verifierRowScore (D : LiteralByteProtocol.Decoder) (P : Prover)
    (r : RawCutProverCompiler.RunView) : ℚ :=
  score (eval (OracleProgramReplay.oracleOf r.1) (rowCampaign D P)).2

/-- All 975 potential terminal reads remain in the experiment. They do not
start another scan in the recovered-prefix verifier observable. -/
theorem verifier_one_charge (D : LiteralByteProtocol.Decoder) (P : Prover)
    (d : Decision) :
    lazyMean (AspisR33.HitMass.projected D d P) emptyTable (verifierRowScore D P) ≤
      AspisRowStarts40.verifierCharge40 := by
  have law : lazyMean (AspisR33.HitMass.projected D d P) emptyTable (verifierRowScore D P) =
      lazyMean (rowCampaign D P) emptyTable (fun r => score r.2) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    unfold verifierRowScore
    have replay := OracleProgramReplay.eval_oracleOf H
      (rowCampaign D P) (eval H (AspisR33.HitMass.projected D d P)).1
      (FS.eval_consistent H _) (by
        intro a ha
        rw [rowCampaign_trace] at ha
        obtain ⟨tail, eq⟩ := AspisR33.HitMass.chronological_prefix D d P H
        rw [eq, List.map_append]
        exact List.mem_append_left _ ha)
    rw [replay]
  rw [law]
  exact campaign_mass D (canon P) _

/-- The actual accepted clean transcript hit is reduced to this charged
prefix by the library theorem, with its final decoding already discharged.
The total-work budget is used for the collision-clean domain, not as Q_H. -/
theorem accepted_hit_in_prefix (D : LiteralByteProtocol.Decoder) (P : Prover) (B : Nat)
    (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B) :
    AspisR33.FailureBound.HitInPrefix40 D P B :=
  (AspisR33.CleanJoin.no_third_route D P B budget).1

#check @verifier_one_charge
#check @accepted_hit_in_prefix
#print axioms rowCampaign_trace
#print axioms verifier_one_charge
#print axioms accepted_hit_in_prefix
end AspisRR.Round32
end
