import AspisRRKS16Weight

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS16
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40 AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4 AspisRR.RoundKS5 AspisRR.RoundKS7
attribute [local instance] Classical.propDecidable

theorem camp_hit_mass_expect (d : Decision) (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (P : ℚ)
    (hP : ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
      expW AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
        (AspisR33.HitMass.verifier D d input) T ≤ P)
    (hadv : ∀ H : Bytes → State, advReads D d A H k [] [] ≤ Q) :
    lazyMean (camp D d A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * P := by
  have key := weighted_first_read_bound_expect AspisRows40.FinalStarts.decFinal
    (classifier40 AspisOneTx.decodePairS) AspisCharge40.charge40
    (AspisV8R19.OracleProgramOps.bind (campP D d A k [] [])
      (fun _ => (Program.done ((), true) : Program Bytes State (Unit × Bool))))
    emptyTable (decFinal_le_charge40 AspisOneTx.decodePairS)
  have h1 : lazyMean (camp D d A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) =
      lazyMean (AspisV8R19.OracleProgramOps.bind (campP D d A k [] [])
        (fun _ => (Program.done ((), true) : Program Bytes State (Unit × Bool)))) emptyTable
        (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
          (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    simp only [eval_bind, eval, List.append_nil, campP_eval]
  have h2 : lazyMean (AspisV8R19.OracleProgramOps.bind (campP D d A k [] [])
        (fun _ => (Program.done ((), true) : Program Bytes State (Unit × Bool)))) emptyTable
        (fun v => decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40
          emptyTable v.1) =
      lazyMean (campP D d A k [] []) emptyTable
        (fun v => dfw emptyTable v.1) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    simp only [eval_bind, eval, List.append_nil]
  have h3 := campP_expected d D A P hP k [] [] emptyTable
  unfold expWc at h3
  have h4 : lazyMean (campP D d A k [] []) emptyTable
      (fun v => dfw emptyTable v.1) =
      lazyMean (campP D d A k [] []) emptyTable
        (fun v => dfw emptyTable v.1 - capMax * (v.2.2 : ℚ)) +
      lazyMean (campP D d A k [] []) emptyTable
        (fun v => capMax * (v.2.2 : ℚ)) := by
    rw [← lazyMean_add]
    apply lazyMean_congr
    intro v
    ring
  have h5 : lazyMean (campP D d A k [] []) emptyTable
      (fun v => capMax * (v.2.2 : ℚ)) ≤ (Q : ℚ) * capMax := by
    have h := OracleProgramLawExt.lazyMean_le_of_eval
      (campP D d A k [] [])
      (Program.done () : Program Bytes State Unit)
      (fun v => capMax * (v.2.2 : ℚ)) (fun _ => (Q : ℚ) * capMax) (by
        intro H
        rw [campP_eval]
        have hq : ((advReads D d A H k [] [] : Nat) : ℚ) ≤ Q := by
          exact_mod_cast hadv H
        have hc := capMax_nonneg
        simp only [eval]
        nlinarith)
    exact h
  rw [h1]
  refine key.trans ?_
  rw [h2, h4]
  linarith


theorem nodeC_hit_mass (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A H k [] [] ≤ Q) :
    lazyMean (camp D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * AspisRowStarts40.verifierCharge40 :=
  camp_hit_mass_expect _ D A k Q _ nodeC_expected hadv

#print axioms nodeC_hit_mass
#print axioms camp_hit_mass_expect
end AspisRR.RoundKS16
end
