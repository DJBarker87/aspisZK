import AspisR33ChargeHitMass

/-! R33 causal weighted hit mass. Model only: deployed packed `verify_hooked`,
two-fold schedule; `verify_with_certificate` and one-fold variant excluded.
This is the charged classifier event, not yet the accepted failure event. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.ChargedHitMass40
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40

theorem restricted_union_bound_weighted40 (decodePair : AspisAcceptance.Codec)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (HitMass.projected D d P) emptyTable
      (fun run => indicator (HitMass.prefixHit (classifier40 decodePair) D P run)) ≤
      (Q : ℚ) * capMax + verifierCharge40 := by
  rw [HitMass.hit_mass]
  apply weighted_decoded_first_read_bound AspisRows40.FinalStarts.decFinal
    (classifier40 decodePair) charge40 (ChargePrefix.charged D P) emptyTable
  · exact decFinal_le_charge40 decodePair
  · apply weightedReadsBound_of_traces
    intro H
    exact ChargedWeight40.charged_weight40 D P Q hq H

#print axioms restricted_union_bound_weighted40
end AspisR33.ChargedHitMass40
end
