import AspisRRGame
import AspisRRKSDomainBound

/-! The fresh-statement conjunct only restricts the original KS failure
observable. No simulator or mixed-query bound is assumed here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
attribute [local instance] Classical.propDecidable
attribute [local irreducible] RawRecordedPublicSpendExtractorBin.extract

/-- Pointwise inclusion, with the SAME extractor and complete log. -/
theorem rr_failure_sub_ks (r : Run) (coins : GSConcreteByteDecoderBank.RawCoins) :
    WinRR r coins →
      (extractorView r).2.2 = true ∧
        RawRecordedPublicSpendExtractorBin.extract (extractorView r) coins = none := by
  rintro ⟨accepted, _, failed⟩
  exact ⟨accepted, failed⟩

/-- The private-coin mean preserves the original KS failure observable. -/
theorem rr_failure_coin_mass_le (r : Run) :
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator (WinRR r coins)) ≤
      failureMass (extractorView r) := by
  unfold failureMass
  apply mean_mono
  intro coins
  exact indicator_mono (rr_failure_sub_ks r coins)

/-- No event transport or query hypothesis is needed for this monotonicity. -/
theorem rr_failure_mass_le (P : Program Bytes State (Outcome × Bool)) :
    weakMass P ≤ lazyMean P emptyTable (fun r => failureMass (extractorView r)) := by
  unfold weakMass
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  exact rr_failure_coin_mass_le (eval H P)

/-- The same monotonicity for an arbitrary post-run fresh-statement predicate
on the ORIGINAL endpoint carrier. In particular it cannot strengthen a KS
bound into a claim that arbitrary simulator queries are harmless. -/
theorem fresh_failure_mass_le (P : Prover) (D : LiteralByteProtocol.Decoder)
    (fresh : RawCutProverCompiler.RunView → Prop) :
    lazyMean (AspisFailureBound.exp D P) emptyTable (fun r =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
        (r.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract r coins = none ∧ fresh r))) ≤
      lazyMean (AspisFailureBound.exp D P) emptyTable failureMass := by
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  unfold failureMass
  apply mean_mono
  intro coins
  apply indicator_mono
  exact fun h => ⟨h.1, h.2.1⟩

/-- S-empty sanity, now also with an arbitrary adaptive final conjunct.
The only hypothesis is the original adversary query budget. -/
theorem fresh_failure_bound_empty_S (D : LiteralByteProtocol.Decoder) (P : Prover)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (fresh : RawCutProverCompiler.RunView → Prop) :
    lazyMean (AspisFailureBound.exp D P) emptyTable (fun r =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
        (r.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract r coins = none ∧ fresh r))) +
      QueryScanModelFailure.failureProbability (2^18) ≤ domainRHS Q 0 := by
  have bound := failure_bound_empty_S D P Q hq
  exact le_trans (add_le_add (fresh_failure_mass_le P D fresh)
    (le_refl (QueryScanModelFailure.failureProbability (2^18)))) bound

#check @rr_failure_sub_ks
#print axioms rr_failure_sub_ks
#check @rr_failure_coin_mass_le
#print axioms rr_failure_coin_mass_le
#check @rr_failure_mass_le
#print axioms rr_failure_mass_le
#check @fresh_failure_mass_le
#print axioms fresh_failure_mass_le
#check @fresh_failure_bound_empty_S
#print axioms fresh_failure_bound_empty_S
end AspisRR.KSDomain
end
