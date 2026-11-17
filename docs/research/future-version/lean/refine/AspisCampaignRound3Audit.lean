import AspisCampaignBound

/-! Round 3 model statements and axioms audit. The conservative coefficient
is explicit; no sharp campaign security conclusion is claimed. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign
open FS FS2
open AspisR1
open AspisV8R19.OracleResampling

/-- The single-item scan envelope can be added k times without assuming
independence. This sum is an allowance, not a new probability definition. -/
theorem failureProbability_scan_allowance (D : LiteralByteProtocol.Decoder)
    (s : Strategy) (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k + (k:ℚ)*QueryScanModelFailure.failureProbability (2^18) ≤
      conservativeRhs Q k := by
  have b := failureProbability_conservative D s Q k budget
  have scan := mul_le_mul_of_nonneg_left QueryScanModelFailure.exhaustion_bound
    (Nat.cast_nonneg k : (0:ℚ) ≤ k)
  unfold conservativeRhs Numeric.rhs verifierFullCharge at *
  linarith

/-- The conservative estimate and the actual observable's normalization
combine by min; no sum of residual allowances is asserted to be a probability. -/
theorem failureProbability_capped (D : LiteralByteProtocol.Decoder)
    (s : Strategy) (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤ min 1 (conservativeRhs Q k) :=
  le_min (failureProbability_le_one D s k) (failureProbability_with_surcharge D s Q k budget)

/-- Uniform finite attacker tapes may choose different fully adaptive
strategies. Each tape has the same two pathwise budgets; no oracle answer
or verdict is restricted. Private extraction coins remain separate. -/
theorem randomized_failure_with_surcharge {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (D : LiteralByteProtocol.Decoder) (strategy : Tape → Strategy) (Q k : Nat)
    (budget : ∀ tape, Budget D (strategy tape) Q k) :
    mean (fun tape => failureProbability D (strategy tape) k) ≤ conservativeRhs Q k := by
  apply (mean_mono (g := fun _ => conservativeRhs Q k) ?_).trans
  · rw [mean_const]
  · intro tape
    exact failureProbability_with_surcharge D (strategy tape) Q k (budget tape)

#check @verifier_erasure
#print axioms verifier_erasure
#check @verifier_canon
#print axioms verifier_canon
#check @prefixProgram_length
#print axioms prefixProgram_length
#check @prefixProgram_eval
#print axioms prefixProgram_eval
#check @submission_consistent
#print axioms submission_consistent
#check @snapshot_trace
#print axioms snapshot_trace
#check @snapshot_eval
#print axioms snapshot_eval
#check @snapshot_verdict
#print axioms snapshot_verdict
#check @submission_before_budget
#print axioms submission_before_budget
#check @item_before_budget
#print axioms item_before_budget
#check @hitsBad_mono
#print axioms hitsBad_mono
#check @hitsBad_append
#print axioms hitsBad_append
#check @no_hit_of_zero_reads
#print axioms no_hit_of_zero_reads
#check @firstReads_applyTrace_append
#print axioms firstReads_applyTrace_append
#check @hitsBad_repeat_suffix
#print axioms hitsBad_repeat_suffix
#check @item_collision_is_global
#print axioms item_collision_is_global
#check @snapshot_charged_prefix
#print axioms snapshot_charged_prefix
#check @accepted_failure_containment
#print axioms accepted_failure_containment
#check @mean_coordinate
#print axioms mean_coordinate
#check @residual_union_mass
#print axioms residual_union_mass
#check @campaign_mass_pointwise
#print axioms campaign_mass_pointwise
#check @failureProbability_conservative
#print axioms failureProbability_conservative
#check @failureProbability_with_surcharge
#print axioms failureProbability_with_surcharge
#check @surcharge_violates
#print axioms surcharge_violates
#check @surcharge_small_range_iff
#print axioms surcharge_small_range_iff
#check @failureProbability_scan_allowance
#print axioms failureProbability_scan_allowance
#check @failureProbability_capped
#print axioms failureProbability_capped
#check @randomized_failure_with_surcharge
#print axioms randomized_failure_with_surcharge
#check @Numeric.rhs_le_work
#print axioms Numeric.rhs_le_work
#check @failureProbability_le_one
#print axioms failureProbability_le_one
#check @failureProbability_le_work_of_large
#print axioms failureProbability_le_work_of_large
end AspisCampaign
end
