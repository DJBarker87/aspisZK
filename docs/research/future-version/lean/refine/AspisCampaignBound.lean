import AspisCampaignContainment
import AspisCampaignNumeric
import OracleProgramLawExt

/-! Conservative campaign bound, explicitly retaining the terminal surcharge.
The failure observable is the round-2 accepted extraction failure event. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

def bankResidual (D : LiteralByteProtocol.Decoder) (item : Submission)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  GSConcreteByteDecoderBank.failed
    (AspisWide.GSConcreteReceivedWordInputs.fromWords
      (RawCutWordsFromRunExecutableBin.initialWordsFromRun (extractionView D item))
      (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun (extractionView D item))) coins

theorem mean_coordinate {I A : Type} [Fintype I] [Fintype A] [Nonempty A]
    [DecidableEq I] (j : I) (f : A → ℚ) :
    mean (fun coins : I → A => f (coins j)) = mean f := by
  rw [resample_cell j]
  simp only [Function.update_self, mean_const]

theorem residual_union_mass (D : LiteralByteProtocol.Decoder) (k : Nat)
    (items : List Submission) :
    mean (fun coins : PrivateCoins k => indicator
      (∃ j : Fin k, ∃ item, items[j.val]? = some item ∧ bankResidual D item (coins j))) ≤
      (k : ℚ) * (1/(2:ℚ)^126) := by
  apply (mean_firstHit_union_le _ (fun _ => (1/(2:ℚ)^126)) ?_).trans
  · simp
  · intro j
    cases he : items[j.val]? with
    | none => simp [he, indicator, mean_const]
    | some item =>
        simp only [Option.some.injEq]
        have hreduce (coins : PrivateCoins k) :
            (∃ other, item = other ∧ bankResidual D other (coins j)) ↔
              bankResidual D item (coins j) := by
          constructor
          · rintro ⟨other, rfl, hb⟩; exact hb
          · intro hb; exact ⟨item, rfl, hb⟩
        rw [mean_congr (fun coins => indicator_iff (hreduce coins)),
          mean_coordinate j (fun c => indicator (bankResidual D item c))]
        exact LiteralFreshBankAbortComposition.bankAbortMass_le _

def globalBad (Q k : Nat) (v : View Bytes State (Log × List Submission)) : Prop :=
  BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k) v ∨
    hitsChain3 AspisRows40.FinalStarts.decFinal
      (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1

theorem campaign_mass_pointwise (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (H : Bytes → State) :
    campaignFailureMass D k (eval H (run D s [])).2.2 ≤
      indicator (globalBad Q k (eval H (run D s []))) + (k:ℚ)*(1/(2:ℚ)^126) := by
  by_cases bad : globalBad Q k (eval H (run D s []))
  · rw [indicator, if_pos bad]
    exact (campaignFailureMass_le_one D k _).trans (le_add_of_nonneg_right (by positivity))
  · rw [indicator, if_neg bad, zero_add]
    apply le_trans (mean_mono ?_) (residual_union_mass D k (eval H (run D s [])).2.2)
    intro coins
    apply indicator_mono
    rintro ⟨j, item, index, accept, fail⟩
    have mem : item ∈ (eval H (run D s [])).2.2 := List.mem_of_getElem? index
    have contain := accepted_failure_containment D s Q k budget H item mem accept (coins j) fail
    exact ⟨j, item, index, contain.resolve_left (fun coll => bad (Or.inl coll)) |>.resolve_left
      (fun hit => bad (Or.inr hit))⟩

/-- ONE global collision and decoded-hit bound. All verifier calls, including
rejected terminal calls, are retained in this conservative decoded budget. -/
theorem failureProbability_conservative (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤
      BinCombinedMerkleCollision.kappa (Q+1111*k) +
        (Q:ℚ)*AspisPerStep.RowStarts.capMax +
        (k:ℚ)*(verifierFullCharge + 1/(2:ℚ)^126) := by
  have decoded : lazyMean (run D s []) emptyTable (fun v => indicator
      (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q:ℚ)*AspisPerStep.RowStarts.capMax + (k:ℚ)*verifierFullCharge := by
    have bound := global_decoded_mass D s Q k budget
    have same := OracleProgramLawExt.lazyMean_eq_of_eval
      (run D s []) (bind (run D s []) (fun _ => .done ((),true)))
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))
      (fun H => by simp only [eval_bind, eval, List.append_nil])
    exact same.le.trans bound
  calc
    _ ≤ lazyMean (run D s []) emptyTable (fun v => indicator (globalBad Q k v) +
          (k:ℚ)*(1/(2:ℚ)^126)) :=
      AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (campaign_mass_pointwise D s Q k budget)
    _ = lazyMean (run D s []) emptyTable (fun v => indicator (globalBad Q k v)) +
          (k:ℚ)*(1/(2:ℚ)^126) := by rw [lazyMean_add, lazyMean_const]
    _ ≤ lazyMean (run D s []) emptyTable (fun v =>
          indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k) v) +
          indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
            (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1)) +
          (k:ℚ)*(1/(2:ℚ)^126) := by
      exact add_le_add (AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun _ => indicator_or_le _ _)) le_rfl
    _ ≤ _ := by
      rw [lazyMean_add]
      have coll := collision_mass D s Q k budget
      linarith

def conservativeRhs (Q k : Nat) : ℚ := Numeric.rhs Q k +
  (k:ℚ)*975*AspisPerStep.RowStarts.capMax

/-- The requested expression WITH the explicitly retained surcharge. The
scan allowance is added arithmetically; it is not part of failureProbability. -/
theorem failureProbability_with_surcharge (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    failureProbability D s k ≤ conservativeRhs Q k := by
  have bound := failureProbability_conservative D s Q k budget
  unfold conservativeRhs Numeric.rhs verifierFullCharge at *
  have extra : 0 ≤ (k:ℚ)*(1/(2:ℚ)^454) := by positivity
  linarith

/-- For every positive all-submission budget, the surcharged expression is
already too large, independently of the quadratic collision term. -/
theorem surcharge_violates (k : Nat) (positive : 0 < k) :
    (k:ℚ)/(2:ℚ)^100 < conservativeRhs 0 k := by
  have cap := AspisNumeric.capMax_ge
  have verifier := AspisNumeric.verifierCharge40_ge
  have hk : (0:ℚ) < k := by exact_mod_cast positive
  have hc : 0 ≤ BinCombinedMerkleCollision.kappa (0+1111*k) := by
    unfold BinCombinedMerkleCollision.kappa; positivity
  have charge : (1:ℚ)/2^100 < AspisRowStarts40.verifierCharge40 +
      975*AspisPerStep.RowStarts.capMax := by
    norm_num at cap verifier ⊢
    linarith
  have hm := mul_lt_mul_of_pos_left charge hk
  unfold conservativeRhs Numeric.rhs
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have bank : 0 ≤ (k:ℚ)*(1/(2:ℚ)^126) := by positivity
  have scan : 0 ≤ (k:ℚ)*(1/(2:ℚ)^454) := by positivity
  simp only [Nat.zero_add] at hc
  nlinarith

/-- Exactly the small-work range in which min(1, conservativeRhs 0 t) fails
to prove the metric. This is a bound obstruction, not an attack lower bound. -/
theorem surcharge_small_range_iff (t : Nat) :
    ((t:ℚ)/(2:ℚ)^100 < min 1 (conservativeRhs 0 t)) ↔ 0 < t ∧ t < 2^100 := by
  constructor
  · intro h
    have hone := h.trans_le (min_le_left _ _)
    have ht : (t:ℚ) < (2:ℚ)^100 := (div_lt_one (by positivity)).mp hone
    have upper : t < 2^100 := by exact_mod_cast ht
    refine ⟨?_, upper⟩
    by_contra hz
    have : t = 0 := by omega
    subst t
    norm_num [conservativeRhs, Numeric.rhs, BinCombinedMerkleCollision.kappa] at h
  · rintro ⟨positive, small⟩
    apply lt_min
    · apply (div_lt_one (by positivity)).mpr
      exact_mod_cast small
    · exact surcharge_violates t positive

#check @failureProbability_conservative
#check @failureProbability_with_surcharge
#check @surcharge_small_range_iff
#print axioms mean_coordinate
#print axioms residual_union_mass
#print axioms campaign_mass_pointwise
#print axioms failureProbability_conservative
#print axioms failureProbability_with_surcharge
#print axioms surcharge_violates
#print axioms surcharge_small_range_iff
end AspisCampaign
end
