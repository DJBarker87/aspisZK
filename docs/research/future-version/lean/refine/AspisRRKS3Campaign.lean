import AspisRRKS3Events
import AspisRRKS3Numeric

/-! RR-KS round 3: the WHITE-BOX campaign theorem.

One adaptive adversary, one shared lazily sampled oracle, `k` submissions, every verifier pass in
the one log (`AspisRR.RoundKS2.camp`).  The per-proof proof is opened rather than used as a black
box: for each submission the extraction failure is bounded, oracle by oracle, by the indicator of
the per-proof exceptional event plus the extractor-bank abort `2^-126`
(`AspisRefine.Collision.union_at`); the exceptional events (collision at `N + 1111`, classifier
hit on the charged prefix) are events of a prefix of the campaign log, so their union over the
submissions is contained in ONE collision event and ONE classifier-hit event of the campaign log.
Those two are bounded once on the campaign log: the collision by `kappa (N + 1111)`
(`BinCombinedMerkleCollision.mass`), the hit by the weighted first-read bound with weight
`capMax` per read and `verifierCharge40` once per submission.  The bank abort is paid once per
submission.

`N` bounds the length of the WHOLE campaign log: the adversary's reads and the reads of every
verifier pass. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS3
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisRR.RoundKS2
attribute [local instance] Classical.propDecidable

theorem firstReads_le_length3 {I A : Type} [DecidableEq I]
    (t : Table I A) (tr : List (I × A)) : FS.firstReads t tr ≤ tr.length := by
  induction tr generalizing t with
  | nil => simp [FS.firstReads]
  | cons q rest ih =>
    rcases q with ⟨i, a⟩
    have h := ih (put t i a)
    simp only [FS.firstReads, List.length_cons]
    split <;> omega

/-- Shared term 1: the collision event of the campaign log, once. -/
theorem camp_collision_mass (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N) :
    lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => indicator
        (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N+1111) v)) ≤
      BinCombinedMerkleCollision.kappa (N+1111) := by
  apply BinCombinedMerkleCollision.mass
  intro H
  exact (firstReads_le_length3 _ _).trans ((hbudget H).trans (Nat.le_add_right _ _))

/-- Shared term 2 and the per-verification charge: the classifier-hit event of the campaign log,
once, at `capMax` per read of the log and `verifierCharge40` per submission. -/
theorem camp_hit_mass (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N) :
    lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
      (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 := by
  have key : lazyMean (bind (camp D AspisR33.dV_aspisR33 A k [] []) (fun _ => .done ((), true)))
      emptyTable (fun v => indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (N : ℚ) * capMax + (k : ℚ) * verifierCharge40 := by
    apply weighted_decoded_first_read_bound _ _ charge40
    · exact decFinal_le_charge40 AspisOneTx.decodePairS
    · apply weightedReadsBound_of_traces
      intro H
      simp only [eval_bind, eval, List.append_nil]
      have hw := camp_weight D A H k [] [] emptyTable
      have hq : ((eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length : ℚ) ≤ N := by
        exact_mod_cast hbudget H
      exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right hq capMax_nonneg) le_rfl)
  refine le_trans (le_of_eq ?_) key
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simp only [eval_bind, eval, List.append_nil]

/-- Pointwise in the oracle: the campaign's win mass is at most the indicator of ONE collision
or classifier-hit event of the campaign log, plus the bank abort once per submission. -/
theorem camp_pointwise (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N)
    (H : Bytes → State) :
    campMass (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).2 ≤
      indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N+1111)
          (eval H (camp D AspisR33.dV_aspisR33 A k [] [])) ∨
        hitsChain3 AspisRows40.FinalStarts.decFinal
          (classifier40 AspisOneTx.decodePairS) emptyTable
          (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1) +
        (k : ℚ) * (1 / (2:ℚ)^126) := by
  classical
  have hsum := campMass_le_sum (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).2 k
    (camp_length D AspisR33.dV_aspisR33 A H k [] [])
  have hterm : ∀ i, i < k →
      term i (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).2 ≤
        indicator (AspisR33.FailureBound.bad40 D (pre D AspisR33.dV_aspisR33 A i [] []) N
          (eval H (AspisR33.exp D (pre D AspisR33.dV_aspisR33 A i [] [])))) + 1 / (2:ℚ)^126 := by
    intro i hi
    have hq := pre_budget D A k N hbudget i hi
    have e := camp_get D AspisR33.dV_aspisR33 A H k [] [] i hi
    unfold term
    simp only [e, List.nil_append]
    exact (AspisRR.Round190.single_failure_le D (pre D AspisR33.dV_aspisR33 A i [] []) N hq H).trans
      (AspisRefine.Collision.union_at D (pre D AspisR33.dV_aspisR33 A i [] []) N hq H)
  by_cases hex : ∃ i, i < k ∧ AspisR33.FailureBound.bad40 D
      (pre D AspisR33.dV_aspisR33 A i [] []) N
      (eval H (AspisR33.exp D (pre D AspisR33.dV_aspisR33 A i [] [])))
  · obtain ⟨i, hi, hb⟩ := hex
    have hE : BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N+1111)
          (eval H (camp D AspisR33.dV_aspisR33 A k [] [])) ∨
        hitsChain3 AspisRows40.FinalStarts.decFinal
          (classifier40 AspisOneTx.decodePairS) emptyTable
          (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1 := by
      rcases hb with hc | hh
      · exact Or.inl (collision_transport D A k N H i hi hc)
      · exact Or.inr (hit_transport D A k H i hi hh)
    have hone : indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
          (N+1111) (eval H (camp D AspisR33.dV_aspisR33 A k [] [])) ∨
        hitsChain3 AspisRows40.FinalStarts.decFinal
          (classifier40 AspisOneTx.decodePairS) emptyTable
          (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1) = 1 := by
      unfold indicator; rw [if_pos hE]
    have hcm : campMass (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).2 ≤ 1 := by
      unfold campMass
      apply le_trans (mean_mono ?_) (by rw [mean_const])
      intro coins
      unfold indicator
      split <;> norm_num
    rw [hone]
    have : (0 : ℚ) ≤ (k : ℚ) * (1 / (2:ℚ)^126) := by positivity
    linarith
  · push_neg at hex
    have hle : ∀ i ∈ Finset.range k,
        term i (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).2 ≤ 1 / (2:ℚ)^126 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 := hterm i hi'
      have hn := hex i hi'
      unfold indicator at h1
      rw [if_neg hn] at h1
      linarith
    calc campMass (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).2
        ≤ ∑ i ∈ Finset.range k, term i (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).2 := hsum
      _ ≤ ∑ i ∈ Finset.range k, 1 / (2:ℚ)^126 := Finset.sum_le_sum hle
      _ = (k : ℚ) * (1 / (2:ℚ)^126) := by simp
      _ ≤ _ := le_add_of_nonneg_left (ind_nonneg _)

/-- THE WHITE-BOX CAMPAIGN THEOREM.  For every decoder, every adaptive adversary and every
`k`, with `N` bounding the length of the whole campaign log (adversary reads and every verifier
pass), the win probability is at most
`kappa (N + 1111) + (N * capMax + k * verifierCharge40) + k * 2^-126`.
The shared terms are paid once at the total budget; the per-verification terms once per
submission. -/
theorem campaign_white_box (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤
      BinCombinedMerkleCollision.kappa (N+1111) +
        ((N : ℚ) * capMax + (k : ℚ) * verifierCharge40) + (k : ℚ) * (1 / (2:ℚ)^126) := by
  unfold campaignWin
  have h1 : lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => campMass v.2) ≤
      lazyMean (camp D AspisR33.dV_aspisR33 A k [] []) emptyTable
        (fun v => (indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
            (N+1111) v) +
          indicator (hitsChain3 AspisRows40.FinalStarts.decFinal
            (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) +
          (k : ℚ) * (1 / (2:ℚ)^126)) :=
    AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (fun H =>
      (camp_pointwise D A k N hbudget H).trans
        (add_le_add_left (indicator_or_le _ _) _))
  refine h1.trans ?_
  rw [lazyMean_add, lazyMean_add, lazyMean_const]
  have hc := camp_collision_mass D A k N hbudget
  have hh := camp_hit_mass D A k N hbudget
  linarith

/-- The same, with the query-scan failure of each of the `k` extractions on the left (the
per-proof endpoint's convention), and the whole expression `campRhs`. -/
theorem campaign_white_box_scan (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N) :
    campaignWin D AspisR33.dV_aspisR33 A k +
        (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤ campRhs N k := by
  have h := campaign_white_box D A k N hbudget
  have hs : (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) ≤
      (k : ℚ) * (1 / (2:ℚ)^454) :=
    mul_le_mul_of_nonneg_left QueryScanModelFailure.exhaustion_bound (Nat.cast_nonneg _)
  unfold campRhs sharedTerm perVerTerm
  linarith

/-- THE ADDITIVE FORM: for `1 <= k` and `N <= 2^150`, the campaign win probability is at most
`(N + k) / 2^100`. -/
theorem campaign_additive (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hk : 1 ≤ k) (hN : N ≤ 2^150)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ ((N : ℚ) + (k : ℚ)) / 2^100 := by
  have h := campaign_white_box_scan D A k N hbudget
  have hs : (0 : ℚ) ≤ (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) :=
    mul_nonneg (Nat.cast_nonneg _) queryScan_nonneg
  exact (by linarith : campaignWin D AspisR33.dV_aspisR33 A k ≤ campRhs N k).trans
    (campRhs_le_work N k hk hN)

/-- D4 for the campaign: with `t = N + k` (every hash invocation of the campaign, the verifier
passes included, plus one step per submission) and `eps = campRhs N k`, the win probability is
at most `eps`, and `t / eps >= 2^100`. -/
theorem campaign_D4 (D : LiteralByteProtocol.Decoder) (A : Adv) (k N : Nat)
    (hk : 1 ≤ k) (hN : N ≤ 2^150)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D AspisR33.dV_aspisR33 A k [] [])).1.length ≤ N) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ campRhs N k ∧
      (2:ℚ)^100 ≤ ((N : ℚ) + (k : ℚ)) / campRhs N k := by
  have h := campaign_white_box_scan D A k N hbudget
  have hs : (0 : ℚ) ≤ (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) :=
    mul_nonneg (Nat.cast_nonneg _) queryScan_nonneg
  exact ⟨by linarith, d4_ratio N k hk hN⟩

/-- One submission recovers the per-proof endpoint exactly. -/
theorem campaign_white_box_one_rhs (N : Nat) : campRhs N 1 = AspisNumeric.rhs N :=
  campRhs_one N

#print axioms firstReads_le_length3
#print axioms camp_collision_mass
#print axioms camp_hit_mass
#print axioms camp_pointwise
#print axioms campaign_white_box
#print axioms campaign_white_box_scan
#print axioms campaign_additive
#print axioms campaign_D4
#print axioms campaign_white_box_one_rhs
end AspisRR.RoundKS3
end
