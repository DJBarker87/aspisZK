import AspisRRKS7Numeric
import AspisRRKS8Trace
import AspisRRKS9Layout
import AspisRRKS6Witness

/-! RR-KS round 9, step 3: the campaign theorem and D4 UNDER `NodeTagSeparated`.

The premise `hsep : NodeSep` says that `decFinal` rejects every node read of the verifier model,
`BinMerkle32Path.nodeInput (children l r)`, at every table.  THIS PREMISE IS FALSE OF THE PINNED
MODEL: `nodeInput_not_separated` derives its negation from round 6's `node_class_inhabited`.  The
theorems below are therefore statements about the verifier in which the node input is replaced by a
separated function (layouts `nodeB`, `nodeC` of `AspisRRKS9Layout`); they apply to that verifier only
through the substitution of the node input in the programs `runLevel`, `runLevels`, `tailB` and
`verifyMerged`, which is NOT carried out here (the weight argument uses only that every read of the
decision is a leaf frame or a node frame, `verifyMerged_shape`, and that those addresses are
rejected).  No statement here concerns the pinned verifier's acceptance.

* `chain_addr`, `merged_weight0`, `mergedAll_weight0`, `dV_weight0`, `pass_weight3`: under `hsep` the
  decision's reads weigh 0 and a verifier pass weighs at most `verifierCharge40`.
* `pass_expected_sep`: `PassExpected verifierCharge40`.
* `campaign_attacker_count5`: win at most
  `kappa (Q + (k+1)*1111) + (Q * capMax + k * verifierCharge40) + k * 2^-126`.
* `campaign_sep_bound`, `campaign_D4_sep`: for `k >= 1` and every `Q` (the adversary's own reads),
  win at most `(Q + k) / 2^100`; the per-submission term is `0.152` units of `2^-100`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS9
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisR33
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortFrozen2Resource
open AspisR1.OracleDecisionMultiTree
open AspisOneTx
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS4 AspisRR.RoundKS5 AspisRR.RoundKS7
open AspisRR.RoundKS8
attribute [local instance] Classical.propDecidable

/-- The verifier model's node reads are rejected by `decFinal` at every table. -/
def NodeSep : Prop :=
  NodeTagSeparated (fun l r => BinMerkle32Path.nodeInput (children l r))

/-- The premise is false of the pinned node input (round 6's witness). -/
theorem nodeInput_not_separated : ¬ NodeSep := by
  intro h
  obtain ⟨T, c, _, _, hd⟩ := AspisRR.RoundKS6.node_class_inhabited
  have e : c = children (c 0) (c 1) := by
    funext i
    fin_cases i <;> rfl
  apply hd
  rw [e]
  exact h (c 0) (c 1) T

theorem forall2_addr (gs : List (List (Bytes × State))) (tr : List (Bytes × State))
    (h : List.Forall₂ ConsumedBy gs tr) :
    ∀ x ∈ tr, ∃ l r : State, x.1 = BinMerkle32Path.nodeInput (children l r) := by
  induction h with
  | nil => intro x hx; simp at hx
  | @cons g y gs' tr' hy _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases hy with ⟨e, w, _, hh⟩ | ⟨e, e', _, hh⟩
      · rcases hh with hh | hh
        · exact ⟨e.2, w, hh⟩
        · exact ⟨w, e.2, hh⟩
      · exact ⟨e.2, e'.2, hh⟩
    · exact ih x hx'

theorem chain_addr (src : List (Bytes × State)) (levels : List (List (Bytes × State)))
    (gss : List (List (List (Bytes × State)))) (h : ChainG src levels gss) :
    ∀ x ∈ levels.flatten, ∃ l r : State, x.1 = BinMerkle32Path.nodeInput (children l r) := by
  induction h with
  | nil => intro x hx; simp at hx
  | @cons src' tr levels' gs gss' _ hf _ ih =>
    intro x hx
    have hx' : x ∈ tr ++ levels'.flatten := by simpa using hx
    rcases List.mem_append.mp hx' with hx1 | hx2
    · exact forall2_addr gs tr hf x hx1
    · exact ih x hx2

/-- One merged slot weighs 0 when node reads are rejected. -/
theorem merged_weight0 (hsep : NodeSep) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (hlen : p.wire.length = 55815) (hscan : scan p.wire)
    (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (verifyMerged p q kind)).1 ≤ 0 := by
  obtain ⟨leafTr, src, levels, gss, he, _, hleaf, _, hch⟩ := verifyMerged_shape H p q kind
  rw [he]
  have hz := weight_zero_of_none (leafTr ++ levels.flatten) (by
    intro x hx T'
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨pos, hpos, hxe, _⟩ := hleaf x hx1
      rw [hxe]
      exact decFinal_leaf p hlen hscan kind pos (by
        have hmem : pos ∈ sortedAll q kind := hpos
        simp only [sortedAll, List.mem_mergeSort, List.mem_range] at hmem
        omega) T'
    · obtain ⟨l, r, hxe⟩ := chain_addr src levels gss hch x hx2
      rw [hxe]
      exact hsep l r T') T
  rw [hz]

theorem mergedAll_weight0 (hsep : NodeSep) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (hlen : p.wire.length = 55815) (hscan : scan p.wire)
    (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (verifyMergedAll p q)).1 ≤ 0 := by
  have w0 := merged_weight0 hsep H p q 0 hlen hscan
  have w1 := merged_weight0 hsep H p q 1 hlen hscan
  have w2 := merged_weight0 hsep H p q 2 hlen hscan
  have e : ∀ T : Table Bytes State,
      decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
        (eval H (OraclePortShortCircuit.short ([] : List (Program Bytes State Bool)))).1 ≤ 0 := by
    intro T; simp [OraclePortShortCircuit.short, eval, decoderFirstWeight]
  have s2 := short_cons_weight H (verifyMerged p q 2) [] 0 0 le_rfl w2 e
  have s1 := short_cons_weight H (verifyMerged p q 1) _ 0 (0 + 0) (by norm_num) w1 s2
  have s0 := short_cons_weight H (verifyMerged p q 0) _ 0 (0 + (0 + 0)) (by norm_num) w0 s1
  have hs := s0 T
  simp only [verifyMergedAll, mergedPrograms, List.map_cons, List.map_nil]
  linarith

/-- The decision of the verifier: its reads weigh 0 when node reads are rejected. -/
theorem dV_weight0 (hsep : NodeSep) (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.dV_aspisR33 stored tr m)).1 ≤ 0 := by
  unfold AspisR33.dV_aspisR33
  split
  · split
    · rename_i p q hp hq
      obtain ⟨hps, hpw, _⟩ := parsedS stored tr p hp
      have hlen := parsedSummed_length stored p hps
      have hscan := parseSummed_scan stored p hps
      simp only [eval_bind, eval, List.append_nil]
      exact mergedAll_weight0 hsep H p q hlen hscan T
    · simp [eval, decoderFirstWeight]
  · simp [eval, decoderFirstWeight]

/-- One verifier pass weighs at most `verifierCharge40` when node reads are rejected. -/
theorem pass_weight3 (hsep : NodeSep) (D : LiteralByteProtocol.Decoder) (input : Input)
    (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1 ≤
      AspisRowStarts40.verifierCharge40 := by
  let row := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
    ⟨input.statement,[]⟩)
  let tail := (eval H (AspisR33.dV_aspisR33 input.stored
    (LiteralTranscript.erasePrefix row.2) (LiteralTranscript.erase (input.proof 40)))).1
  have rows : decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 T
      row.1 ≤ AspisRowStarts40.verifierCharge40 := by
    simpa only [AspisR33.Starts.verifier, eval_bind, eval, List.append_nil] using
      AspisR33.RowStarts40.verifier_weight40 D input.stored (fun _ _ => true) H
        input.statement input.proof T
  have tailW := dV_weight0 hsep input.stored (LiteralTranscript.erasePrefix row.2)
    (LiteralTranscript.erase (input.proof 40)) H (applyTrace T row.1)
  rw [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
  change decoderFirstWeight _ _ T (row.1 ++ tail) ≤ _
  rw [decoderFirstWeight_append]
  linarith

theorem pass_expected_sep (hsep : NodeSep) : PassExpected AspisRowStarts40.verifierCharge40 := by
  intro D input T
  unfold expW
  apply lazyMean_trace_le
  apply weightedReadsBound_of_traces
  intro H
  exact pass_weight3 hsep D input (complete T H) T

/-- THE CAMPAIGN THEOREM, node reads rejected. -/
theorem campaign_attacker_count5 (hsep : NodeSep) (D : LiteralByteProtocol.Decoder) (A : Adv)
    (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤
      BinCombinedMerkleCollision.kappa (Q + (k + 1) * 1111) +
        ((Q : ℚ) * capMax + (k : ℚ) * AspisRowStarts40.verifierCharge40) +
        (k : ℚ) * (1 / (2:ℚ)^126) :=
  campaign_attacker_count3 D A k Q _ (pass_expected_sep hsep) hadv

theorem verifierCharge40_pi : AspisRowStarts40.verifierCharge40 ≤ (151 / 1000 : ℚ) / 2^100 := by
  have h := AspisNumeric.verifierCharge40_le
  calc AspisRowStarts40.verifierCharge40 ≤ 151 / (1000 * 2^100) := h
    _ = (151 / 1000 : ℚ) / 2^100 := by ring

/-- D4 in the attacker's count, `t = Q + k`, for every `Q` and every `k >= 1`. -/
theorem campaign_D4_sep (hsep : NodeSep) (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 :=
  campaign_D4_all D A k Q _ (151 / 1000) (pass_expected_sep hsep) verifierCharge40_pi
    (by norm_num) hk1 hadv

/-- The bound with its per-submission margin shown: for `Q, k <= 2^100`, the win probability is at
most `((3/100) Q + (152/1000) k + 1/10) / 2^100`, so each submission is charged `0.152` units of
`2^-100` against the contract's one unit. -/
theorem campaign_sep_bound (hsep : NodeSep) (D : LiteralByteProtocol.Decoder) (A : Adv)
    (k Q : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D AspisR33.dV_aspisR33 A H k [] [] ≤ Q) :
    campaignWin D AspisR33.dV_aspisR33 A k ≤
      ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / 2^100 := by
  have h := campaign_attacker_count3_scan D A k Q _ (pass_expected_sep hsep) hadv
  have hs : (0 : ℚ) ≤ (k : ℚ) * QueryScanModelFailure.failureProbability (2^18) :=
    mul_nonneg (Nat.cast_nonneg _) queryScan_nonneg
  have h2 := campRhs7_le _ (151 / 1000) verifierCharge40_pi Q k hQ hk
  have e : (151 / 1000 : ℚ) + 1 / 1000 = 152 / 1000 := by norm_num
  rw [e] at h2
  linarith

#print axioms nodeInput_not_separated
#print axioms forall2_addr
#print axioms chain_addr
#print axioms merged_weight0
#print axioms mergedAll_weight0
#print axioms dV_weight0
#print axioms pass_weight3
#print axioms pass_expected_sep
#print axioms campaign_attacker_count5
#print axioms verifierCharge40_pi
#print axioms campaign_D4_sep
#print axioms campaign_sep_bound
end AspisRR.RoundKS9
end
