import AspisCampaignObservedExecution

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Observed
open AspisCampaign AspisCampaign.Terminal AspisCampaign.Round7
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts DecodedFirstReadUnionBound
open AspisCharge40 AspisRowStarts40
attribute [local instance] Classical.propDecidable
def failureProbability (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) : ℚ :=
  lazyMean (run D s []) emptyTable (fun v => campaignFailureMass D k v.2.2)

theorem failureProbability_le_one (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (k : Nat) : failureProbability D s k ≤ 1 := by
  unfold failureProbability
  calc
    _ ≤ lazyMean (run D s []) emptyTable (fun _ => (1 : ℚ)) :=
      AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun H => campaignFailureMass_le_one D k (eval H (run D s [])).2.2)
    _ = 1 := lazyMean_const _ _ _

theorem submission_position (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) (item : Submission)
    (mem : item ∈ (eval H (run D s pre)).2.2) :
    ∃ tail, erase (eval H (run D s pre)).2.1 = erase item.before ++ item.reads ++ tail ∧
      (item.reads, item.verdict) =
        eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 item.input) := by
  induction s generalizing pre with
  | done => simp [run, eval] at mem
  | ask a next ih => exact ih (H a) _ mem
  | submit input next ih =>
      simp only [run, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil] at mem ⊢
      rcases List.mem_cons.mp mem with head | later
      · subst item
        refine ⟨(eval H (run D
          (next (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)))
          (pre ++ label .verifier
            (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).1))).1, ?_, rfl⟩
        rw [run_log]
        simp [erase, label, List.map_append, List.map_map, Function.comp_def,
          List.append_assoc]
      · exact ih _ _ later

theorem item_hit_is_global {X M C Y : Type}
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (D : LiteralByteProtocol.Decoder) (s : Strategy) (H : Bytes → State)
    (item : Submission) (mem : item ∈ (eval H (run D s [])).2.2)
    (hit : hitsChain3 dec bad emptyTable (erase item.before ++ item.reads)) :
    hitsChain3 dec bad emptyTable (eval H (run D s [])).1 := by
  obtain ⟨tail, position, _⟩ := submission_position D s H [] item mem
  have log_eq : erase (eval H (run D s [])).2.1 = (eval H (run D s [])).1 := by
    simpa using run_log D s H []
  rw [log_eq] at position
  rw [position]
  exact hitsChain3_append dec bad emptyTable (erase item.before ++ item.reads) tail hit

theorem submission_consistent (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    ∀ q ∈ erase item.before ++ item.reads, q.2 = H q.1 := by
  obtain ⟨tail, pos, _⟩ := submission_position D s H [] item mem
  have logeq := run_log D s H []
  simp only [List.map_nil, List.nil_append] at logeq
  rw [logeq] at pos
  intro q hq
  apply FS.eval_consistent H (run D s []) q
  rw [pos]
  exact List.mem_append_left _ hq

theorem snapshot_trace (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    (eval H (AspisR33.exp D (prefixProgram (erase item.before) item.input))).1 =
      (erase item.before ++ item.reads) ++ item.reads := by
  have hc := submission_consistent D s H item mem
  have he := prefixProgram_eval (erase item.before) item.input H
    (fun q hq => hc q (List.mem_append_left _ hq))
  obtain ⟨_, _, hv⟩ := submission_position D s H [] item mem
  simp only [AspisR33.exp, AspisR33.HitMass.projected, eval_bind, eval, List.append_nil,
    AspisR33.HitMass.annotated, AspisR33.HitMass.recorded_eval,
    AspisR33.HitMass.original_eval, canon_eval, he, verifier_canon, ← hv]

theorem snapshot_eval (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    extractionView D item =
      eval H (AspisR33.exp D (prefixProgram (erase item.before) item.input)) := by
  apply OracleProgramReplay.eval_oracleOf H _ _ (submission_consistent D s H item mem)
  intro a ha
  rw [snapshot_trace D s H item mem, List.map_append, List.map_append,
    List.mem_append, List.mem_append] at ha
  rw [List.map_append]
  rcases ha with (ha | ha) | ha
  · exact List.mem_append_left _ ha
  · exact List.mem_append_right _ ha
  · exact List.mem_append_right _ ha

theorem snapshot_verdict (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    (extractionView D item).2.2 = item.verdict := by
  rw [snapshot_eval D s H item mem, AspisR33.CleanFacts.accepts_eq,
    AspisR33.HitMass.original_eval, canon_eval]
  have hc := submission_consistent D s H item mem
  rw [prefixProgram_eval _ _ H (fun q hq => hc q (List.mem_append_left _ hq)), verifier_canon]
  exact (congrArg Prod.snd (submission_position D s H [] item mem).choose_spec.2).symm

theorem submission_before_budget (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (pre : Log) (item : Submission)
    (mem : item ∈ (eval H (run D s pre)).2.2) :
    (erase item.before).length + 1111 ≤
      (erase pre).length + (counts D H s).1 + 1111*(counts D H s).2 := by
  induction s generalizing pre with
  | done => simp [run, eval] at mem
  | ask a next ih =>
      have h := ih (H a) _ mem
      simpa [erase, List.map_append, counts, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using h
  | submit input next ih =>
      simp only [run, eval_bind, OracleProgramRecording.eval_record, eval,
        List.append_nil] at mem
      rcases List.mem_cons.mp mem with head | later
      · subst item
        simp only [counts, AspisR33.HitMass.verifier]
        omega
      · have h := ih _ _ later
        have hv := AspisR33.verifier_issued D input.stored H input.statement input.proof
        simp only [erase, List.map_append, List.length_append, erase_label,
          List.length_map, label, AspisR33.HitMass.verifier] at h ⊢
        simp only [counts, AspisR33.HitMass.verifier]
        omega

theorem item_before_budget (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    (erase item.before).length + 1111 ≤ Q + 1111*k := by
  have h := submission_before_budget D s H [] item mem
  have hq := (budget H).1
  have hk := (budget H).2
  simp only [erase, List.map_nil, List.length_nil, Nat.zero_add] at h
  exact h.trans (Nat.add_le_add hq (Nat.mul_le_mul_left 1111 hk))

theorem item_collision_is_global (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2)
    (coll : RecordedBinaryExperimentBin.binaryCollision ((erase item.before).length+1111)
      (extractionView D item)) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
      (eval H (run D s [])) := by
  rw [snapshot_eval D s H item mem] at coll
  change hitsBad _ emptyTable _ at coll ⊢
  rw [snapshot_trace D s H item mem, hitsBad_repeat_suffix] at coll
  obtain ⟨tail, pos, _⟩ := submission_position D s H [] item mem
  have logeq := run_log D s H []
  simp only [List.map_nil, List.nil_append] at logeq
  rw [logeq] at pos
  rw [pos]
  apply TraceAppend.hitsBad_of_prefix
  apply hitsBad_mono _ _ ?_ _ _ coll
  intro a t f hb
  obtain ⟨⟨cover, size, covers⟩, bad⟩ := hb
  exact ⟨⟨cover, size.trans_le (item_before_budget D s Q k budget H item mem), covers⟩, bad⟩

theorem snapshot_charged_prefix (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2) :
    ∃ tail, erase item.before ++ item.reads =
      (eval H (AspisR33.ChargePrefix.charged D
        (prefixProgram (erase item.before) item.input))).1 ++ tail := by
  have hc := submission_consistent D s H item mem
  have he := prefixProgram_eval (erase item.before) item.input H
    (fun q hq => hc q (List.mem_append_left _ hq))
  obtain ⟨tail, ht⟩ := AspisR33.FinalRun.original_split D
    (canon (prefixProgram (erase item.before) item.input)) H
  have hv := (submission_position D s H [] item mem).choose_spec.2
  rw [AspisR33.HitMass.original_eval, canon_eval, he, verifier_canon, ← hv] at ht
  refine ⟨tail, ?_⟩
  rw [AspisR33.ChargePrefix.charged_eval, AspisR33.ChargePrefix.base_eval]
  exact ht

theorem accepted_failure_containment (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (H : Bytes → State) (item : Submission)
    (mem : item ∈ (eval H (run D s [])).2.2)
    (accept : item.verdict = true) (coins : GSConcreteByteDecoderBank.RawCoins)
    (failed : RawRecordedPublicSpendExtractorBin.extract (extractionView D item) coins = none) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
        (eval H (run D s [])) ∨
      hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (run D s [])).1 ∨
      GSConcreteByteDecoderBank.failed
        (AspisWide.GSConcreteReceivedWordInputs.fromWords
          (RawCutWordsFromRunExecutableBin.initialWordsFromRun (extractionView D item))
          (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun (extractionView D item))) coins := by
  let P := prefixProgram (erase item.before) item.input
  let B := (erase item.before).length
  have cap : ∀ H', (eval H' P).1.length ≤ B := fun H' => le_of_eq (prefixProgram_length _ _ H')
  have ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true := by
    rw [← snapshot_eval D s H item mem, snapshot_verdict D s H item mem, accept]
  by_cases collision : RecordedBinaryExperimentBin.binaryCollision (B+1111) (extractionView D item)
  · exact Or.inl (item_collision_is_global D s Q k budget H item mem collision)
  have clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (AspisR33.FailureBound.expE D P)) := by
    change ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
      (eval H (AspisR33.exp D (prefixProgram (erase item.before) item.input)))
    rw [← snapshot_eval D s H item mem]
    exact collision
  have hitPrefix := (AspisR33.CleanJoin.no_third_route D P B cap).1
  by_cases hit : AspisR33.HitMass.prefixHit (AspisCharge40.classifier40 AspisOneTx.decodePairS)
      D P (eval H (AspisR33.exp D P))
  · apply Or.inr ∘ Or.inl
    apply item_hit_is_global _ _ D s H item mem
    change hitsChain3 _ _ emptyTable _ at hit
    rw [AspisR33.exp, AspisR33.HitMass.recovered_eval] at hit
    obtain ⟨tail, ht⟩ := snapshot_charged_prefix D s H item mem
    rw [ht]
    exact hitsChain3_append _ _ _ _ tail hit
  · apply Or.inr ∘ Or.inr
    obtain ⟨checks, nohit⟩ := AspisR33.FailureBound.clean40_at D P B
      (AspisR33.CleanJoin.accepted_checks40 D P B cap)
      (AspisR33.CleanJoin.word_alignment40 D P B cap) hitPrefix H ha
      (not_or.mpr ⟨clean, hit⟩)
    rw [← snapshot_eval D s H item mem] at checks nohit
    by_contra bank
    obtain ⟨w, hw, _⟩ := RawRecordedPublicSpendExtractorBin.extract_of_checks_noHit_bank
      D H (extractionView D item) checks nohit coins bank
    rw [failed] at hw
    cases hw

#print axioms failureProbability_le_one
#print axioms submission_position
#print axioms item_hit_is_global
#print axioms submission_consistent
#print axioms snapshot_trace
#print axioms snapshot_eval
#print axioms snapshot_verdict
#print axioms submission_before_budget
#print axioms item_before_budget
#print axioms item_collision_is_global
#print axioms snapshot_charged_prefix
#print axioms accepted_failure_containment
end AspisCampaign.Observed
end
