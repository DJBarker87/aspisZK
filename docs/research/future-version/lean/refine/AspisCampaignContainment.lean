import AspisCampaignSnapshot
import AspisCampaignGlobalMass

/-! Accepted-item containment, with the original private-bank residual.
The decoded event is on the one complete log, not a sum of item events. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead DecodedFirstReadUnionBound
attribute [local instance] Classical.propDecidable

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

theorem hitsBad_mono {I A : Type} [DecidableEq I]
    (b c : I → Table I A → A → Prop) (h : ∀ a t f, b a t f → c a t f)
    (t : Table I A) (tr : List (I × A)) : hitsBad b t tr → hitsBad c t tr := by
  induction tr generalizing t with
  | nil => exact False.elim
  | cons cell rest ih =>
      rintro (⟨fresh, bad⟩ | later)
      · exact Or.inl ⟨fresh, h _ _ _ bad⟩
      · exact Or.inr (ih _ later)

theorem hitsBad_append {I A : Type} [DecidableEq I]
    (bad : I → Table I A → A → Prop) (t : Table I A) (pre tail : List (I × A)) :
    hitsBad bad t (pre ++ tail) ↔
      hitsBad bad t pre ∨ hitsBad bad (applyTrace t pre) tail := by
  induction pre generalizing t with
  | nil => simp [hitsBad, applyTrace]
  | cons cell rest ih =>
      simp only [List.cons_append, hitsBad, applyTrace, ih, or_assoc]

theorem no_hit_of_zero_reads {I A : Type} [DecidableEq I]
    (bad : I → Table I A → A → Prop) (t : Table I A) (tr : List (I × A))
    (hz : firstReads t tr = 0) : ¬ hitsBad bad t tr := by
  induction tr generalizing t with
  | nil => exact id
  | cons cell rest ih =>
      simp only [firstReads] at hz
      by_cases hf : t cell.1 = none
      · simp [hf] at hz
      · simp only [hitsBad, hf, false_and, false_or]
        apply ih
        simpa [hf] using hz

theorem firstReads_applyTrace_append {I A : Type} [DecidableEq I]
    (t : Table I A) (pre tail : List (I × A)) :
    firstReads t (pre ++ tail) = firstReads t pre + firstReads (applyTrace t pre) tail := by
  induction pre generalizing t with
  | nil => simp [firstReads, applyTrace]
  | cons cell rest ih =>
      simp only [List.cons_append, firstReads, applyTrace, ih]
      split_ifs <;> omega

theorem hitsBad_repeat_suffix {I A : Type} [DecidableEq I] [Fintype A] [Inhabited A]
    (bad : I → Table I A → A → Prop) (pre tail : List (I × A)) :
    hitsBad bad emptyTable ((pre ++ tail) ++ tail) ↔ hitsBad bad emptyTable (pre ++ tail) := by
  rw [hitsBad_append]
  have hz := OracleProgramRecording.firstReads_repeat_suffix pre tail
  rw [firstReads_applyTrace_append] at hz
  have zero : firstReads (applyTrace emptyTable (pre ++ tail)) tail = 0 := by omega
  exact or_iff_left (no_hit_of_zero_reads bad _ _ zero)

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

/-- Accepted failure is either the one global collision, a completed decoded
chain in the one global log, or THIS item's private-bank abort. No accepted
failure, hit, or cleanliness premise is hidden in Budget. -/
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

#check @accepted_failure_containment
#print axioms submission_before_budget
#print axioms item_before_budget
#print axioms hitsBad_mono
#print axioms hitsBad_append
#print axioms no_hit_of_zero_reads
#print axioms firstReads_applyTrace_append
#print axioms hitsBad_repeat_suffix
#print axioms item_collision_is_global
#print axioms snapshot_charged_prefix
#print axioms accepted_failure_containment
end AspisCampaign
end
