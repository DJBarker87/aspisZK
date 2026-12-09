import AspisHonestTranscriptW5
import D0InstanceAdmission
import OraclePortStoredDecisionDraftC4

/-! W5, part 2 (1 December 2026): A_fields at an ARBITRARY oracle, off the row-31 refusal.

For the honest running transcript of `AspisHonestTranscriptW5` (any stored bytes, any oracle `H`,
any public, any message rule whose rows 31 and 32 are payloads, as the Rust prover's opening rows
are), the first 33 erased rows carry the instance fields of `D0InstanceAdmission.Fields`: the
statement bytes parse to `x`, row 31 is the oracle's query reply, row 32 an ordinary challenge,
both messages valid. The only premise beyond the honest public parse is
`¬ CompleteV2Row8.Row31Refused` of the row-31 reply: the counted row-31 event of `FailureUnion`.
The decision's query vector exists on the same event (`queries_ok`).

Also: on every honest transcript of length at least 33, the challenges at rows 27..30 and 32 are
ordinary at every oracle, and `LiteralChallengeRead.ordinaryAt` of the typed rows returns exactly
those values (`typed_ordinary`); these are the gamma, kappa, alpha0, alpha1 that
`LiteralMatchingData.read` takes. Model statements; no Rust refinement asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFieldsW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
open HonestTranscriptW5
attribute [local instance] Classical.propDecidable

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)

/-- The erased verifier transcript of the published honest proof, at length `n`. -/
abbrev erased (n : Nat) : RawCutTranscriptRun.ErasedPrefix :=
  LiteralTranscript.erasePrefix
    (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub (proofOf stored H pub step) n)

theorem erased_statement (n : Nat) : (erased D E stored H pub step n).statement = pub :=
  AspisR33.transcript_statement ..

theorem erased_entry (n k : Nat) (hk : k < n) :
    (erased D E stored H pub step n).rounds[k]? =
      some (LiteralTranscript.erase (msgAt stored H pub step k), chalAt stored H pub step k) := by
  change ((AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
    (proofOf stored H pub step) n).rounds.map _)[k]? = _
  rw [List.getElem?_map, transcript_entry D E stored H pub step n k hk]
  rfl

theorem take33_entry (n k : Nat) (hk : k < n) (hk33 : k < 33) :
    (AspisOneTx.take33 (erased D E stored H pub step n)).rounds[k]? =
      some (LiteralTranscript.erase (msgAt stored H pub step k), chalAt stored H pub step k) := by
  change ((erased D E stored H pub step n).rounds.take 33)[k]? = _
  rw [List.getElem?_take, if_pos hk33]
  exact erased_entry D E stored H pub step n k hk

/-- Payload rows other than 0, 26, 31, 33 get an ordinary reply at every oracle. -/
theorem chal_ordinary (k : Nat) (h0 : k ≠ 0) (h26 : k ≠ 26) (h31 : k ≠ 31) (h33 : k ≠ 33)
    (b : SelectedTranscriptParams.Message)
    (hb : step k (prefixOf stored H pub step k) = .payload b) :
    ∃ v s, chalAt stored H pub step k = (TranscriptView.Value.ordinary v, s) :=
  ordinary_row H k h0 h26 h31 _ _ b (by rw [msgAt_off33 stored H pub step k h33, hb]; rfl)

/-- A_FIELDS, at every oracle, off the row-31 refusal. -/
theorem fields (n : Nat) (hn : 33 ≤ n) (x : R0P.Public SemanticPublicWire.M31)
    (data : MatchingSupport.Data AspisWideTower.WideExact)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (b31 b32 : SelectedTranscriptParams.Message)
    (h31 : step 31 (prefixOf stored H pub step 31) = .payload b31)
    (h32 : step 32 (prefixOf stored H pub step 32) = .payload b32)
    (hok : ¬ CompleteV2Row8.Row31Refused (chalAt stored H pub step 31).1) :
    ∃ j, D0InstanceAdmission.Fields (AspisOneTx.take33 (erased D E stored H pub step n)) j ∧
      j.decoded = x ∧ j.data = data ∧
      (chalAt stored H pub step 32).1 = TranscriptView.Value.ordinary j.rho ∧
      j.queryBytes.length = 22 ∧ j.queryBytes.Nodup ∧ ∀ y ∈ j.queryBytes, y < 262144 := by
  have hm31 : msgAt stored H pub step 31 = .payload b31 := by
    rw [msgAt_off33 stored H pub step 31 (by omega), h31]
  have hm32 : msgAt stored H pub step 32 = .payload b32 := by
    rw [msgAt_off33 stored H pub step 32 (by omega), h32]
  rcases row31_dichotomy H (prefixOf stored H pub step 31) (msgAt stored H pub step 31) b31
      (by rw [hm31]; rfl) with ⟨is, his, hl, hnd, hb⟩ | hr
  · obtain ⟨v, s, hv⟩ := chal_ordinary stored H pub step 32 (by omega) (by omega) (by omega)
      (by omega) b32 h32
    refine ⟨⟨x, data, msgAt stored H pub step 31, is, (chalAt stored H pub step 31).2,
      msgAt stored H pub step 32, v, s⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, by rw [hv], hl, hnd, hb⟩
    · change SemanticPublicWire.parsePublic (erased D E stored H pub step n).statement.pubBytes = _
      rw [erased_statement]
      exact hpub
    · rw [take33_entry D E stored H pub step n 31 (by omega) (by omega)]
      have he : chalAt stored H pub step 31 =
          (TranscriptView.Value.queries (.ok is), (chalAt stored H pub step 31).2) :=
        Prod.ext his rfl
      rw [he]
    · rw [take33_entry D E stored H pub step n 32 (by omega) (by omega), hv]
    · rw [hm31]
      simp [LiteralTranscript.valid]
    · rw [hm32]
      simp [LiteralTranscript.valid]
  · exact absurd hr hok

/-- The decision's query vector exists on the same event. -/
theorem queries_ok (n : Nat) (hn : 33 ≤ n) (b31 : SelectedTranscriptParams.Message)
    (h31 : step 31 (prefixOf stored H pub step 31) = .payload b31)
    (hok : ¬ CompleteV2Row8.Row31Refused (chalAt stored H pub step 31).1) :
    ∃ q, OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E stored H pub step n)) =
      some q := by
  have hm31 : msgAt stored H pub step 31 = .payload b31 := by
    rw [msgAt_off33 stored H pub step 31 (by omega), h31]
  rcases row31_dichotomy H (prefixOf stored H pub step 31) (msgAt stored H pub step 31) b31
      (by rw [hm31]; rfl) with ⟨is, his, hl, hnd, hb⟩ | hr
  · exact CompleteV2Row8.queries_take33_of_row31 _ _ _ is
      (erased_entry D E stored H pub step n 31 (by omega)) his ⟨hnd, hl, hb⟩
  · exact absurd hr hok

/-- Typed rows keep the reply of every row. -/
theorem typed_entry (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (k : Nat) (hk : k < 33)
    (m : RawCutTranscriptRun.ErasedMessage) (c : LiteralTranscript.Challenge)
    (h : tr.rounds[k]? = some (m, c)) :
    ((OraclePortStoredDecisionDraftC4.typedRows p q tr).take 33)[k]? =
      some (OraclePortStoredDecisionDraftC4.restore (OraclePortStoredDecisionDraftC4.words p q)
        k m, c) := by
  rw [List.getElem?_take, if_pos hk]
  unfold OraclePortStoredDecisionDraftC4.typedRows
  rw [List.getElem?_mapIdx, h]
  rfl

/-- The typed rows of the honest transcript read back the ordinary challenge of every payload
row other than 0, 26, 31 below 33, at every oracle: gamma, kappa, alpha0, alpha1 at 27..30. -/
theorem typed_ordinary (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (n k : Nat) (hk : k < n) (hk33 : k < 33) (h0 : k ≠ 0) (h26 : k ≠ 26) (h31 : k ≠ 31)
    (b : SelectedTranscriptParams.Message)
    (hb : step k (prefixOf stored H pub step k) = .payload b) :
    ∃ v s, chalAt stored H pub step k = (TranscriptView.Value.ordinary v, s) ∧
      LiteralChallengeRead.ordinaryAt
        ((OraclePortStoredDecisionDraftC4.typedRows p q (erased D E stored H pub step n)).take 33)
        k = some v := by
  obtain ⟨v, s, hv⟩ := chal_ordinary stored H pub step k h0 h26 h31 (by omega) b hb
  refine ⟨v, s, hv, ?_⟩
  unfold LiteralChallengeRead.ordinaryAt
  rw [typed_entry p q _ k hk33 _ _ (erased_entry D E stored H pub step n k hk), hv]
  rfl

#print axioms erased_statement
#print axioms erased_entry
#print axioms take33_entry
#print axioms chal_ordinary
#print axioms fields
#print axioms queries_ok
#print axioms typed_entry
#print axioms typed_ordinary
end AspisRefine.HonestFieldsW5
