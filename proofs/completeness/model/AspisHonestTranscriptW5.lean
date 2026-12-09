import AspisR33Protocol
import AspisCompleteV2Row8

/-! W5, part 1 (1 December 2026): the honest forty-row transcript at an ARBITRARY oracle `H`.

The R33 runner `AspisR33.transcriptR33` replays a fixed proof `pf : Nat → Message` against an
oracle. The honest prover (Rust `prove_from_semantics`, host_semantic `build_with_material`) does
not fix its messages in advance: the message of row i is computed after the replies of rows
0..i-1 (`t.scalar_k`, `t.queries`). This module models that as a message rule
`step : Nat → Prefix → Message` (row i, the prefix the prover has seen) and defines

- `prefixOf stored H pub step n`: the prover's own running transcript, the oracle's reply to each
  row computed by the same `LiteralByteSampler.samp` the verifier uses; row 33 is the message the
  verifier derives from the stored bytes (`AspisR33.derived33`), as in `protocolR33`;
- `proofOf stored H pub step`: the proof the prover publishes, `fun i => step i (prefixOf .. i)`.

`transcript_eq` (reads its own writes): for every `D`, `E`, stored bytes, oracle `H`, public and
rule `step`, the verifier's transcript of the published proof equals the prover's running
transcript, at every length. No property of `H` is used.

Sampler shapes, for every `H`: a payload at a row other than 0, 26, 31 gets an `.ordinary` reply
(`ordinary_row`); row 31 gets a `.queries` reply which is either a valid 22-element list or the
counted refusal `CompleteV2Row8.Row31Refused` (`row31_dichotomy`, from `Row8.reply_dichotomy`).
Model statements only; no Rust refinement is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestTranscriptW5
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps AspisR1
attribute [local instance] Classical.propDecidable

/-- The honest prover's message rule: row index and the prefix it has seen. -/
abbrev Step := Nat → LiteralTranscript.Prefix → LiteralTranscript.Message

/-- The message actually placed at row `n` after prefix `P`: the verifier-derived row-33 message,
the prover's rule elsewhere (`protocolR33.msg`). -/
def rowMsg (stored : Bytes) (step : Step) (n : Nat) (P : LiteralTranscript.Prefix) :
    LiteralTranscript.Message :=
  if n = 33 then AspisR33.derived33 stored P else step n P

/-- The prover's running transcript. -/
def prefixOf (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) : Nat → LiteralTranscript.Prefix
  | 0 => ⟨pub, []⟩
  | n+1 =>
    let P := prefixOf stored H pub step n
    let m := rowMsg stored step n P
    P.ext m (eval H (LiteralByteSampler.samp n P m).toProgram).2

/-- The published proof. -/
def proofOf (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) : LiteralByteProtocol.Proof :=
  fun i => step i (prefixOf stored H pub step i)

/-- Message and reply of row `i` of the running transcript. -/
abbrev msgAt (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (i : Nat) : LiteralTranscript.Message :=
  rowMsg stored step i (prefixOf stored H pub step i)

abbrev chalAt (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (i : Nat) : LiteralTranscript.Challenge :=
  (eval H (LiteralByteSampler.samp i (prefixOf stored H pub step i)
    (msgAt stored H pub step i)).toProgram).2

/-- READS ITS OWN WRITES: the verifier's replay of the published proof is the prover's running
transcript, for every oracle. -/
theorem transcript_eq (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)
    (n : Nat) :
    AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
      (proofOf stored H pub step) n = prefixOf stored H pub step n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
        (proofOf stored H pub step) n).ext
      ((AspisR33.protocolR33 D E).msg stored (proofOf stored H pub step) n
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
          (proofOf stored H pub step) n))
      (eval H ((AspisR33.protocolR33 D E).samp n
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
          (proofOf stored H pub step) n)
        ((AspisR33.protocolR33 D E).msg stored (proofOf stored H pub step) n
          (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
            (proofOf stored H pub step) n))).toProgram).2 = _
    rw [ih]
    rfl

theorem prefix_statement (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (n : Nat) : (prefixOf stored H pub step n).statement = pub := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem prefix_length (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (n : Nat) : (prefixOf stored H pub step n).rounds.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((prefixOf stored H pub step n).rounds ++ [_]).length = n + 1
    rw [List.length_append, ih]
    rfl

/-- Every completed row of the running transcript holds the message placed there and the
oracle's reply to it, at the prefix the prover had then. -/
theorem prefix_entry (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (n i : Nat) (hi : i < n) :
    (prefixOf stored H pub step n).rounds[i]? =
      some (msgAt stored H pub step i, chalAt stored H pub step i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((prefixOf stored H pub step n).rounds ++ [_])[i]? = _
    by_cases h : i < n
    · rw [List.getElem?_append_left (by rw [prefix_length]; exact h)]
      exact ih h
    · have he : i = n := by omega
      subst i
      rw [List.getElem?_append_right (by rw [prefix_length]), prefix_length, Nat.sub_self]
      rfl

/-- A shorter running transcript is a prefix of a longer one. -/
theorem prefix_take (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (k n : Nat) (hk : k ≤ n) :
    (prefixOf stored H pub step n).rounds.take k = (prefixOf stored H pub step k).rounds := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  by_cases hi : i < k
  · rw [if_pos hi, prefix_entry stored H pub step n i (by omega),
      prefix_entry stored H pub step k i hi]
  · rw [if_neg hi, List.getElem?_eq_none (by rw [prefix_length]; omega)]

/-- The same entries on the verifier's transcript of the published proof. -/
theorem transcript_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public) (step : Step)
    (n i : Nat) (hi : i < n) :
    (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
      (proofOf stored H pub step) n).rounds[i]? =
      some (msgAt stored H pub step i, chalAt stored H pub step i) := by
  rw [transcript_eq]
  exact prefix_entry stored H pub step n i hi

/-- Off row 33 the placed message is the prover's own rule. -/
theorem msgAt_off33 (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) (i : Nat) (hi : i ≠ 33) :
    msgAt stored H pub step i = step i (prefixOf stored H pub step i) := if_neg hi

theorem msgAt_33 (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (step : Step) :
    msgAt stored H pub step 33 = AspisR33.derived33 stored (prefixOf stored H pub step 33) :=
  if_pos rfl

/-! ### Sampler replies at an arbitrary oracle -/

theorem hD : 5 ≤ SelectedTranscriptParams.params.D := by
  norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]

/-- The byte sampler's reply is the unified sampler's reply under the renamed oracle. -/
theorem value_unified (H : Bytes → State) (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) :
    (eval H (LiteralByteSampler.samp i P m).toProgram).2 =
      (eval (fun a => H a.toBytes) (UnifiedSampler.samp SelectedTranscriptParams.params hD
        i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram).2 := by
  rw [LiteralByteSampler.eval_eq]
  rfl

/-- Rows other than 0, 26 and 31 with a payload get an ordinary reply, at every oracle. -/
theorem ordinary_row (H : Bytes → State) (i : Nat) (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (b : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload b) :
    ∃ v s, (eval H (LiteralByteSampler.samp i P m).toProgram).2 =
      (TranscriptView.Value.ordinary v, s) := by
  rw [value_unified, hm, UnifiedSampler.row_ordinary _ _ i h0 h26 h31,
    DuplexSamplers.plain_eval]
  exact ⟨_, _, rfl⟩

/-- Row 31 with a payload: the reply is a valid query list, or the counted refusal event. -/
theorem row31_dichotomy (H : Bytes → State) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (b : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase m = .payload b) :
    (∃ is : List Nat, (eval H (LiteralByteSampler.samp 31 P m).toProgram).2.1 =
        .queries (.ok is) ∧ is.length = 22 ∧ is.Nodup ∧ ∀ x ∈ is, x < 262144) ∨
      CompleteV2Row8.Row31Refused (eval H (LiteralByteSampler.samp 31 P m).toProgram).2.1 := by
  rw [value_unified, hm]
  rcases CompleteV2Row8.reply_dichotomy SelectedTranscriptParams.params hD
      (fun a => H a.toBytes) (LiteralTranscript.erasePrefix P) b with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

#print axioms transcript_eq
#print axioms prefix_statement
#print axioms prefix_length
#print axioms prefix_entry
#print axioms prefix_take
#print axioms transcript_entry
#print axioms msgAt_off33
#print axioms msgAt_33
#print axioms value_unified
#print axioms ordinary_row
#print axioms row31_dichotomy
end AspisRefine.HonestTranscriptW5
