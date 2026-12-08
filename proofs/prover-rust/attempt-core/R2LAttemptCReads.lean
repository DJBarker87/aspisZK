import R2LAttemptCInit

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A receipt belongs to an occurrence, not to a unique input or cache entry.
It includes the failed or divergent read itself when evaluation stops there. -/
structure ReadReceipt where
  occurrence : Nat
  site : SemanticReadSite
  frame : Slice (Slice U8)
  answer : Result (Array U8 32#usize)

def readAbort {A : Type} (effect : RustEffect.Input) : Result A :=
  match effect with
  | .fail e => .fail e

theorem read_abort_bind {A B : Type} (effect : RustEffect.Input)
    (k : RustEffect.Output effect → Result A) (f : A → Result B) :
    Result.vis effect k >>= f = readAbort effect := by
  cases effect with
  | fail e =>
    have hk : k = PEmpty.elim := by funext x; exact PEmpty.elim x
    rw [hk, ← Result.fail_eq_vis]
    exact bind_fail e f

/-- Evaluate the exact read syntax while retaining its finite observed prefix.
A failing read is retained; no later occurrence is invented. -/
def observeReads {A H : Type} (dg : aspis_core.digest.Digest32 H) (hash : H) :
    DigestReadProgram A → Result A × List ReadReceipt
  | .done a => (ok a, [])
  | .read n site frame next =>
    let answer := dg.digest hash frame
    let receipt : ReadReceipt := ⟨n, site, frame, answer⟩
    match answer.match with
    | .ok block =>
      let (out, rest) := observeReads dg hash (next block)
      (out, receipt :: rest)
    | .div => (.div, [receipt])
    | .vis effect _ => (readAbort effect, [receipt])

/-- Erasing receipts gives the exact old evaluator, including all failures. -/
theorem observe_reads_result {A H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (p : DigestReadProgram A) :
    (observeReads dg hash p).1 = p.run dg hash := by
  induction p with
  | done a => rfl
  | read n site frame next ih =>
    simp only [observeReads, DigestReadProgram.run]
    cases h : dg.digest hash frame with
    | ret block => simpa only [Result.match.ok, bind_ok] using ih block
    | div => simp only [Result.match.div, bind_div]
    | vis effect k =>
      simp only [Result.match.vis]
      exact (read_abort_bind effect k (fun answer => (next answer).run dg hash)).symm

/-- This is an attachment to the emitted function, not just an abstract trace. -/
theorem semantic_validated_observed {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    (observeReads dg self.hash (semanticSampleProgram self row framed)).1 =
      r1_wire.SemanticTranscript.sample_block_validated dg self row framed := by
  rw [observe_reads_result, semantic_sample_block_validated_spec]

theorem transcript_block_observed {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : transcript.Transcript H) (row : U8) (payload : Slice U8) :
    (observeReads dg self.hash (transcriptBlockProgram self row payload)).1 =
      transcript.Transcript.block dg self row payload := by
  rw [observe_reads_result, transcript_block_spec]

/-- Two identical frames at different occurrences yield two receipts. A cache
implementation may answer identically, but the read occurrences remain distinct. -/
theorem duplicate_reads_retained {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (frame : Slice (Slice U8)) (block : Array U8 32#usize)
    (h : dg.digest hash frame = ok block) :
    (observeReads dg hash (.read 7 .block frame fun _ =>
      .read 8 .block frame fun _ => .done ())).2 =
      [⟨7, .block, frame, ok block⟩, ⟨8, .block, frame, ok block⟩] := by
  simp only [observeReads, h, Result.match.ok]

/-- Wrong-row refusal consumes no read even with arbitrary digest behavior. -/
theorem semantic_wrong_row_no_reads {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8)
    (h : (row != self.next_row) = true) :
    observeReads dg self.hash (semanticSampleProgram self row framed) =
      (ok (.Err (.RowOrder self.next_row row), self), []) := by
  simp only [semanticSampleProgram, h, Bool.true_eq, ite_true, observeReads]

/-- Failed absorb has exactly one receipt, including the failing read. -/
theorem semantic_absorb_failure_receipt {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8)
    (e : Error) (order : (row != self.next_row) = false)
    (h : dg.digest self.hash (semanticAbsorbFrame self row framed) = .fail e) :
    observeReads dg self.hash (semanticSampleProgram self row framed) =
      (.fail e, [⟨0, .absorb, semanticAbsorbFrame self row framed, .fail e⟩]) := by
  simp only [semanticSampleProgram, order, Bool.false_eq_true, ite_false,
    observeReads, h, Result.match.fail, readAbort]

/-- A block failure retains the preceding successful absorb and no ratchet. -/
theorem semantic_block_failure_receipts {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8)
    (absorbed : Array U8 32#usize) (e : Error)
    (order : (row != self.next_row) = false)
    (ha : dg.digest self.hash (semanticAbsorbFrame self row framed) = ok absorbed)
    (hb : dg.digest self.hash (semanticOutputFrame absorbed 1#u8) = .fail e) :
    observeReads dg self.hash (semanticSampleProgram self row framed) =
      (.fail e, [⟨0, .absorb, semanticAbsorbFrame self row framed, ok absorbed⟩,
        ⟨1, .block, semanticOutputFrame absorbed 1#u8, .fail e⟩]) := by
  simp only [semanticSampleProgram, order, Bool.false_eq_true, ite_false,
    observeReads, ha, hb, Result.match.ok, Result.match.fail, readAbort]

/-- A ratchet failure retains all three reads, even though no value returns. -/
theorem semantic_ratchet_failure_receipts {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8)
    (absorbed block : Array U8 32#usize) (e : Error)
    (order : (row != self.next_row) = false)
    (ha : dg.digest self.hash (semanticAbsorbFrame self row framed) = ok absorbed)
    (hb : dg.digest self.hash (semanticOutputFrame absorbed 1#u8) = ok block)
    (hr : dg.digest self.hash (semanticOutputFrame absorbed 2#u8) = .fail e) :
    observeReads dg self.hash (semanticSampleProgram self row framed) =
      (.fail e, [⟨0, .absorb, semanticAbsorbFrame self row framed, ok absorbed⟩,
        ⟨1, .block, semanticOutputFrame absorbed 1#u8, ok block⟩,
        ⟨2, .ratchet, semanticOutputFrame absorbed 2#u8, .fail e⟩]) := by
  simp only [semanticSampleProgram, order, Bool.false_eq_true, ite_false,
    observeReads, ha, hb, hr, Result.match.ok, Result.match.fail, readAbort]

#print axioms read_abort_bind
#print axioms observe_reads_result
#print axioms semantic_validated_observed
#print axioms transcript_block_observed
#print axioms duplicate_reads_retained
#print axioms semantic_wrong_row_no_reads
#print axioms semantic_absorb_failure_receipt
#print axioms semantic_block_failure_receipts
#print axioms semantic_ratchet_failure_receipts
end PTOP.R2L.C
end
