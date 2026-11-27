import AspisR33Decision
import OracleProgramReplay

/-! R33 phase 2b causal interfaces, model only. Deployed packed `verify_hooked`,
two-fold schedule; `verify_with_certificate` and one-fold variant are excluded.
No FS2.Protocol coercion, H-dependent prover, follow or charging result. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open CanonicalCutEnrichedTranscript (Words enrichPrefix enrichMessage)
open RawCutTranscriptRun (ErasedPrefix ErasedMessage)

abbrev pr (D : LiteralByteProtocol.Decoder) :=
  protocolR33 D (AspisRows40.Protocol.protocol D).extract

/-- Derived messages are payloads, so enrichment fixes them exactly. -/
theorem enrich_derived (w : Words) (stored : Bytes) (P : LiteralTranscript.Prefix) :
    enrichMessage w (derived33 stored P) = derived33 stored P := by
  unfold derived33
  split <;> rfl

theorem message_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (w : Words) (pf : LiteralByteProtocol.Proof) (i : Nat) (P : LiteralTranscript.Prefix) :
    (pr D).msg stored (RawCutTranscriptRun.proof w pf) i (enrichPrefix w P) =
      enrichMessage w ((pr D).msg stored pf i P) := by
  by_cases h : i = 33
  · simp only [pr, protocolR33, h, if_true, derived33_enrich, enrich_derived]
  · simp only [pr, protocolR33, if_neg h, RawCutTranscriptRun.proof]

theorem transcript_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes) (w : Words)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n : Nat) :
    transcriptR33 (pr D) stored H pub (RawCutTranscriptRun.proof w pf) n =
      enrichPrefix w (transcriptR33 (pr D) stored H pub pf n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [transcriptR33, ih, message_enrich]
    change (enrichPrefix w _).ext (enrichMessage w _)
      (eval H (LiteralByteSampler.samp n (enrichPrefix w _) (enrichMessage w _)).toProgram).2 = _
    rw [RawCutTranscriptRun.byte_sampler_eq, ← RawCutTranscriptRun.prefix_ext]
    rfl

theorem transcript_ignore33 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (n : Nat) :
    transcriptR33 (pr D) stored H pub pf n = transcriptR33 (pr D) stored H pub pf' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [transcriptR33, ih, message_ignore33 _ _ stored pf pf' hpf]

theorem transcript_index (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (k n : Nat) (hn : n < k) :
    (transcriptR33 (pr D) stored H pub pf k).rounds[n]? =
      some ((pr D).msg stored pf n (transcriptR33 (pr D) stored H pub pf n),
        (eval H (chainR33 (pr D) stored H pub pf n).toProgram).2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : n < k
    · change (_ ++ [_])[n]? = _
      rw [List.getElem?_append_left (by rw [transcript_length]; exact h)]
      exact ih h
    · have he : n = k := by omega
      subst n
      change (_ ++ [_])[k]? = _
      rw [List.getElem?_append_right (by rw [transcript_length])]
      simp only [transcript_length, Nat.sub_self, List.getElem?_cons_zero]
      rfl

namespace Starts
/-- Pure terminal counterpart of Starts.verifier, over the causal runner. -/
def verifier (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) : Program Bytes State Bool :=
  bind (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) fun P =>
    .done (d (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase (pf 40)))
end Starts

theorem program_bind_assoc {A B C : Type} (p : Program Bytes State A)
    (f : A → Program Bytes State B) (g : B → Program Bytes State C) :
    bind (bind p f) g = bind p (fun a => bind (f a) g) := by
  induction p with
  | done a => rfl
  | ask q next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind]
    congr 1
    funext a
    exact ih a

namespace Decision
/-- Terminal decision remains an oracle Program; the stored proof is explicit. -/
def verifier (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) : Program Bytes State Bool :=
  bind (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) fun P =>
    d (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase (pf 40))

theorem verifier_eval (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    eval H (verifier D stored d pub pf) =
      let P := transcriptR33 (pr D) stored H pub pf 40
      let final := eval H (d (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase (pf 40)))
      ((((List.range 40).map fun j =>
        (eval H (chainR33 (pr D) stored H pub pf j).toProgram).1).flatten) ++ final.1, final.2) := by
  have h := rows_eval (pr D) stored H pub pf 40 0
  simp only [Nat.zero_add, ← List.range_eq_range'] at h
  change eval H (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) = _ at h
  simp only [verifier, eval_bind, h]

/-- Enrichment transports the rows and terminal check at Program level. -/
theorem rows_terminal_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (w : Words)
    (pf : LiteralByteProtocol.Proof) (k i : Nat) (P : LiteralTranscript.Prefix) :
    bind (rowsR33 (pr D) stored (RawCutTranscriptRun.proof w pf) k i (enrichPrefix w P))
      (fun Q => d (LiteralTranscript.erasePrefix Q)
        (LiteralTranscript.erase (enrichMessage w (pf 40)))) =
    bind (rowsR33 (pr D) stored pf k i P)
      (fun Q => d (LiteralTranscript.erasePrefix Q) (LiteralTranscript.erase (pf 40))) := by
  induction k generalizing i P with
  | zero =>
    simp only [rowsR33, AspisV8R19.OracleProgramOps.bind, CanonicalCutEnrichedTranscript.erasePrefix_enrich,
      CanonicalCutEnrichedTranscript.erase_enrichMessage]
  | succ k ih =>
    simp only [rowsR33, message_enrich]
    change bind (bind (LiteralByteSampler.samp i (enrichPrefix w P)
      (enrichMessage w _)).toProgram _) _ = _
    rw [RawCutTranscriptRun.byte_sampler_eq, program_bind_assoc, program_bind_assoc]
    congr 1
    funext c
    rw [← RawCutTranscriptRun.prefix_ext]
    exact ih (i+1) _

theorem verifier_enrich (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (w : Words)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    verifier D stored d pub (RawCutTranscriptRun.proof w pf) = verifier D stored d pub pf :=
  rows_terminal_enrich D stored d w pf 40 0 ⟨pub, []⟩

theorem verifier_ignore33 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (pub : LiteralTranscript.Public)
    (pf pf' : LiteralByteProtocol.Proof) (hpf : ∀ i, i ≠ 33 → pf i = pf' i) :
    verifier D stored d pub pf = verifier D stored d pub pf' := by
  unfold verifier
  rw [rows_ignore33 _ _ stored pf pf' hpf, hpf 40 (by decide)]

def original (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) :=
  RawCutProverCompiler.experiment P (verifier D stored d)

def compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover) :=
  bind (OracleProgramRecording.record (original D stored d P)) fun v =>
    Program.done (v.2.1.1, RawCutTranscriptRun.proof (build v) v.2.1.2)

def annotated (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover) :=
  original D stored d (compiled D stored d build P)

abbrev recorded (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision) (P : RawCutProverCompiler.Prover) :=
  annotated D stored d (BinCompiledRunWordStability.wordsFromRun D) P

theorem eval_compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :
    eval H (compiled D stored d build P) =
      let v := eval H (original D stored d P)
      (v.1, (v.2.1.1, RawCutTranscriptRun.proof (build v) v.2.1.2)) := by
  rw [compiled, eval_bind, OracleProgramRecording.eval_record]
  simp [eval]

theorem compiled_experiment_eval (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : OracleDecisionFeasibilityCore.Decision)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :
    eval H (annotated D stored d build P) =
      let v := eval H (original D stored d P)
      (v.1 ++ (eval H (verifier D stored d v.2.1.1 v.2.1.2)).1,
        ((v.2.1.1, RawCutTranscriptRun.proof (build v) v.2.1.2), v.2.2)) := by
  rw [annotated, original, RawCutProverCompiler.experiment_eval, eval_compiled]
  dsimp only
  rw [verifier_enrich]
  have hb : (eval H (verifier D stored d
      (eval H (original D stored d P)).2.1.1
      (eval H (original D stored d P)).2.1.2)).2 =
      (eval H (original D stored d P)).2.2 := by
    rw [original, RawCutProverCompiler.experiment_eval]
  rw [hb]

end Decision

namespace Compiler
/-- Pure decision compiler retains the generic recording carrier. -/
def compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover) :=
  bind (OracleProgramRecording.record
    (RawCutProverCompiler.experiment P (Starts.verifier D stored d))) fun v =>
    Program.done (v.2.1.1, RawCutTranscriptRun.proof (build v) v.2.1.2)
theorem eval_compiled (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : ErasedPrefix → ErasedMessage → Bool)
    (build : RawCutProverCompiler.RunView → Words) (P : RawCutProverCompiler.Prover)
    (H : Bytes → State) :
    eval H (compiled D stored d build P) =
      let v := eval H (RawCutProverCompiler.experiment P (Starts.verifier D stored d))
      (v.1, (v.2.1.1, RawCutTranscriptRun.proof (build v) v.2.1.2)) := by
  rw [compiled, eval_bind, OracleProgramRecording.eval_record]
  simp [eval]
end Compiler

#print axioms Decision.eval_compiled
#print axioms Decision.compiled_experiment_eval
#print axioms Compiler.eval_compiled
#print axioms message_enrich
#print axioms transcript_enrich
#print axioms transcript_ignore33
#print axioms transcript_index
#print axioms Decision.verifier_eval
#print axioms Decision.rows_terminal_enrich
#print axioms Decision.verifier_enrich
#print axioms Decision.verifier_ignore33
end AspisR33
end
