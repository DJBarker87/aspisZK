import AspisR33Reader
import AspisRec40CallBudget

/-! R33 phase 2a: causal model runner. Deployed packed `verify_hooked`, two-fold
schedule only; `verify_with_certificate` and the one-fold variant are excluded.
`transcriptR33` is a mathematical view only: the Program `rowsR33` binds each
sampler once and never evaluates that view. No H-dependent prover is constructed.
No prior-query/freshness hypothesis or Rust refinement is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open OracleDecisionPrereqSampler (rowBudget)

structure ProtocolR33 where
  r : Nat
  msg : Bytes → LiteralByteProtocol.Proof → Nat → LiteralTranscript.Prefix →
    LiteralTranscript.Message
  samp : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message →
    Sampler Bytes State LiteralTranscript.Challenge
  decode : LiteralByteProtocol.Decoder
  extract : LiteralByteProtocol.Extractor

def protocolR33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor) :
    ProtocolR33 where
  r := 40
  msg := fun stored pf i P => if i = 33 then derived33 stored P else pf i
  samp := LiteralByteSampler.samp
  decode := D
  extract := E

def transcriptR33 (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    Nat → LiteralTranscript.Prefix
  | 0 => ⟨pub, []⟩
  | n+1 =>
    let P := transcriptR33 pr stored H pub pf n
    let m := pr.msg stored pf n P
    P.ext m (eval H (pr.samp n P m).toProgram).2

def chainR33 (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (i : Nat) :=
  let P := transcriptR33 pr stored H pub pf i
  pr.samp i P (pr.msg stored pf i P)

def rowsR33 (pr : ProtocolR33) (stored : Bytes) (pf : LiteralByteProtocol.Proof) :
    Nat → Nat → LiteralTranscript.Prefix → Program Bytes State LiteralTranscript.Prefix
  | 0, _, P => .done P
  | k+1, i, P =>
    let m := pr.msg stored pf i P
    bind (pr.samp i P m).toProgram fun c => rowsR33 pr stored pf k (i+1) (P.ext m c)

theorem message_off33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (i : Nat) (P : LiteralTranscript.Prefix)
    (hi : i ≠ 33) : (protocolR33 D E).msg stored pf i P = pf i := if_neg hi

theorem message_33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (P : LiteralTranscript.Prefix) :
    (protocolR33 D E).msg stored pf 33 P = derived33 stored P := by
  simp [protocolR33]

theorem transcript_first33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) (n : Nat) (hn : n ≤ 33) :
    transcriptR33 (protocolR33 D E) stored H pub pf n =
      (LiteralByteProtocol.protocol D E).transcript H pub pf n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : n ≠ 33 := by omega
    change (transcriptR33 (protocolR33 D E) stored H pub pf n).ext
      ((protocolR33 D E).msg stored pf n (transcriptR33 (protocolR33 D E) stored H pub pf n))
      (eval H ((protocolR33 D E).samp n (transcriptR33 (protocolR33 D E) stored H pub pf n)
        ((protocolR33 D E).msg stored pf n (transcriptR33 (protocolR33 D E) stored H pub pf n))).toProgram).2 = _
    rw [message_off33 D E stored pf n _ hne, ih (by omega)]
    rfl

theorem chain_first33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) (i : Nat) (hi : i < 33) :
    chainR33 (protocolR33 D E) stored H pub pf i =
      (LiteralByteProtocol.protocol D E).chain H pub pf i := by
  unfold chainR33
  rw [transcript_first33 D E stored H pub pf i (by omega)]
  dsimp only
  rw [message_off33 D E stored pf i _ (by omega)]
  rfl

theorem message_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (i : Nat) (P : LiteralTranscript.Prefix) :
    (protocolR33 D E).msg stored pf i P = (protocolR33 D E).msg stored pf' i P := by
  by_cases hi : i = 33
  · simp [protocolR33, hi]
  · simp only [protocolR33, if_neg hi, hpf i hi]

/-- Program equality, for arbitrary starting prefixes and row ranges, is
stronger than equality only for accepted transcripts or a particular oracle. -/
theorem rows_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (k i : Nat) (P : LiteralTranscript.Prefix) :
    rowsR33 (protocolR33 D E) stored pf k i P =
      rowsR33 (protocolR33 D E) stored pf' k i P := by
  induction k generalizing i P with
  | zero => rfl
  | succ k ih =>
    simp only [rowsR33]
    rw [message_ignore33 D E stored pf pf' hpf]
    congr 1
    funext c
    exact ih (i+1) _

theorem rows_eval_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (H : Bytes → State)
    (k i : Nat) (P : LiteralTranscript.Prefix) :
    eval H (rowsR33 (protocolR33 D E) stored pf k i P) =
      eval H (rowsR33 (protocolR33 D E) stored pf' k i P) :=
  congrArg (eval H) (rows_ignore33 D E stored pf pf' hpf k i P)

/-- Complete chronological trace is the flattening of the row-chain traces;
the returned prefix is the mathematical transcript, without operational replay. -/
theorem rows_eval (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (k i : Nat) :
    eval H (rowsR33 pr stored pf k i (transcriptR33 pr stored H pub pf i)) =
      (((List.range' i k).map fun j => (eval H (chainR33 pr stored H pub pf j).toProgram).1).flatten,
        transcriptR33 pr stored H pub pf (i+k)) := by
  induction k generalizing i with
  | zero => simp [rowsR33, eval]
  | succ k ih =>
    simp only [rowsR33, eval_bind]
    change ((eval H (chainR33 pr stored H pub pf i).toProgram).1 ++
      (eval H (rowsR33 pr stored pf k (i+1)
        (transcriptR33 pr stored H pub pf (i+1)))).1,
      (eval H (rowsR33 pr stored pf k (i+1)
        (transcriptR33 pr stored H pub pf (i+1)))).2) = _
    rw [ih]
    simp [List.range'_succ, Nat.add_comm, Nat.add_left_comm]

/-- Arbitrary-prefix bound: applies equally to malformed rows and fallback. -/
theorem sampler_length (H : Bytes → State) (n : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) :
    (eval H (LiteralByteSampler.samp n P m).toProgram).1.length ≤ rowBudget n := by
  rw [LiteralByteSampler.eval_eq]
  change ((eval (fun a => H a.toBytes) (LiteralTranscript.samp n P m).toProgram).1.map _).length ≤ _
  rw [List.length_map]
  exact OracleDecisionPrereqSampler.sampler_length _ _ _ _

theorem rows_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pf : LiteralByteProtocol.Proof)
    (k i : Nat) (P : LiteralTranscript.Prefix) :
    (eval H (rowsR33 (protocolR33 D E) stored pf k i P)).1.length ≤
      ((List.range' i k).map rowBudget).sum := by
  induction k generalizing i P with
  | zero => simp [rowsR33, eval]
  | succ k ih =>
    simp only [rowsR33, eval_bind, List.length_append]
    have hb := sampler_length H i P ((protocolR33 D E).msg stored pf i P)
    have ht := ih (i+1) (P.ext ((protocolR33 D E).msg stored pf i P) (eval H (LiteralByteSampler.samp i P
      ((protocolR33 D E).msg stored pf i P)).toProgram).2)
    simpa [List.range'_succ, protocolR33] using Nat.add_le_add hb ht

theorem transcript_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    (eval H (rowsR33 (protocolR33 D E) stored pf 40 0 ⟨pub, []⟩)).1.length ≤ 136 := by
  have h := rows_budget D E stored H pf 40 0 ⟨pub, []⟩
  simpa only [← List.range_eq_range', AspisRec40.CallBudget.budget_sum] using h

theorem transcript_statement (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (transcriptR33 pr stored H pub pf n).statement = pub := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem transcript_length (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    (transcriptR33 pr stored H pub pf n).rounds.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [transcriptR33, FS.Prefix.ext] using congrArg Nat.succ ih

theorem transcript_take (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (k i : Nat) :
    (transcriptR33 pr stored H pub pf (i+k)).rounds.take i =
      (transcriptR33 pr stored H pub pf i).rounds := by
  induction k with
  | zero => simp [transcript_length]
  | succ k ih =>
    have hl : i ≤ (transcriptR33 pr stored H pub pf (i+k)).rounds.length := by
      rw [transcript_length]; omega
    change ((transcriptR33 pr stored H pub pf (i+k)).rounds ++ [_]).take i = _
    rw [List.take_append_of_le_length hl]
    exact ih

theorem read33_end (pr : ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    read33 stored (transcriptR33 pr stored H pub pf 40) =
      read33 stored (transcriptR33 pr stored H pub pf 33) := by
  apply read33Bytes_first33
  · simp only [LiteralTranscript.erasePrefix, transcript_statement]
  · simp only [LiteralTranscript.erasePrefix, ← List.map_take]
    rw [show 40 = 33+7 from rfl, transcript_take]
    rw [List.take_of_length_le (by rw [transcript_length])]


/-- Local causal verifier; the terminal decision is unchanged in phase 2a. -/
def verifierR33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    Program Bytes State Bool :=
  bind (rowsR33 (protocolR33 D E) stored pf 40 0 ⟨pub, []⟩) fun P =>
    AspisOneTx.dV_aspis stored (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase (pf 40))

theorem verifier_eval (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    eval H (verifierR33 D E stored pub pf) =
      let P := transcriptR33 (protocolR33 D E) stored H pub pf 40
      let terminal := eval H (AspisOneTx.dV_aspis stored (LiteralTranscript.erasePrefix P)
        (LiteralTranscript.erase (pf 40)))
      ((((List.range 40).map fun j =>
        (eval H (chainR33 (protocolR33 D E) stored H pub pf j).toProgram).1).flatten) ++ terminal.1,
        terminal.2) := by
  have h := rows_eval (protocolR33 D E) stored H pub pf 40 0
  simp only [Nat.zero_add, ← List.range_eq_range'] at h
  change eval H (rowsR33 (protocolR33 D E) stored pf 40 0 ⟨pub, []⟩) = _ at h
  simp only [verifierR33, eval_bind, h]

theorem verifier_ignore33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) :
    verifierR33 D E stored pub pf = verifierR33 D E stored pub pf' := by
  unfold verifierR33
  rw [rows_ignore33 D E stored pf pf' hpf, hpf 40 (by decide)]

theorem fallback_rejects (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof)
    (hf : read33 stored (transcriptR33 (protocolR33 D E) stored H pub pf 33) = none) :
    (eval H (verifierR33 D E stored pub pf)).2 = false := by
  rw [verifier_eval]
  exact read33Bytes_failure_rejects stored _ _ H ((read33_end _ stored H pub pf).trans hf)

/-- Reuses the unchanged terminal decision bound, on the new causal transcript. -/
theorem decision_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    (eval H (AspisOneTx.dV_aspis stored
      (LiteralTranscript.erasePrefix (transcriptR33 (protocolR33 D E) stored H pub pf 40))
      (LiteralTranscript.erase (pf 40)))).1.length ≤ 975 :=
  AspisOneTx.decision_budgetS stored H _ _

/-- The new causal verifier retains the existing 136 + 975 envelope. -/
theorem verifier_budget (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (pf : LiteralByteProtocol.Proof) :
    (eval H (verifierR33 D E stored pub pf)).1.length ≤ 1111 := by
  simp only [verifierR33, eval_bind, List.length_append]
  exact Nat.add_le_add (transcript_budget D E stored H pub pf)
    (AspisOneTx.decision_budgetS stored H _ _)

#print axioms message_off33
#print axioms message_33
#print axioms transcript_first33
#print axioms chain_first33
#print axioms message_ignore33
#print axioms rows_ignore33
#print axioms rows_eval_ignore33
#print axioms rows_eval
#print axioms sampler_length
#print axioms rows_budget
#print axioms transcript_budget
#print axioms transcript_statement
#print axioms transcript_length
#print axioms transcript_take
#print axioms read33_end
#print axioms verifier_eval
#print axioms verifier_ignore33
#print axioms fallback_rejects
#print axioms decision_budget
#print axioms verifier_budget
end AspisR33
end
