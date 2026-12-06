import AspisR33Execution

/-! R33 phase 2c, pointwise effective-message transport. Model only: deployed
packed `verify_hooked`, two-fold schedule; `verify_with_certificate` and the
one-fold variant are excluded. `effectiveProof` is a mathematical function of H,
never an executable prover or an input to a probability theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- The actual message at a row, including the internally computed row 33. -/
def effectiveMessage (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (i : Nat) :=
  (pr D).msg stored pf i (transcriptR33 (pr D) stored H pub pf i)

/-- Pointwise mathematical proof; no oracle Program is constructed. -/
def effectiveProof (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) : LiteralByteProtocol.Proof :=
  fun i => if i = 33 then derived33 stored (transcriptR33 (pr D) stored H pub pf 33) else pf i

theorem effectiveProof_off33 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (i : Nat) (hi : i ≠ 33) :
    effectiveProof D stored H pub pf i = pf i := if_neg hi

theorem effectiveMessage_eq (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (i : Nat) :
    effectiveMessage D stored H pub pf i = effectiveProof D stored H pub pf i := by
  by_cases hi : i = 33
  · subst i; simp only [effectiveMessage, effectiveProof, pr, protocolR33, if_true]
  · simp only [effectiveMessage, effectiveProof, pr, protocolR33, if_neg hi]

/-- All rows, no acceptance, validity, decoder, stored-proof or query premise. -/
theorem transcript_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) :
    transcriptR33 (pr D) stored H pub pf n =
      (AspisRows40.Protocol.protocol D).transcript H pub (effectiveProof D stored H pub pf) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (transcriptR33 (pr D) stored H pub pf n).ext
      (effectiveMessage D stored H pub pf n)
      (eval H (LiteralByteSampler.samp n (transcriptR33 (pr D) stored H pub pf n)
        (effectiveMessage D stored H pub pf n)).toProgram).2 = _
    rw [effectiveMessage_eq, ih]
    rfl

theorem chain_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (i : Nat) :
    chainR33 (pr D) stored H pub pf i =
      (AspisRows40.Protocol.protocol D).chain H pub (effectiveProof D stored H pub pf) i := by
  change LiteralByteSampler.samp i (transcriptR33 (pr D) stored H pub pf i)
    (effectiveMessage D stored H pub pf i) = _
  rw [effectiveMessage_eq, transcript_effective]
  rfl

/-- The complete causal row runner has exactly the old pointwise verifier's
trace and prefix. The old decision here is pure and contributes no reads. -/
theorem rows_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (draw : LiteralTranscript.Prefix → LiteralTranscript.Message → Bool) :
    eval H (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) =
      ((eval H (FS2.verifier (AspisRows40.Protocol.protocol D) draw pub
        (effectiveProof D stored H pub pf))).1,
        (AspisRows40.Protocol.protocol D).transcript H pub (effectiveProof D stored H pub pf) 40) := by
  have h := rows_eval (pr D) stored H pub pf 40 0
  simp only [Nat.zero_add, ← List.range_eq_range'] at h
  change eval H (rowsR33 (pr D) stored pf 40 0 ⟨pub, []⟩) = _ at h
  rw [h, FS2.verifier_eval]
  simp only [chain_effective, transcript_effective]
  rfl

/-- Complete pure-terminal evaluation correspondence, still pointwise in H. -/
theorem starts_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool) :
    eval H (Starts.verifier D stored d pub pf) =
      eval H (FS2.verifier (AspisRows40.Protocol.protocol D)
        (RawCutTranscriptRun.decisionOnBytes d) pub (effectiveProof D stored H pub pf)) := by
  rw [Starts.verifier, eval_bind, rows_effective D stored H pub pf
    (RawCutTranscriptRun.decisionOnBytes d), FS2.verifier_eval]
  simp only [eval, List.append_nil]
  rfl

#print axioms effectiveProof_off33
#print axioms effectiveMessage_eq
#print axioms transcript_effective
#print axioms chain_effective
#print axioms rows_effective
#print axioms starts_effective
end AspisR33
end
