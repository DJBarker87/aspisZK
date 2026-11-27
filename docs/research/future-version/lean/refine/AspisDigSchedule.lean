import AspisDigFinalRows

/-! An executable final-suffix schedule. All payloads are opaque inputs.
Each step calls the pinned emitted resume and scalar_k, not a model sampler. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- Reassemble a model state from the 32 bytes; this is only a representation map. -/
def stateOfBytes (b : DigestBytes) : State := fun i =>
  byteOf (b.val[i.val]'(by
    have h : b.val.length = 32 := by simpa using b.property
    rw [h]
    exact i.isLt))

theorem state_roundtrip (s : State) : stateOfBytes (bytesOf s) = s := by
  funext i
  simp only [stateOfBytes, bytesOf, Aeneas.Std.Array.from_val, List.getElem_ofFn]
  exact Transcript.byte_roundtrip (s i)

/-- Both the challenge and continuation come from the emitted computation. -/
def observed (H : Oracle) (saved : DigestBytes) (row : U8) (payload : Slice U8) :
    Result LiteralTranscript.Challenge := do
  let v ← resumed H saved row payload
  Result.ok (.ordinary (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact v.1),
    stateOfBytes v.2.state)

theorem observed_model (H : Oracle) (i : Nat) (lo : 33 ≤ i) (hi : i < 40)
    (row : U8) (hr : row.val = i) (P : LiteralTranscript.Prefix)
    (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : m.val = framed payload) :
    observed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P))) row payload =
      .ok (eval H (LiteralByteSampler.samp i P (.payload m)).toProgram).2 := by
  have he := resumed_final_model H i lo hi row hr P payload m hm
  have hmap := congrArg (fun r => do
    let v ← r
    Result.ok (v.1, stateOfBytes v.2)) he
  simpa [observed, bind_tc_eq, bind_assoc, state_roundtrip] using hmap

/-- No resume digest, and the saved state is exactly the model's state32. -/
theorem row33_model (H : Oracle) (P : LiteralTranscript.Prefix)
    (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : m.val = framed payload) :
    observed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P))) 33#u8 payload =
      .ok (eval H (LiteralByteSampler.samp 33 P (.payload m)).toProgram).2 :=
  observed_model H 33 (by omega) (by omega) 33#u8 rfl P payload m hm

/-- The saved model state before row 33 is row 32's continuation, not its
squeezed challenge block and not a new initialization hash. -/
theorem state32_saved (pr : AspisR33.ProtocolR33) (stored : Bytes) (H : Oracle)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 pr stored H pub pf 33)) =
      (eval H (AspisR33.chainR33 pr stored H pub pf 32).toProgram).2.2 := by
  change UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix
    ((AspisR33.transcriptR33 pr stored H pub pf 32).ext _ _)) = _
  rw [LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]
  rfl

/-- Obligation 3 at rowsR33 index 33, on the supplied row-33 bytes.
The message equation is the separate codec interface, not a sampler premise. -/
theorem row33_rowsR33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pf : LiteralByteProtocol.Proof) (H : Oracle)
    (P : LiteralTranscript.Prefix) (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (message : AspisR33.derived33 stored P = .payload m)
    (hm : m.val = framed payload) :
    (do let c ← observed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)))
          33#u8 payload
        Result.ok (P.ext (.payload m) c)) =
      .ok (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf 1 33 P)).2 := by
  rw [row33_model H P payload m hm]
  simp only [bind_tc_eq, bind_ok, AspisR33.rowsR33, AspisR33.message_33, message,
    AspisR33.protocolR33, eval_bind, eval, ite_true]

def rowByte (i : Nat) : U8 := U8.ofNatCore (i % 256) (Nat.mod_lt _ (by decide))

/-- A causal input-byte schedule for the final suffix. The prefix records the
actual emitted challenge and state at every step; the message callback supplies
bytes and is not evaluated by a sampler oracle. -/
def scheduledRows (H : Oracle) (payload : Nat → LiteralTranscript.Prefix → Slice U8)
    (msg : Nat → LiteralTranscript.Prefix → LiteralTranscript.Message) :
    Nat → Nat → LiteralTranscript.Prefix → Result LiteralTranscript.Prefix
  | 0, _, P => .ok P
  | k+1, i, P => do
    let c ← observed H (bytesOf (UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix P)))
      (rowByte i) (payload i P)
    scheduledRows H payload msg k (i+1) (P.ext (msg i P) c)

/-- The actual emitted final suffix equals the existing R33 runner. This
retains every challenge and continuation state, not only the last scalar. -/
theorem scheduledRows_model (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Oracle) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (payload : Nat → LiteralTranscript.Prefix → Slice U8) (k i : Nat) (P : LiteralTranscript.Prefix)
    (lo : 33 ≤ i) (hi : i+k ≤ 40)
    (messages : ∀ j, i ≤ j → j < i+k → ∀ Q : LiteralTranscript.Prefix,
      ∃ m : SelectedTranscriptParams.Message,
        (AspisR33.protocolR33 D E).msg stored pf j Q = .payload m ∧ m.val = framed (payload j Q)) :
    scheduledRows H payload ((AspisR33.protocolR33 D E).msg stored pf) k i P =
      .ok (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored pf k i P)).2 := by
  induction k generalizing i P with
  | zero => rfl
  | succ k ih =>
    obtain ⟨m,hm,hb⟩ := messages i (by omega) (by omega) P
    have hr : (rowByte i).val = i := by
      change i % 256 = i
      exact Nat.mod_eq_of_lt (by omega)
    have ho := observed_model H i lo (by omega) (rowByte i) hr P (payload i P) m hb
    simp only [scheduledRows, ho, bind_tc_eq, bind_ok]
    rw [ih (i+1) _ (by omega) (by omega)
      (fun j hj hjk => messages j (by omega) (by omega))]
    simp only [AspisR33.rowsR33, eval_bind, hm]
    rfl

#print axioms state_roundtrip
#print axioms observed_model
#print axioms row33_model
#print axioms state32_saved
#print axioms row33_rowsR33
#print axioms scheduledRows_model
end AspisRefine.FinalRows
