import AspisHonestCausalOracle
import AspisHonestStoredProof

/-! Canonical serialization/readback and causal alignment of the six final
certificate rows. The row-33 reader's fallback is retained explicitly; no
successful read or final arithmetic equation is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCertificate
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft HonestCausalSchedule HonestCausalTranscript
attribute [local instance] Classical.propDecidable

abbrev Pair := AspisWideTower.WideExact × AspisWideTower.WideExact

def payload (pairs : Fin 6 → Pair) (i : Fin 6) : Bytes :=
  AspisR33.claimsPayload (pairs i).1 (pairs i).2

def certificate (pairs : Fin 6 → Pair) : Bytes := (List.ofFn (payload pairs)).flatten

theorem certificate_length (pairs : Fin 6 → Pair) : (certificate pairs).length = 384 := by
  simp only [certificate, List.length_flatten, List.map_ofFn, Function.comp_def,
    payload, AspisR33.claimsPayload_length]
  simp

/-- A fixed-width view accepted by the full stored-proof constructor. -/
def fixed (pairs : Fin 6 → Pair) : Fin 384 → Fin 256 := fun i =>
  (certificate pairs)[i.val]'(by rw [certificate_length]; exact i.isLt)

theorem fixed_bytes (pairs : Fin 6 → Pair) : List.ofFn (fixed pairs) = certificate pairs := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, certificate_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, fixed]

theorem read (pairs : Fin 6 → Pair) (front : Bytes) (hf : front.length = 55431) (i : Fin 6) :
    slice (front ++ certificate pairs) (AspisOneTx.certificateStart+64*i.val) 64 = payload pairs i := by
  rw [AspisOneTx.certificateStart_eq, ← hf]
  simp only [slice, ← List.drop_drop, List.drop_left]
  simpa only [List.append_nil, slice, certificate, Nat.mul_comm] using
    HonestStoredSlices.ofFn_chunk (payload pairs) 64
      (fun j => AspisR33.claimsPayload_length ..) i []

def tail (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message)
    (i : Nat) : SelectedTranscriptParams.Message :=
  if h : 34 ≤ i ∧ i < 40 then
    AspisRows40.Protocol.finalMessage (payload pairs ⟨i-34,by omega⟩)
      (AspisR33.claimsPayload_length ..)
  else rest i

theorem tail_decode (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message) (i : Fin 6) :
    AspisOneTx.decodePairS (.payload (tail pairs rest (34+i.val))) = some (pairs i) := by
  have hi := i.isLt
  simp only [tail, dite_eq_left (by omega : 34 ≤ 34+i.val ∧ 34+i.val < 40), Nat.add_sub_cancel_left]
  exact AspisR33.decodePairS_claimsMessage ..

theorem framed_payload (a b : AspisWideTower.WideExact) :
    (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload a b)
      (AspisR33.claimsPayload_length a b)).val = framed (AspisR33.claimsPayload a b) := by
  rw [framed, AspisR33.claimsPayload_length]
  rfl

/-- Actual certificate frames at rows 34--39 of the same forty-row run.
Only the physical prefix length is a premise of this layout helper. -/
theorem aligned (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (front : Bytes) (hf : front.length = 55431) (pub : LiteralTranscript.Public)
    (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) (v : LiteralTranscript.VWord)
    (pairs : Fin 6 → Pair) (rest : Nat → SelectedTranscriptParams.Message) (semantic : List Bytes) :
    let stored := front ++ certificate pairs
    AspisOneTx.AlignedCert ⟨stored,semantic⟩ (LiteralTranscript.erasePrefix
      (transcript D E stored pub p root c1 c2 v (tail pairs rest) 40)) := by
  dsimp only
  intro b hb
  let i : Fin 6 := ⟨b,hb⟩
  have he := entry D E (front ++ certificate pairs) pub p root c1 c2 v (tail pairs rest)
    40 (34+b) (by omega) (by omega)
  rw [message,AspisR33.message_off33 D E _ _ (34+b) _ (by omega)] at he
  simp only [proof, dite_eq_right (by omega : ¬ (34+b < 25)),
    ite_eq_right (by omega : 34+b ≠ 30)] at he
  refine ⟨tail pairs rest (34+b),challenge pub (34+b),?_,?_⟩
  · simp only [LiteralTranscript.erasePrefix,List.getElem?_map,he,Option.map_some,LiteralTranscript.erase]
  · rw [read pairs front hf i]
    simp only [tail,dite_eq_left (by omega : 34 ≤ 34+b ∧ 34+b < 40),Nat.add_sub_cancel_left]
    exact framed_payload ..

/-- Row 33 is always a canonical pair. Reader failure gives the actual zero
fallback; it is not disguised as successful readback. -/
theorem derived_decode (stored : Bytes) (P : LiteralTranscript.Prefix) :
    AspisOneTx.decodePairS (AspisR33.derived33 stored P) =
      some ((AspisR33.read33 stored P).getD (0,0)) := by
  unfold AspisR33.derived33
  cases h : AspisR33.read33 stored P with
  | none => exact AspisR33.decodePairS_claimsMessage 0 0
  | some pair => exact AspisR33.decodePairS_claimsMessage pair.1 pair.2

#print axioms certificate_length
#print axioms fixed_bytes
#print axioms read
#print axioms tail_decode
#print axioms framed_payload
#print axioms aligned
#print axioms derived_decode
end AspisRefine.HonestCertificate
