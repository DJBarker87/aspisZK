import R1LiteralSemanticCodecBridge

/-! First forward honest-construction/readback slice: row 14, for an arbitrary
low-wide mask sum. This constructs bytes and a literal message; it assumes no
parse/read success, semantic checks, spend validity or acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestReader
open AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open SemanticCoefficientCodec

/-- Row 14's mathematical payload, before serialization. -/
def maskPayload (v : LowWide) : SemanticRecordCodec.RowPayload 14 :=
  ⟨.maskSum v, rfl⟩

def maskBytes (v : LowWide) : SelectedTranscriptParams.Message :=
  ⟨SemanticRecordCodec.encode (maskPayload v), by
    change (RecordFrameCodec.frame 3 (encodeLow v)).length ≤ SelectedTranscriptParams.D
    rw [RecordFrameCodec.frame_length, encodeLow_length]
    decide⟩

def maskMessage (v : LowWide) : LiteralTranscript.Message := .payload (maskBytes v)

theorem mask_parse (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (v : LowWide) :
    LiteralSemanticPrefix.parseMessage eK 14 (maskMessage v) = some (.maskSum v.val) := by
  have hd := SemanticRecordCodec.decode_encode (maskPayload v)
  simp only [LiteralSemanticPrefix.parseMessage, maskMessage, LiteralTranscript.valid]
  change (if _ then _ else _) = _
  rw [ite_eq_left (by decide)]
  change (SemanticRecordCodec.decode 14 (SemanticRecordCodec.encode (maskPayload v))).map _ = _
  rw [hd]
  rfl

/-- Compositional forward step, preserving the actual reader's failure on any
malformed suffix rather than assuming the suffix succeeds. -/
theorem mask_read_cons
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (v : LowWide) (c : AspisWideTower.WideExact) (s : State)
    (rest : List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
    LiteralSemanticPrefix.read eK 14 ((maskMessage v, (.ordinary c, s)) :: rest) =
      (LiteralSemanticPrefix.read eK 15 rest).map (fun out => (.maskSum v.val, c) :: out) := by
  rw [LiteralSemanticPrefix.read]
  simp only [show 14 < 25 by decide, dite_true]
  change (LiteralSemanticPrefix.parseMessage eK 14 (maskMessage v)).bind _ = _
  rw [mask_parse]
  rfl

/-- The constructed message paired with any ordinary challenge is read forward. -/
theorem mask_read (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (v : LowWide) (c : AspisWideTower.WideExact) (s : State) :
    LiteralSemanticPrefix.read eK 14 [(maskMessage v, (.ordinary c, s))] =
      some [(.maskSum v.val, c)] := by
  simp only [LiteralSemanticPrefix.read, show 14 < 25 by decide, dite_true,
    Option.map_some]
  change (LiteralSemanticPrefix.parseMessage eK 14 (maskMessage v)).bind
    (fun parsed => some [(parsed, c)]) = _
  rw [mask_parse]
  rfl

#print axioms mask_read_cons
#print axioms mask_parse
#print axioms mask_read
end AspisRefine.HonestReader
end
