import R1LiteralOpeningStages
import AspisHonestCommittedWords
import AspisHonestSumcheckChecks

/-! Forward literal opening-stage reader construction. Payloads and attached
words are data; no read, check or acceptance field is supplied. All 116 first
circle-row values are retained. Fold algebra and oracle sampling are later. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningReader
open AspisR1
attribute [local instance] Classical.propDecidable

structure Data where
  row25 : CircleRecordCodec.Payload 0
  row26 : CircleRecordCodec.Payload 1
  row27 : OpeningRecordCodec.Payload .gamma
  row28 : OpeningRecordCodec.Payload .kappa
  row29 : OpeningRecordCodec.Payload .first
  row30 : OpeningRecordCodec.Payload .second

def message (p : Data) (v : LiteralTranscript.VWord) (i : Fin 6) : LiteralTranscript.Message :=
  match i.val with
  | 0 => .payload (CircleRecordCodec.message p.row25)
  | 1 => .payload (CircleRecordCodec.message p.row26)
  | 2 => .payload (OpeningRecordCodec.message p.row27)
  | 3 => .payload (OpeningRecordCodec.message p.row28)
  | 4 => .payload (OpeningRecordCodec.message p.row29)
  | _ => .second (OpeningRecordCodec.message p.row30) v

def rows (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (p : Data) (v : LiteralTranscript.VWord) (ch : Fin 6 → LiteralTranscript.Challenge) :=
  rs ++ List.ofFn (fun i => (message p v i, ch i))

theorem valid (p : Data) (v : LiteralTranscript.VWord) (i : Fin 6) :
    LiteralTranscript.valid (25+i.val) (message p v i) := by
  fin_cases i <;> simp [message, LiteralTranscript.valid]

theorem get_rows (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) (i : Fin 6) :
    (rows rs p v ch)[25+i.val]? = some (message p v i, ch i) := by
  unfold rows
  rw [List.getElem?_append_right (by omega)]
  fin_cases i <;> simp [hp]

theorem at25 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 25 (CircleRecordCodec.decode 0) =
      some p.row25 := by
  unfold LiteralOpeningStages.readAt
  have h : (rows rs p v ch)[25]? = some (message p v ⟨0, by omega⟩, ch ⟨0, by omega⟩) :=
    get_rows rs hp p v ch ⟨0, by omega⟩
  have hv : LiteralTranscript.valid 25 (message p v ⟨0, by omega⟩) := valid p v ⟨0, by omega⟩
  rw [h]
  simp only [Option.bind_some]
  rw [ite_eq_left hv]
  change CircleRecordCodec.decode 0 (CircleRecordCodec.encode p.row25) = some p.row25
  exact CircleRecordCodec.decode_encode p.row25

theorem at26 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 26 (CircleRecordCodec.decode 1) =
      some p.row26 := by
  unfold LiteralOpeningStages.readAt
  have h : (rows rs p v ch)[26]? = some (message p v ⟨1, by omega⟩, ch ⟨1, by omega⟩) :=
    get_rows rs hp p v ch ⟨1, by omega⟩
  have hv : LiteralTranscript.valid 26 (message p v ⟨1, by omega⟩) := valid p v ⟨1, by omega⟩
  rw [h]
  simp only [Option.bind_some]
  rw [ite_eq_left hv]
  change CircleRecordCodec.decode 1 (CircleRecordCodec.encode p.row26) = some p.row26
  exact CircleRecordCodec.decode_encode p.row26

theorem at27 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 27 (OpeningRecordCodec.decode .gamma) =
      some p.row27 := by
  unfold LiteralOpeningStages.readAt
  have h : (rows rs p v ch)[27]? = some (message p v ⟨2, by omega⟩, ch ⟨2, by omega⟩) :=
    get_rows rs hp p v ch ⟨2, by omega⟩
  have hv : LiteralTranscript.valid 27 (message p v ⟨2, by omega⟩) := valid p v ⟨2, by omega⟩
  rw [h]
  simp only [Option.bind_some]
  rw [ite_eq_left hv]
  change OpeningRecordCodec.decode .gamma (OpeningRecordCodec.encode p.row27) = some p.row27
  exact OpeningRecordCodec.decode_encode p.row27

theorem at28 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 28 (OpeningRecordCodec.decode .kappa) =
      some p.row28 := by
  unfold LiteralOpeningStages.readAt
  have h : (rows rs p v ch)[28]? = some (message p v ⟨3, by omega⟩, ch ⟨3, by omega⟩) :=
    get_rows rs hp p v ch ⟨3, by omega⟩
  have hv : LiteralTranscript.valid 28 (message p v ⟨3, by omega⟩) := valid p v ⟨3, by omega⟩
  rw [h]
  simp only [Option.bind_some]
  rw [ite_eq_left hv]
  change OpeningRecordCodec.decode .kappa (OpeningRecordCodec.encode p.row28) = some p.row28
  exact OpeningRecordCodec.decode_encode p.row28

theorem at29 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 29 (OpeningRecordCodec.decode .first) =
      some p.row29 := by
  unfold LiteralOpeningStages.readAt
  have h : (rows rs p v ch)[29]? = some (message p v ⟨4, by omega⟩, ch ⟨4, by omega⟩) :=
    get_rows rs hp p v ch ⟨4, by omega⟩
  have hv : LiteralTranscript.valid 29 (message p v ⟨4, by omega⟩) := valid p v ⟨4, by omega⟩
  rw [h]
  simp only [Option.bind_some]
  rw [ite_eq_left hv]
  change OpeningRecordCodec.decode .first (OpeningRecordCodec.encode p.row29) = some p.row29
  exact OpeningRecordCodec.decode_encode p.row29

theorem at30 (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readAt (rows rs p v ch) 30 (OpeningRecordCodec.decode .second) =
      some p.row30 := by
  unfold LiteralOpeningStages.readAt
  have h : (rows rs p v ch)[30]? = some (message p v ⟨5, by omega⟩, ch ⟨5, by omega⟩) :=
    get_rows rs hp p v ch ⟨5, by omega⟩
  have hv : LiteralTranscript.valid 30 (message p v ⟨5, by omega⟩) := valid p v ⟨5, by omega⟩
  rw [h]
  simp only [Option.bind_some]
  rw [ite_eq_left hv]
  change OpeningRecordCodec.decode .second (OpeningRecordCodec.encode p.row30) = some p.row30
  exact OpeningRecordCodec.decode_encode p.row30

theorem readGamma (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readGamma (rows rs p v ch) = some ⟨p.row25, p.row26, p.row27⟩ := by
  unfold LiteralOpeningStages.readGamma
  rw [at25 rs hp, at26 rs hp, at27 rs hp]
  rfl

theorem readKappa (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readKappa (rows rs p v ch) = some ⟨⟨p.row25, p.row26, p.row27⟩, p.row28⟩ := by
  unfold LiteralOpeningStages.readKappa
  rw [readGamma rs hp, at28 rs hp]
  rfl

theorem readFirst (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readFirst (rows rs p v ch) = some ⟨⟨⟨p.row25, p.row26, p.row27⟩, p.row28⟩, p.row29⟩ := by
  unfold LiteralOpeningStages.readFirst
  rw [readKappa rs hp, at29 rs hp]
  rfl

theorem readSecond (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hp : rs.length = 25) (p : Data) (v : LiteralTranscript.VWord)
    (ch : Fin 6 → LiteralTranscript.Challenge) :
    LiteralOpeningStages.readSecond (rows rs p v ch) = some ⟨⟨⟨⟨p.row25, p.row26, p.row27⟩, p.row28⟩, p.row29⟩, p.row30⟩ := by
  unfold LiteralOpeningStages.readSecond
  rw [readFirst rs hp, at30 rs hp]
  rfl

#print axioms valid
#print axioms get_rows
#print axioms at25
#print axioms at26
#print axioms at27
#print axioms at28
#print axioms at29
#print axioms at30
#print axioms readGamma
#print axioms readKappa
#print axioms readFirst
#print axioms readSecond
end AspisRefine.HonestOpeningReader
