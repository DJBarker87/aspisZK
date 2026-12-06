import RplPremB2aCodec

/-! Concrete existing executable semantic-public byte parser. This binds the
requested structural codec to parsePublic; it is not an envelope/account or
Rust parser refinement theorem. -/
noncomputable section
namespace ManySpend.RplPrem.B2a
open ManySpend.RplPrem.Alignment
abbrev ParsedPublic := R0P.Public AspisR1.SemanticPublicWire.M31

def sourceParser {Nullifier : Type} (nulls : ParsedPublic → List Nullifier) :
    PublicParser Pub ParsedPublic Nullifier :=
  byteParser AspisR1.SemanticPublicWire.parsePublic nulls

theorem source_codec {Nullifier : Type} (nulls : ParsedPublic → List Nullifier) :
    ParserByBytes (sourceParser nulls) :=
  codec_byBytes AspisR1.SemanticPublicWire.parsePublic nulls

/-- Actual selected publicStatement construction discharges tag=2. The coarse
Allowed/sourcePublicCheck predicate alone does not check this field. -/
theorem source_public_tag (bytes : List AspisR1.SemanticPublicWire.Byte)
    (pub : ParsedPublic) (hparse : AspisR1.SemanticPublicWire.parsePublic bytes = some pub) :
    (AspisR1.SelectedTranscriptParams.publicStatement bytes pub hparse).tag = 2 :=
  AspisR1.SelectedTranscriptParams.publicStatement_tag bytes pub hparse
end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.source_codec
#print axioms ManySpend.RplPrem.B2a.source_public_tag
