import AspisHonestSpend
import R1SemanticPublicWireRoundTrip
import R1LiteralProtocol

/-! Corrected section-9 public bytes for the constructed spend. This uses the
unchanged PIN2 carrier including pool/domain/destination, not a field-only
public abstraction. No arbitrary decoder is queried on this path. -/
set_option autoImplicit false
namespace AspisRefine.HonestPublic
open AspisR1
open HonestSpend

def common (d : Data) : SemanticPublicWire.Common where
  anchor := (statement d).anchor
  nullifier := (statement d).nullifier
  assetId := d.asset
  change := change d
  nextPairIndex := ⟨0, by omega⟩
  snapshotFrontier := (statement d).snapshotFrontier
  nextRoot := (statement d).nextRoot
  nextFrontier := (statement d).nextFrontier
  pool := d.pool
  deploymentDomain := d.domain
  destination := some d.destination
  fee_amount := 0
  fee_payout_token_account := fun _ => 0
  delivery_digest := fun _ => 0
  anchor_sequence := 0

def wire (d : Data) : SemanticPublicWire.Wire := .withdrawal (common d) 1

theorem toPublic_wire (d : Data) : SemanticPublicWire.toPublic (wire d) = statement d := rfl

def bytes (d : Data) : List SemanticPublicWire.Byte := SemanticPublicWire.encode (wire d)

theorem parse_bytes (d : Data) :
    SemanticPublicWire.parsePublic (bytes d) = some (statement d) := by
  rw [bytes, ← toPublic_wire d]
  exact SemanticPublicWireRoundTrip.parsePublic_encode (wire d)
    (toPublic_wire d ▸ public_canonical d)

theorem bytes_length (d : Data) : (bytes d).length = 1600 := by
  exact SemanticPublicWireRoundTrip.encode_length_canonical (wire d)
    (toPublic_wire d ▸ public_canonical d)

/-- The existing transcript public carrier, including its independently proved
length bound and the model's normal tag. -/
def protocolPublic (d : Data) : LiteralTranscript.Public :=
  SelectedTranscriptParams.publicStatement (bytes d) (statement d) (parse_bytes d)

theorem protocolPublic_bytes (d : Data) : (protocolPublic d).pubBytes = bytes d := rfl

theorem protocolPublic_tag (d : Data) : (protocolPublic d).tag = 2 := rfl

/-- Full milestone 6: public parsing and the actual spend relation. This is
independent of the decoder D used later by the verifier/extractor protocol. -/
theorem honest_public_spend (d : Data) :
    SemanticPublicWire.parsePublic (protocolPublic d).pubBytes = some (statement d) ∧
      SpendRelation.Rspend (statement d) (witness d) :=
  ⟨parse_bytes d, HonestSpend.honest_public_spend d⟩

theorem protocol_relation (d : Data) : LiteralProtocol.relation (protocolPublic d) (witness d) :=
  ⟨statement d, honest_public_spend d⟩

/-- No hypotheses: explicit corrected bytes and positive-value spend witness. -/
theorem explicit_public_spend :
    LiteralProtocol.relation (protocolPublic explicitData) (witness explicitData) :=
  protocol_relation explicitData

#print axioms toPublic_wire
#print axioms parse_bytes
#print axioms bytes_length
#print axioms protocolPublic_bytes
#print axioms protocolPublic_tag
#print axioms honest_public_spend
#print axioms protocol_relation
#print axioms explicit_public_spend
end AspisRefine.HonestPublic
