import AspisPrivacyCertificate62k1

noncomputable section
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
set_option autoImplicit false

/-- Public payment record. No transcript answers, private keys or failed-attempt
metadata are added to obtain reconstruction. Context is in statement.pubBytes. -/
structure Publication where
  statement : AspisRR.Public
  proofBytes : Bytes
  usedKey : State

/-- Model view of decoded proof bytes. The variant comes from the wire header. -/
structure Decoded where
  proof : PVSim.Causal.Publication
  variant : PVSim.Prelude.Byte

abbrev Decoder := Bytes → Option Decoded

def decodes (decode : Decoder) (p : Publication) (d : Decoded) : Prop :=
  decode p.proofBytes = some d

/-- Pure model projection; an actual serializer/parser round trip remains an
explicit source-refinement obligation, not a field silently storing a proof. -/
def wire (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public)
    (proof : PVSim.Causal.Publication) (nonce : State) : Publication :=
  ⟨x,serialize proof,nonce⟩

theorem wire_fields (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public)
    (proof : PVSim.Causal.Publication) (nonce : State) :
    (wire serialize x proof nonce).statement = x ∧
    (wire serialize x proof nonce).proofBytes = serialize proof ∧
    (wire serialize x proof nonce).usedKey = nonce := ⟨rfl,rfl,rfl⟩

theorem decoded_unique (decode : Decoder) (p : Publication) (a b : Decoded)
    (ha : decodes decode p a) (hb : decodes decode p b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

/-- Exact remaining byte-to-model boundary, separately required for actual
published proofs. No inverse of an unconstrained serializer is inferred. -/
def ParserRoundTrip (decode : Decoder) (serialize : PVSim.Causal.Serializer8)
    (variant : PVSim.Prelude.Byte) : Prop :=
  ∀ proof, decode (serialize proof) = some ⟨proof,variant⟩

theorem wire_decodes (decode : Decoder) (serialize : PVSim.Causal.Serializer8)
    (variant : PVSim.Prelude.Byte) (roundTrip : ParserRoundTrip decode serialize variant)
    (x : AspisRR.Public) (proof : PVSim.Causal.Publication) (nonce : State) :
    decodes decode (wire serialize x proof nonce) ⟨proof,variant⟩ := roundTrip proof

#print axioms wire_fields
#print axioms decoded_unique
#print axioms wire_decodes
end ManySpend2.AspisPublication
