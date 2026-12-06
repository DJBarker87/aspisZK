import AspisPublicationRecord
import AspisR33Experiment

noncomputable section
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1
set_option autoImplicit false

/-- The missing byte-to-literal-proof parser is exposed as a parameter.
It must cover certificate rows as well as the causal publication prefix. -/
abbrev FullProofParser := Bytes → LiteralByteProtocol.Proof

/-- The full pinned 40-row MODEL verifier, including its Merkle/arithmetic
terminal decision. The stored bytes are exactly the published proof bytes;
public context/tag are in statement. Source refinement of the parsers is owed.
The public upload key is observed but is not an argument of this verifier. -/
def verifier (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (p : Publication) : Program Bytes State Bool :=
  AspisR33.Decision.verifier D p.proofBytes (AspisR33.dV_aspisR33 p.proofBytes)
    p.statement (parse p.proofBytes)

/-- Read program is a function of the record, prior to choosing any oracle.
This is the code-determined binding, not an added replay field. -/
def readProgram (D : LiteralByteProtocol.Decoder) (parse : FullProofParser) :=
  verifier D parse

def verifierReplay (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (H : Bytes → State) (p : Publication) : List (Bytes × State) :=
  (AspisV8R19.MemoizedProgramLaw.eval H (verifier D parse p)).1

def verifierExposedAt (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (H : Bytes → State) (p : Publication) : List Bytes :=
  (verifierReplay D parse H p).map Prod.fst

/-- No prover coins, call ordinal, trace, or serialized transcript-answer
argument enters the complete verifier's read program. -/
theorem readProgram_record (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (p q : Publication) (statement : p.statement = q.statement)
    (proof : p.proofBytes = q.proofBytes) : readProgram D parse p = readProgram D parse q := by
  simp only [readProgram,verifier,statement,proof]

/-- The Rust core verifier signature likewise has no nonce/account argument.
The extra nonce-derived head replay therefore needs a separate exposure join;
publication of a key does not make these two head reads core-verifier reads. -/
theorem verifier_key_inert (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (p : Publication) (nonce : State) :
    verifier D parse {p with usedKey := nonce} = verifier D parse p := rfl

/-- Reuse the named full-model budget, not a fresh copied layout constant. -/
theorem verifier_budget (D : LiteralByteProtocol.Decoder) (parse : FullProofParser)
    (H : Bytes → State) (p : Publication) :
    (verifierReplay D parse H p).length ≤ 1111 :=
  AspisR33.verifier_issued D p.proofBytes H p.statement (parse p.proofBytes)

#print axioms readProgram_record
#print axioms verifier_key_inert
#print axioms verifier_budget
end ManySpend2.AspisPublication
