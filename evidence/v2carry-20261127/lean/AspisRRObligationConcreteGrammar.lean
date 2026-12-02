import AspisRRObligationS3Fixed
import AspisRROriginPath

/-! Source byte constructors, not a whole-call scope/exhaustiveness proof.
Parent-layout citation uses c88da9f6fbd; other citations retain client pin ea976ef67b6.
Data arguments are bytes/words, never caller-supplied address builders.
Attaching these arguments to an execution is still required. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- state_only_hiding.rs:175-183, little-endian fixed u64 words. -/
def contextBytes (statementDigest nonce : State) : Bytes :=
  [1] ++ bytes statementDigest ++ bytes nonce ++
    [0x6e, 0xbb, 0x0d, 0xbe, 0x1a, 0xdb, 0x7e, 0xe0] ++
    [0x4e, 0x0b, 0x81, 0x5a, 0xfe, 0x01, 0x60, 0x64]

/-- prover.rs:256. The digest input for H(PB) is PB itself. -/
def statementDigestAddress (x : Public) : Bytes := x.pubBytes

/-- prover.rs:257; state_only_hiding.rs:72,76-77,97,175-183.
The domain is ASCII UNPROVED:R1:P3:PRIVATE-ATTEMPT. -/
def precommitAddress (x : Public) (variant : Fin 256)
    (statementDigest nonce : State) : Bytes :=
  [85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,84,69,45,65,84,84,69,77,80,84] ++
    x.pubBytes ++ [variant] ++ contextBytes statementDigest nonce

/-- The two pre-C1 publicly recomputable digest inputs, prover.rs:256-257.
Their values must be the reached digest and this call's public nonce; the
constructor alone does not prove that provenance. -/
def publicPrefix (x : Public) (variant : Fin 256)
    (statementDigest nonce : State) : List Bytes :=
  [statementDigestAddress x, precommitAddress x variant statementDigest nonce]

/-- state_only_private_merkle.rs:39-46; salt has exactly 32 bytes by type. -/
def saltedLeafAddress (tag : Fin 256) (payload : Bytes) (salt : State) : Bytes :=
  AspisR1.BinMerkle32Leaf.leafInput tag payload (bytes salt)

/-- c88da9f6fbd multiproof.rs:21-24,52-54: one tagged binary-parent input. -/
def nodeAddress (left right : State) : Bytes := [0x12] ++ bytes left ++ [0xFF] ++ bytes right

/-- r1_wire.rs:311-314; no separate semantic pre-absorption before C1. -/
def semanticStartAddress (x : Public) (root : State) : Bytes :=
  AspisR1.RawTranscriptFrameBytes.publicInit x.pubBytes root

/-- r1_wire.rs:159-168,335; the record has tag and LE32 payload length. -/
def semanticAbsorbAddress (state : State) (row : Nat) (tag : Fin 256)
    (payload : Bytes) : Bytes :=
  AspisR1.RawTranscriptFrameBytes.absorb state row
    ([tag] ++ AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload)

/-- transcript.rs:20-21; opening payload framing has no semantic record tag. -/
def openingAbsorbAddress (state : State) (row : Nat) (payload : Bytes) : Bytes :=
  AspisR1.RawTranscriptFrameBytes.absorb state row
    (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.length ++ payload)

/-- r1_wire.rs:336 and transcript.rs:24. -/
def challengeInput (state : State) : Bytes := bytes state ++ [1]

/-- r1_wire.rs:337 and transcript.rs:25. -/
def advanceInput (state : State) : Bytes := bytes state ++ [2]

/-- prover.rs:577-591: tree 0=C1 and tree 1=C2 open at u; tree 2=folded
opens at u/4. U is the scanner output, not an arbitrary opened-address observer.
This is the coordinate schedule; payload/salt/address association is separate. -/
def openingSchedule (U : Finset Nat) : Finset (Fin 3 × Nat) :=
  U.image (fun u => (0, u)) ∪ U.image (fun u => (1, u)) ∪
    U.image (fun u => (2, u / 4))

theorem contextBytes_length (digest nonce : State) :
    (contextBytes digest nonce).length = 81 := by
  simp [contextBytes, bytes_length]

theorem leaf_not_challenge (tag : Fin 256) (payload : Bytes) (salt : State) :
    ¬ challengeAddress (saltedLeafAddress tag payload salt) := by
  rintro ⟨s, equality⟩
  have lengths := congrArg List.length equality
  have leafLength := AspisR1.BinMerkle32Leaf.leaf_input_length tag payload
    (bytes salt) (bytes_length salt)
  change (AspisR1.BinMerkle32Leaf.leafInput tag payload (bytes salt)).length = _ at lengths
  rw [leafLength, List.length_append, bytes_length] at lengths
  simp only [List.length_singleton] at lengths
  omega

theorem openingSchedule_card (U : Finset Nat) :
    (openingSchedule U).card ≤ 3 * U.card := by
  have hu := Finset.card_union_le
    (U.image (fun u => ((0 : Fin 3), u)) ∪ U.image (fun u => ((1 : Fin 3), u)))
    (U.image (fun u => ((2 : Fin 3), u / 4)))
  have hv := Finset.card_union_le
    (U.image (fun u => ((0 : Fin 3), u))) (U.image (fun u => ((1 : Fin 3), u)))
  have h0 := Finset.card_image_le (s := U) (f := fun u => ((0 : Fin 3), u))
  have h1 := Finset.card_image_le (s := U) (f := fun u => ((1 : Fin 3), u))
  have h2 := Finset.card_image_le (s := U) (f := fun u => ((2 : Fin 3), u / 4))
  unfold openingSchedule
  omega

theorem openingSchedule_66 (U : Finset Nat) (scanner_bound : U.card ≤ 22) :
    (openingSchedule U).card ≤ 66 := by
  have bound := openingSchedule_card U
  omega

#print axioms contextBytes_length
#print axioms leaf_not_challenge
#print axioms openingSchedule_card
#print axioms openingSchedule_66
end AspisRR.Fixed
end
