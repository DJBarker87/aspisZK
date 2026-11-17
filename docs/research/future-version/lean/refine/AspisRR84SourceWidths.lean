import AspisRR83FrameOverlap

/-! Source-width byte grammar at client aee17fea8c4. This is an authored model
interface, not a proof that the client emits its classified Program. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round84
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

def treeTag : Tree → Fin 256
  | .C1 => 0x71 | .C2 => 0xf1 | .folded => 0x72

def valueWidth : Tree → Nat
  | .C1 => 480 | .C2 => 128 | .folded => 128

def SourceLeaf (t : Tree) (l : Leaf) : Prop :=
  l.tag = treeTag t ∧ l.payload.length = valueWidth t

/-- Four one-byte discriminants; every other public field is a multiple of
four bytes (including each optional field). No canonicality is inferred. -/
def SourcePublic (x : Public) : Prop :=
  x.pubBytes.length % 4 = 0 ∧
  ((x.pubBytes.head?.getD 0).val = 0 ∨ (x.pubBytes.head?.getD 0).val = 1)

/-- r1_wire.rs:38-48. Widths are payload widths, excluding record framing. -/
def semanticShape (row : Nat) : Option (Fin 256 × Nat) :=
  if row = 0 ∨ row = 1 ∨ (3 ≤ row ∧ row ≤ 13) then some (0,0)
  else if row = 2 then some (1,32)
  else if row = 14 then some (3,32)
  else if 15 ≤ row ∧ row ≤ 24 then some (2,896)
  else if row = 25 then some (4,3712)
  else if row = 26 then some (5,928) else none

/-- prover.rs:446-465, round:82-88, encoded_slice:561-565. -/
def openingWidth (row : Nat) : Option Nat :=
  match row with
  | 27 => some 928 | 28 => some 32 | 29 => some 224
  | 30 => some 256 | 31 => some 2048 | 32 => some 0 | _ => none

def privateTag : Fin 8 → Bytes
  | 0 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,115,101,101,100,58,118,49]
  | 1 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,115,111,117,114,99,101,45,115,101,101,100,58,118,49]
  | 2 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,112,114,105,118,97,116,101,45,97,116,116,101,109,112,116,45,98,105,110,100,105,110,103,58,118,49]
  | 3 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,122,101,114,111,45,102,97,99,116,111,114,45,100,45,115,101,101,100,58,118,49]
  | 4 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,101,120,112,97,110,100,58,118,49]
  | 5 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,111,102,105,108,101,50,49,58,115,111,117,114,99,101,45,101,120,112,97,110,100,58,118,49]
  | 6 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,108,101,97,102,45,115,97,108,116,58,118,49]
  | 7 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,97,116,116,101,109,112,116,45,114,101,115,101,114,118,97,116,105,111,110,58,118,49]

def privateTotal : Fin 8 → Nat
  | 0 => 182 | 1 => 184 | 2 => 280 | 3 => 110
  | 4 => 79 | 5 => 83 | 6 => 138 | 7 => 71

inductive Kind where
  | leaf | node | initial | reseed | semantic | opening
  | squeeze | advance | tagged | publicDigest | binding
  deriving DecidableEq

/-- Exact framing, with deliberate overapproximation of payload contents.
The reservation constructor records the SHA boundary census; inclusion in
an actual shared log remains source conformance. -/
inductive Frame (x : Public) : Kind → Bytes → Prop
  | leaf (t : Tree) (l : Leaf) (width : SourceLeaf t l) : Frame x .leaf l.address
  | node (a b : State) : Frame x .node (Fixed.nodeAddress a b)
  | initial (root : State) (pub : SourcePublic x) :
      Frame x .initial (Fixed.semanticStartAddress x root)
  | reseed (s : State) : Frame x .reseed (RawTranscriptFrameBytes.reseed x.tag s)
  | semantic (s : State) (row n : Nat) (tag : Fin 256) (payload : Bytes)
      (shape : semanticShape row = some (tag,n)) (width : payload.length = n) :
      Frame x .semantic (Fixed.semanticAbsorbAddress s row tag payload)
  | opening (s : State) (row n : Nat) (payload : Bytes)
      (shape : openingWidth row = some n) (width : payload.length = n) :
      Frame x .opening (Fixed.openingAbsorbAddress s row payload)
  | squeeze (s : State) : Frame x .squeeze (Fixed.challengeInput s)
  | advance (s : State) : Frame x .advance (Fixed.advanceInput s)
  | tagged (tag : Fin 8) (tail : Bytes)
      (width : (privateTag tag).length + tail.length = privateTotal tag) :
      Frame x .tagged (privateTag tag ++ tail)
  | publicDigest (pub : SourcePublic x) : Frame x .publicDigest x.pubBytes
  | binding (variant : Fin 256) (digest nonce : State) (pub : SourcePublic x) :
      Frame x .binding (Fixed.precommitAddress x variant digest nonce)

def octet (a : Bytes) (n : Nat) : Nat := ((a.drop n).head?.getD 0).val

/-- A finite discriminant used only to PROVE separation; it is not a
classification premise and contains no address-disjointness assumption. -/
def Signature (k : Kind) (a : Bytes) : Prop :=
  match k with
  | .leaf => octet a 0 = 16 ∧ a.length % 32 = 2
  | .node => octet a 0 = 18 ∧ a.length = 65
  | .initial => octet a 0 = 85 ∧ octet a 13 = 82 ∧ octet a 32 = 84 ∧ 75 ≤ a.length
  | .reseed => octet a 0 = 85 ∧ a.length = 62
  | .semantic => octet a 32 = 0 ∧ a.length % 32 = 7
  | .opening => octet a 32 = 0 ∧ a.length % 32 = 6
  | .squeeze => octet a 32 = 1 ∧ a.length = 33
  | .advance => octet a 32 = 2 ∧ a.length = 33
  | .tagged => octet a 0 = 97 ∧ 2 < octet a 32 ∧ 33 < a.length
  | .publicDigest => (octet a 0 = 0 ∨ octet a 0 = 1) ∧ a.length % 4 = 0
  | .binding => octet a 0 = 85 ∧ octet a 13 = 51 ∧ a.length % 4 = 0

theorem semantic_multiple (row n : Nat) (tag : Fin 256)
    (shape : semanticShape row = some (tag,n)) : n % 32 = 0 := by
  unfold semanticShape at shape
  repeat' first | split at shape
  all_goals simp_all

theorem opening_multiple (row n : Nat) (shape : openingWidth row = some n) :
    n % 32 = 0 := by
  unfold openingWidth at shape
  split at shape <;> simp_all

theorem frame_signature {x : Public} {k : Kind} {a : Bytes}
    (frame : Frame x k a) : Signature k a := by
  cases frame with
  | leaf t l width =>
    rcases width with ⟨tag,len⟩
    cases t <;> simp_all [Signature,octet,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput,valueWidth,bytes_length]
  | node a b => simp [Signature,octet,Fixed.nodeAddress,bytes_length]
  | initial root pub =>
    simp [Signature,octet,Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
      RawTranscriptFrameBytes.semanticDomain,RawTranscriptFrameBytes.lengthBytes,bytes_length]
  | reseed s =>
    simp [Signature,octet,RawTranscriptFrameBytes.reseed,
      RawTranscriptFrameBytes.openingDomain,bytes_length]
  | semantic s row n tag payload shape width =>
    have multiple := semantic_multiple row n tag shape
    simp [Signature,octet,Fixed.semanticAbsorbAddress,RawTranscriptFrameBytes.absorb,
      RawTranscriptFrameBytes.lengthBytes,bytes_length,List.drop_append,width]
    omega
  | opening s row n payload shape width =>
    have multiple := opening_multiple row n shape
    simp [Signature,octet,Fixed.openingAbsorbAddress,RawTranscriptFrameBytes.absorb,
      RawTranscriptFrameBytes.lengthBytes,bytes_length,List.drop_append,width]
    omega
  | squeeze s => simp [Signature,octet,Fixed.challengeInput,bytes_length,List.drop_append]
  | advance s => simp [Signature,octet,Fixed.advanceInput,bytes_length,List.drop_append]
  | tagged tag tail width =>
    fin_cases tag <;> simp_all [Signature,octet,privateTag,privateTotal]
  | publicDigest pub => exact ⟨pub.2,pub.1⟩
  | binding variant digest nonce pub =>
    have len := pub.1
    simp [Signature,octet,Fixed.precommitAddress,Fixed.contextBytes,bytes_length]
    omega

/-- All 55 unordered pairs of distinct read-frame kinds. Same-kind repeats,
including identical private expansion inputs, are intentionally allowed. -/
theorem signatures_separate (k j : Kind) (a : Bytes)
    (hk : Signature k a) (hj : Signature j a) : k = j := by
  cases k <;> cases j <;> simp_all [Signature] <;> omega

theorem frames_separate {x : Public} {k j : Kind} {a b : Bytes}
    (ha : Frame x k a) (hb : Frame x j b) (different : k ≠ j) : a ≠ b := by
  intro eq
  subst b
  exact different (signatures_separate k j a (frame_signature ha) (frame_signature hb))

/-- Round83's five-byte diagnostic is outside ALL production leaf widths. -/
theorem round83_inapplicable (t : Tree) (l : Leaf) (five : l.payload.length = 5) :
    ¬ SourceLeaf t l := by
  cases t <;> simp_all [SourceLeaf,valueWidth]

/-- Distinct source trees cannot share their leaf address, even though C2
and folded have the same value width. The tree tag is not the instance id. -/
theorem tree_tags_separate (t u : Tree) (l q : Leaf)
    (hl : SourceLeaf t l) (hq : SourceLeaf u q) (different : t ≠ u) :
    l.address ≠ q.address := by
  intro eq
  have tag := congrArg (fun a : Bytes => (a.drop 1).head?) eq
  simp [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput] at tag
  rw [hl.1,hq.1] at tag
  cases t <;> cases u <;> simp_all [treeTag]

/-- The eight enumerated private domains also separate from EACH OTHER.
Only the first 37 literal bytes are compared, never the large payload. -/
theorem private_tags_separate (t u : Fin 8) (a b : Bytes) (different : t ≠ u) :
    privateTag t ++ a ≠ privateTag u ++ b := by
  intro eq
  have firstBytes := congrArg (fun bytes : Bytes => bytes.take 37) eq
  fin_cases t <;> fin_cases u <;> simp_all [privateTag]

theorem leaf_source_layout (t : Tree) (l : Leaf) (width : SourceLeaf t l) :
    l.address = [0x10,treeTag t] ++ l.payload ++ bytes l.salt ∧
    l.payload.length = valueWidth t ∧
    l.address.length = 34 + valueWidth t := by
  simp [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,
    width.1,width.2,bytes_length,Nat.add_comm]
  omega

theorem source_leaf_exists (base : Leaf) (t : Tree) : ∃ l, SourceLeaf t l := by
  exact ⟨{ base with tag := treeTag t, payload := List.replicate (valueWidth t) 0 },
    rfl, List.length_replicate⟩

#print axioms tree_tags_separate
#print axioms private_tags_separate
#print axioms leaf_source_layout
#print axioms source_leaf_exists
#print axioms semantic_multiple
#print axioms opening_multiple
#print axioms frame_signature
#print axioms signatures_separate
#print axioms frames_separate
#print axioms round83_inapplicable
end AspisRR.Round84
end
