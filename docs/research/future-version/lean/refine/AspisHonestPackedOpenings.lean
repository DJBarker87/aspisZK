import AspisHonestStoredSlices
import R1MixedLeafEncoding
import R1FoldedLeafCodec

/-! Actual packed C1/C2/folded codecs in the stored 832-byte opening.
The payload families are full committed data, independent of query positions. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPackedOpenings
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open MixedLeafEncoding FoldedLeafCodec

variable (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
  (v : Nat → Folded) (s : Nat → Nat → State)

def preimage (kind i : Nat) : Bytes :=
  if kind = 0 then BinMerkle32Leaf.leafInput 0x71 (encodeC1 (c1 i)) (bytes (s 0 i))
  else if kind = 1 then BinMerkle32Leaf.leafInput 0xf1 (encodeC2 (c2 i)) (bytes (s 1 i))
  else BinMerkle32Leaf.leafInput 0x72 (encodeFolded (v i)) (bytes (s 2 i))

def block (pos : Fin 22) : Bytes :=
  encodeC1 (c1 (4*pos.val)) ++ encodeC2 (c2 (4*pos.val)) ++
    bytes (s 0 (4*pos.val)) ++ bytes (s 1 (4*pos.val)) ++
    encodeFolded (v pos.val) ++ bytes (s 2 pos.val)

theorem block_length (pos : Fin 22) : (block c1 c2 v s pos).length = 832 := by
  simp only [block, List.length_append, encodeC1_length, encodeC2_length,
    encodeFolded_length, bytes_length]

theorem block_parts (pos : Fin 22) :
    let b := block c1 c2 v s pos
    b.take 480 = encodeC1 (c1 (4*pos.val)) ∧
    slice b 480 128 = encodeC2 (c2 (4*pos.val)) ∧
    slice b 608 32 = bytes (s 0 (4*pos.val)) ∧
    slice b 640 32 = bytes (s 1 (4*pos.val)) ∧
    slice b 672 128 = encodeFolded (v pos.val) ∧
    slice b 800 32 = bytes (s 2 pos.val) := by
  simp [block, slice, List.append_assoc, List.drop_append, List.take_append,
    encodeC1_length, encodeC2_length, encodeFolded_length, bytes_length]

def region : Bytes := (List.ofFn (block c1 c2 v s)).flatten

theorem region_length : (region c1 c2 v s).length = 22*832 := by
  simp only [region, List.length_flatten, List.map_ofFn, Function.comp_def, block_length]
  simp

theorem opening_read (front extra : Bytes) (hf : front.length = 10055)
    (semantic : List Bytes) (pos : Fin 22) :
    opening ⟨front ++ region c1 c2 v s ++ extra, semantic⟩ pos.val = block c1 c2 v s pos := by
  unfold opening
  have off : 10055 + pos.val*832 = front.length + pos.val*832 := by rw [hf]
  simp only [slice, off, List.append_assoc, ← List.drop_drop, List.drop_left]
  exact HonestStoredSlices.ofFn_chunk (block c1 c2 v s) 832 (block_length c1 c2 v s) pos extra

theorem leaf_read (front extra : Bytes) (hf : front.length = 10055)
    (semantic : List Bytes) (pos : Fin 22) (kind : Fin 3) :
    leaf ⟨front ++ region c1 c2 v s ++ extra, semantic⟩ kind.val pos.val =
      preimage c1 c2 v s kind.val (index HonestMergedOrder.queries kind.val pos.val) := by
  have parts := block_parts c1 c2 v s pos
  unfold leaf
  rw [opening_read c1 c2 v s front extra hf semantic pos,
    HonestMergedOrder.index_read kind.val pos.val pos.isLt]
  fin_cases kind <;> simp_all [preimage]

#print axioms block_length
#print axioms block_parts
#print axioms region_length
#print axioms opening_read
#print axioms leaf_read
end AspisRefine.HonestPackedOpenings
