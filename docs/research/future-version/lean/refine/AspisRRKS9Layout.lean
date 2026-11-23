import AspisRRKS6Node

/-! RR-KS round 9, step 2 (layouts): three candidate 66-byte node inputs, and the proposition
`NodeTagSeparated` about a node-input function.

The decoder `decFinal` decodes only a frame that begins with the byte 85 or has the absorb shape
`RowShape` (`decFinal_shape`, round 5): length at least 34, byte 32 equal to 0, byte 33 in
`161 .. 199`.

* `nodeA t l r = 0x12 || t || l || r` (the layout proposed by the landing lead, tag at byte 1).
* `nodeB t l r = 0x12 || l[0..30] || t || l[31] || r` (the tag at byte 32, the absorb domain offset).
* `nodeC t l r = 0x12 || l || t || r` (the tag at byte 33, the label offset; children contiguous).
* `NodeTagSeparated node`: `decFinal` rejects `node l r` for every `l`, `r` and every table.

`nodeB_separated` (tag `t <> 0`) and `nodeC_separated` (tag outside `161 .. 199`) are proved here from
`decFinal_none`.  `nodeA` is NOT separated, for every tag (module `AspisRRKS9Counter`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS9
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1
open AspisRR.RoundKS5 AspisRR.RoundKS6

abbrev Byte9 := AspisV8R19.DuplexFrames.Byte

theorem bl9 (s : State) : (bytes s).length = 32 := AspisV8R19.SourceDuplexStep.bytes_length s

def nodeA (t : Byte9) (l r : State) : Bytes := [0x12, t] ++ bytes l ++ bytes r
def nodeB (t : Byte9) (l r : State) : Bytes :=
  [0x12] ++ (bytes l).take 31 ++ [t] ++ (bytes l).drop 31 ++ bytes r
def nodeC (t : Byte9) (l r : State) : Bytes := [0x12] ++ bytes l ++ [t] ++ bytes r

/-- The separation proposition about a node-input function. -/
def NodeTagSeparated (node : State → State → Bytes) : Prop :=
  ∀ (l r : State) (T : Table Bytes State), AspisRows40.FinalStarts.decFinal (node l r) T = none

theorem nodeA_length (t : Byte9) (l r : State) : (nodeA t l r).length = 66 := by
  simp [nodeA, bl9]
theorem nodeB_length (t : Byte9) (l r : State) : (nodeB t l r).length = 66 := by
  simp [nodeB, bl9]
theorem nodeC_length (t : Byte9) (l r : State) : (nodeC t l r).length = 66 := by
  simp [nodeC, bl9]

theorem nodeA_first (t : Byte9) (l r : State) : (nodeA t l r).getD 0 0 = 0x12 := by
  simp [nodeA]
theorem nodeB_first (t : Byte9) (l r : State) : (nodeB t l r).getD 0 0 = 0x12 := by
  simp [nodeB]
theorem nodeC_first (t : Byte9) (l r : State) : (nodeC t l r).getD 0 0 = 0x12 := by
  simp [nodeC]

theorem nodeB_byte32 (t : Byte9) (l r : State) : (nodeB t l r).getD 32 1 = t := by
  have e : nodeB t l r = ([0x12] ++ (bytes l).take 31) ++ (t :: ((bytes l).drop 31 ++ bytes r)) := by
    simp [nodeB]
  have h : ([0x12] ++ (bytes l).take 31).length = 32 := by simp [bl9]
  rw [e, getD_append_right' _ _ _ _ (by omega), h]
  simp

theorem nodeC_byte33 (t : Byte9) (l r : State) : (nodeC t l r).getD 33 0 = t := by
  have e : nodeC t l r = ([0x12] ++ bytes l) ++ (t :: bytes r) := by simp [nodeC]
  have h : ([0x12] ++ bytes l).length = 33 := by simp [bl9]
  rw [e, getD_append_right' _ _ _ _ (by omega), h]
  simp

/-- Layout (b): a nonzero tag at byte 32 separates. -/
theorem nodeB_separated (t : Byte9) (ht : t ≠ 0) : NodeTagSeparated (nodeB t) := by
  intro l r T
  apply decFinal_none
  · rw [nodeB_first]; decide
  · intro hs
    have h32 := hs.2.1
    rw [nodeB_byte32] at h32
    exact ht h32

/-- Layout (c): a tag at byte 33 outside the label range `161 .. 199` separates. -/
theorem nodeC_separated (t : Byte9) (ht : t.val < 161 ∨ 199 < t.val) :
    NodeTagSeparated (nodeC t) := by
  intro l r T
  apply decFinal_none
  · rw [nodeC_first]; decide
  · intro hs
    have h1 := hs.2.2.1
    have h2 := hs.2.2.2
    rw [nodeC_byte33] at h1 h2
    omega

/-- The concrete tags. -/
theorem nodeB_ff_separated : NodeTagSeparated (nodeB 0xFF) :=
  nodeB_separated 0xFF (by decide)
theorem nodeC_ff_separated : NodeTagSeparated (nodeC 0xFF) :=
  nodeC_separated 0xFF (by decide)

/-- Widths: the chosen width 66 differs from every listed address width, and from the public
statement widths of the parsed wire (1427, 1455) and the families `112 + P`, `75 + P`. -/
theorem width_not_listed :
    (66 : Nat) ∉ [182, 184, 280, 110, 79, 83, 138, 514, 162, 65, 62, 39, 71, 935, 3751, 967, 966,
      70, 262, 294, 2086, 38, 33, 102] := by decide

theorem width_not_public_family (P : Nat) (hP : P = 1427 ∨ P = 1455) :
    P ≠ 66 ∧ 112 + P ≠ 66 ∧ 75 + P ≠ 66 := by omega

#print axioms nodeA_length
#print axioms nodeB_length
#print axioms nodeC_length
#print axioms nodeB_byte32
#print axioms nodeC_byte33
#print axioms nodeB_separated
#print axioms nodeC_separated
#print axioms nodeB_ff_separated
#print axioms nodeC_ff_separated
#print axioms width_not_listed
#print axioms width_not_public_family
end AspisRR.RoundKS9
end
