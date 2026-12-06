import AspisMerklePaddingWord

/-! The iterator's word predicate is exactly nonzero complete-prefix padding. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
attribute [local instance] Classical.propDecidable

def fullWordsPrefix (xs : List U8) : List U8 := xs.take (xs.length-xs.length%8)

theorem flattened_chunks_zero (chunks : List (Slice U8)) :
    (chunks.map Slice.val).flatten = List.replicate (chunks.map Slice.val).flatten.length 0#u8 ↔
      ∀ chunk ∈ chunks, chunk.val = List.replicate chunk.val.length 0#u8 := by
  constructor
  · intro zero chunk member
    apply List.eq_replicate_length.mpr
    intro b hb
    apply List.eq_replicate_length.mp zero b
    exact List.mem_flatten.mpr ⟨chunk.val,List.mem_map.mpr ⟨chunk,member,rfl⟩,hb⟩
  · intro zero
    apply List.eq_replicate_length.mpr
    intro b hb
    obtain ⟨xs,hxs,hb⟩ := List.mem_flatten.mp hb
    obtain ⟨chunk,hc,rfl⟩ := List.mem_map.mp hxs
    exact List.eq_replicate_length.mp (zero chunk hc) b hb

theorem chunks8_nonzero (source : Slice U8) :
    (chunks8 source).chunks.any nonzeroChunk =
      decide (fullWordsPrefix source.val ≠ List.replicate (fullWordsPrefix source.val).length 0#u8) := by
  have falseIff : (chunks8 source).chunks.any nonzeroChunk = false ↔
      ((chunks8 source).chunks.map Slice.val).flatten =
        List.replicate ((chunks8 source).chunks.map Slice.val).flatten.length 0#u8 := by
    rw [List.any_eq_false, flattened_chunks_zero]
    constructor
    · intro h chunk hc
      have hz : chunk.val = List.replicate 8 0#u8 := by simpa [nonzeroChunk] using h chunk hc
      simpa only [chunks8_lengths source chunk hc] using hz
    · intro h chunk hc
      have hz : chunk.val = List.replicate 8 0#u8 := by
        simpa only [chunks8_lengths source chunk hc] using h chunk hc
      simpa [nonzeroChunk] using hz
  rw [chunks8_flatten] at falseIff
  change (chunks8 source).chunks.any nonzeroChunk = false ↔
    fullWordsPrefix source.val = List.replicate (fullWordsPrefix source.val).length 0#u8 at falseIff
  by_cases zero : fullWordsPrefix source.val = List.replicate (fullWordsPrefix source.val).length 0#u8
  · rw [falseIff.mpr zero]
    exact (decide_eq_false (fun h => h zero)).symm
  · have anyTrue : (chunks8 source).chunks.any nonzeroChunk = true := by
      cases outcome : (chunks8 source).chunks.any nonzeroChunk with
      | false => exact False.elim (zero (falseIff.mp outcome))
      | true => rfl
    rw [anyTrue]
    exact (decide_eq_true zero).symm

#print axioms flattened_chunks_zero
#print axioms chunks8_nonzero
end AspisRefine.Merkle
end
