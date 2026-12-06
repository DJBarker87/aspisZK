import AspisRRKS32Separation

set_option autoImplicit false
namespace AspisRR.RoundKS33
open Aeneas Aeneas.Std AspisX1 AspisRefine
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS31 AspisRR.RoundKS32

noncomputable section

theorem array_width (a : Array U8 32#usize) :
    (Array.to_slice a).val.length = 32 := by
  simpa [Array.to_slice] using a.property

theorem operand_cases (slot : Slice U8) («at» : Usize) (sibling : Slice U8)
    (a b : Array U8 32#usize)
    (h : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := «at», «end» := Usize.wrapping_add «at» 32#usize} = .ok (some sibling))
    (T : Table Bytes State) :
    (Array.to_slice a).val.length = 32 ∧ sibling.val.length = 32 ∧
    AspisRows40.FinalStarts.decFinal (flatten (parts (Array.to_slice a) (Array.to_slice b))) T = none ∧
    AspisRows40.FinalStarts.decFinal (flatten (parts (Array.to_slice a) sibling)) T = none ∧
    AspisRows40.FinalStarts.decFinal (flatten (parts sibling (Array.to_slice a))) T = none := by
  have ha := array_width a
  have hs := sibling_width slot «at» sibling h
  exact ⟨ha, hs, parts_separated _ _ ha T, parts_separated _ _ ha T,
    parts_separated _ _ hs T⟩

#print axioms array_width
#print axioms operand_cases
end
end AspisRR.RoundKS33
