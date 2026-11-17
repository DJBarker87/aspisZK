import AspisPinnedByteCertificates
import AspisHonestStoredSlices
import AspisParserSemanticFrames

/-! Symbolic concatenation of compact expansions. Only the 16-byte block
layout is used; no concrete recurrence or field equation is normalized. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedCertificates
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortCompactDraft

theorem expand_append (n m : Nat) (a b : Bytes) (ha : a.length = 16*n) :
    expand (n+m) (a++b) = expand n a ++ expand m b := by
  simp only [expand, List.range_add, List.map_append, List.flatten_append,
    List.map_map, Function.comp_def]
  congr 1
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have bound : 16*j+16 ≤ a.length := by have := List.mem_range.mp hj; omega
    rw [HonestStoredSlices.before_suffix a b (16*j) 16 bound]
  · apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    have off : 16*(n+j) = a.length + 16*j := by rw [ha]; omega
    rw [off, slice, ← List.drop_drop, List.drop_left]
    rfl

#print axioms expand_append
end AspisRefine.PinnedCertificates
