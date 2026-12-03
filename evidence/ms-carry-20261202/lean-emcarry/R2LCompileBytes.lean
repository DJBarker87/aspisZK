import CompilerRowCarryBits30

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

/-- A checked append, retaining the translated Vec length-overflow panic. -/
def appendBytes (out : alloc.vec.Vec U8) (bytes : List U8) :
    Result (alloc.vec.Vec U8) :=
  if h : (out.val ++ bytes).length ≤ Usize.max then
    ok (alloc.vec.Vec.from (out.val ++ bytes) h)
  else fail .panic

/-- Exact library equation, including every overflow outcome. No allocation
success interpretation is inserted here: this is the selected library body. -/
theorem append_bytes_spec (out : alloc.vec.Vec U8) (s : Slice U8) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s =
      appendBytes out s.val := by
  unfold alloc.vec.Vec.extend_from_slice appendBytes
  by_cases h : out.length + s.length ≤ Usize.max
  · obtain ⟨l, hl, hv, _⟩ := I2.spec_to_ok29
      (List.clone_spec (l := s.val) (clone := core.clone.CloneU8.clone)
        (by intro x hx; rfl))
    simp only [h, ↓reduceDIte, hl, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok, List.length_append]
    congr 1
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.from_val, hv]
  · simp only [h, ↓reduceDIte, List.length_append]

/-- The four exact bytes of the emitted U32 conversion, without reducing a
concrete word. -/
def wordBytes (value : aspis_core.field.M31) : List U8 :=
  (core.num.U32.to_le_bytes value).val

theorem word_bytes_length (value : aspis_core.field.M31) :
    (wordBytes value).length = 4 := by
  exact (core.num.U32.to_le_bytes value).property

#print axioms append_bytes_spec
#print axioms word_bytes_length
end PTOP.R2L.Compile
