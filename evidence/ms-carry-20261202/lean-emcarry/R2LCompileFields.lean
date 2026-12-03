import R2LCompileFieldsStep

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false

/-- Ordered serializer of a list of field words. It stops at the first
noncanonical word, retains the output prefix, and preserves Vec overflow. -/
def fieldsRun : List aspis_core.field.M31 → alloc.vec.Vec U8 →
    Result ((core.result.Result Unit aspis_core.state_only_prefix.r0.Error) ×
      alloc.vec.Vec U8)
  | [], out => ok (core.result.Result.Ok (), out)
  | value :: rest, out =>
    if value ≥ aspis_core.field.P then
      ok (core.result.Result.Err aspis_core.state_only_prefix.r0.Error.Public, out)
    else do
      let out1 ← appendBytes out (wordBytes value)
      fieldsRun rest out1

/-- Exact emitted loop equation for arbitrary iterator positions, including
positions beyond the end. The only Aeneas failure is the checked Vec panic;
all field errors retain the prefix accumulated before the first bad word. -/
theorem fields_loop_spec (s : Slice aspis_core.field.M31) (i : Nat)
    (out : alloc.vec.Vec U8) :
    r0.Public.public_bytes.fields_loop { slice := s, i := i } out =
      fieldsRun (s.val.drop i) out := by
  rw [r0.Public.public_bytes.fields_loop, loop]
  simp only [fields_step_spec]
  by_cases hi : i < s.val.length
  · simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hi]
    rw [fieldsRun]
    by_cases hc : s.val[i] ≥ aspis_core.field.P
    · simp only [hc, ↓reduceIte, Aeneas.Std.bind_ok]
    · simp only [hc, ↓reduceIte]
      unfold appendBytes
      split
      · simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
        exact fields_loop_spec s (i+1) _
      · simp only [Aeneas.Std.bind_fail, Aeneas.Std.bind_tc_fail]
  · simp only [hi, ↓reduceDIte, Aeneas.Std.bind_ok,
      List.drop_eq_nil_of_le (show s.val.length ≤ i by omega), fieldsRun]
termination_by s.val.length - i
 decreasing_by omega

/-- The wrapper starts at index zero and has exactly fieldsRun's result. -/
theorem fields_spec (out : alloc.vec.Vec U8) (s : Slice aspis_core.field.M31) :
    r0.Public.public_bytes.fields out s = fieldsRun s.val out := by
  unfold r0.Public.public_bytes.fields
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    Aeneas.Std.bind_ok, fields_loop_spec, List.drop_zero]

#print axioms fields_loop_spec
#print axioms fields_spec
end PTOP.R2L.Compile
