import R2LCompileBytes
import I3SelectorIterator

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false

/-- Full one-step specification for every iterator index. Exhaustion succeeds;
a noncanonical word returns Err Public with the unchanged partial output;
a canonical word appends four little-endian bytes or panics on Vec overflow. -/
theorem fields_step_spec (s : Slice aspis_core.field.M31) (i : Nat)
    (out : alloc.vec.Vec U8) :
    r0.Public.public_bytes.fields_loop.body { slice := s, i := i } out =
      if h : i < s.val.length then
        if s.val[i] ≥ aspis_core.field.P then
          ok (ControlFlow.done (core.result.Result.Err
            aspis_core.state_only_prefix.r0.Error.Public, out))
        else do
          let out1 ← appendBytes out (wordBytes s.val[i])
          ok (ControlFlow.cont
            (({ slice := s, i := i+1 } : core.slice.iter.Iter aspis_core.field.M31), out1))
      else ok (ControlFlow.done (core.result.Result.Ok (), out)) := by
  unfold r0.Public.public_bytes.fields_loop.body
  by_cases h : i < s.val.length
  · rw [I3.slice_iterator_step s i h]
    simp only [h, ↓reduceDIte, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
    change (if s.val[i] ≥ aspis_core.field.P then
        ok (ControlFlow.done (core.result.Result.Err
          aspis_core.state_only_prefix.r0.Error.Public, out))
      else (do
        let a ← lift (core.num.U32.to_le_bytes s.val[i])
        let sl ← lift (Array.to_slice a)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out sl
        ok (ControlFlow.cont
          (({ slice := s, i := i+1 } : core.slice.iter.Iter aspis_core.field.M31), out1)))) = _
    by_cases hc : s.val[i] ≥ aspis_core.field.P
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte, lift, Aeneas.Std.bind_ok, append_bytes_spec,
        Array.val_to_slice, wordBytes]
  · rw [I3.slice_iterator_done s i (by omega)]
    simp only [h, ↓reduceDIte, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
    rfl

#print axioms fields_step_spec
end PTOP.R2L.Compile
