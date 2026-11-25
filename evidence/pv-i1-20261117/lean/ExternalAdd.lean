import WriterLoops
import WriterScalar
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem ext_add_step_spec (grouped : Array U32 16#usize) (sums : Array U32 4#usize)
    (out : Array U32 16#usize) (i : Usize) (hout : CanonArray out) (hi : i.val < 16) :
    (do
      let x ← Array.index_usize grouped i
      let j ← i % 4#usize
      let y ← Array.index_usize sums j
      let z ← aspis_r0_poseidon_copy.m31_add x y
      Array.update out i z) ⦃ CanonArray ⦄ := by
  apply spec_bind (Array.index_usize_spec grouped i (by simpa using hi))
  intro x _
  apply spec_bind (UScalar.rem_spec i (y := 4#usize) (by simp))
  intro j hj
  have hjb : j.val < 4 := by
    change j.val = i.val % (4#usize).val at hj
    rw [hj]
    exact Nat.mod_lt _ (by simp)
  apply spec_bind (Array.index_usize_spec sums j (by simpa using hjb))
  intro y _
  apply spec_bind (poseidon_add_spec x y)
  intro z hz
  exact canonical_update_spec out hout i (by simpa using hi) z hz

theorem ext_add_spec (platform : PlatformWord64)
    (grouped : Array U32 16#usize) (sums : Array U32 4#usize) :
    aspis_r0_poseidon_copy.ext_add grouped sums ⦃ CanonArray ⦄ := by
  let step := fun (out : Array U32 16#usize) (i : Usize) => do
    let x ← Array.index_usize grouped i
    let j ← i % 4#usize
    let y ← Array.index_usize sums j
    let z ← aspis_r0_poseidon_copy.m31_add x y
    Array.update out i z
  have hs : ∀ out i, CanonArray out → i.val < (16#usize).val → step out i ⦃ CanonArray ⦄ := by
    intro out i hout hi
    exact ext_add_step_spec grouped sums out i hout (by simpa using hi)
  have hc := canonical_array_loop platform (16#usize) (by simp) step hs
    (Array.repeat 16#usize 0#u32) (array_repeat_canonical _ _ (by simp [CanonM]))
    0#usize (by simp)
  simpa only [aspis_r0_poseidon_copy.ext_add, aspis_r0_poseidon_copy.ext_add_loop,
    aspis_r0_poseidon_copy.ext_add_loop.body, step, bind_tc_eq, Std.bind_assoc, lift, bind_ok] using hc

#print axioms ext_add_spec
end I1
