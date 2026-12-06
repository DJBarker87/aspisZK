import Pieces
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem canonical_update_spec {n : Usize} (a : Array U32 n) (ha : CanonArray a)
    (i : Usize) (hi : i.val < a.val.length) (x : U32) (hx : CanonM x) :
    Array.update a i x ⦃ CanonArray ⦄ := by
  apply spec_mono (Array.update_spec a i x hi)
  intro a' he
  rw [he]
  exact array_set_canonical a ha i x hx

theorem sbox_step_spec (state c out : Array U32 16#usize) (i : Usize)
    (hout : CanonArray out) (hi : i.val < 16) :
    (do
      let x ← Array.index_usize state i
      let y ← Array.index_usize c i
      let z ← aspis_r0_poseidon_copy.m31_add x y
      let t ← aspis_r0_poseidon_copy.pow5 z
      Array.update out i t) ⦃ CanonArray ⦄ := by
  apply spec_bind (Array.index_usize_spec state i (by simpa using hi))
  intro x _
  apply spec_bind (Array.index_usize_spec c i (by simpa using hi))
  intro y _
  apply spec_bind (poseidon_add_spec x y)
  intro z _
  apply spec_bind (pow5_spec z)
  intro t ht
  exact canonical_update_spec out hout i (by simpa using hi) t ht

theorem sbox_full_spec (platform : PlatformWord64) (state c : Array U32 16#usize) :
    aspis_r0_poseidon_copy.sbox_full state c ⦃ CanonArray ⦄ := by
  let step := fun (out : Array U32 16#usize) (i : Usize) => do
    let x ← Array.index_usize state i
    let y ← Array.index_usize c i
    let z ← aspis_r0_poseidon_copy.m31_add x y
    let t ← aspis_r0_poseidon_copy.pow5 z
    Array.update out i t
  have hs : ∀ out i, CanonArray out → i.val < (16#usize).val → step out i ⦃ CanonArray ⦄ := by
    intro out i hout hi
    exact sbox_step_spec state c out i hout (by simpa using hi)
  have hc := canonical_array_loop platform (16#usize) (by simp) step hs
    (Array.repeat 16#usize 0#u32) (array_repeat_canonical _ _ (by simp [CanonM]))
    0#usize (by simp)
  simpa only [aspis_r0_poseidon_copy.sbox_full, aspis_r0_poseidon_copy.sbox_full_loop,
    aspis_r0_poseidon_copy.sbox_full_loop.body, step, bind_tc_eq, Std.bind_assoc, lift, bind_ok] using hc

#print axioms canonical_update_spec
#print axioms sbox_full_spec
end I1
