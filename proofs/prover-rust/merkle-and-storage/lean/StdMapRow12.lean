import StorageAttachment
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

/-- `pair_forest_copy_builder.digest` is an explicit 8-element array literal;
its values equal the input array elementwise with no external `Array.map` axiom. -/
theorem digest_identity (input : Aeneas.Std.Array U32 8#usize)
    (output : Aeneas.Std.Array aspis_core.field.M31 8#usize)
    (h : digest input = ok output) : output.val = input.val := by
  unfold digest at h
  obtain ⟨i0, h0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i1, h1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i2, h2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i3, h3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i4, h4, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i5, h5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i6, h6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i7, h7, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  have r0 := index_read input 0#usize i0 h0
  have r1 := index_read input 1#usize i1 h1
  have r2 := index_read input 2#usize i2 h2
  have r3 := index_read input 3#usize i3 h3
  have r4 := index_read input 4#usize i4 h4
  have r5 := index_read input 5#usize i5 h5
  have r6 := index_read input 6#usize i6 h6
  have r7 := index_read input 7#usize i7 h7
  have hlen : input.val.length = 8 := by simp
  apply List.ext_getElem (by simp [Array.make, hlen])
  intro k hk1 hk2
  have hk : k < 8 := by omega
  match k, hk with
  | 0, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 0 (by rw [hlen]; decide)] using r0
  | 1, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 1 (by rw [hlen]; decide)] using r1
  | 2, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 2 (by rw [hlen]; decide)] using r2
  | 3, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 3 (by rw [hlen]; decide)] using r3
  | 4, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 4 (by rw [hlen]; decide)] using r4
  | 5, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 5 (by rw [hlen]; decide)] using r5
  | 6, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 6 (by rw [hlen]; decide)] using r6
  | 7, _ => simpa [Array.make, Array.getElem!_Nat_eq, getElem!_pos input.val 7 (by rw [hlen]; decide)] using r7

#print axioms digest_identity
end I2
