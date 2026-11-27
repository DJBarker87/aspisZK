import CompilerRowPoseidonStmtTotal29b
import CompilerRowPoseidonStmtEval29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem permModel_congr29 (s t : Nat → Nat) (h : ∀ j, j < 16 → s j = t j) (j : Nat) (hj : j < 16) :
    permModel29 s j = permModel29 t j := by
  unfold permModel29
  apply iterR_congr29 _ _ _ 18 4 j hj
  intro k hk
  apply iterR_congr29 _ _ _ 4 14 k hk
  intro l hl
  apply iterR_congr29 _ _ _ 0 4 l hl
  intro m hm
  exact extLin_congr25 _ _ h m hm

theorem tweak_val29 : (aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK).val = tweak29 := by
  unfold aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK tweak29
  rfl

theorem tweak_canon29 : tweak29 < pM25 := by unfold tweak29; decide

theorem digest_elems29 : aspis_statement.poseidon2.DIGEST_ELEMS = 8#usize := by
  unfold aspis_statement.poseidon2.DIGEST_ELEMS; rfl

theorem width29 : aspis_statement.poseidon2.POSEIDON2_WIDTH = 16#usize := by
  unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; rfl

theorem setslice_two29 (z : U32) (L R : List U32) (hL : L.length = 8) (hR : R.length = 8) :
    ((List.replicate 16 z).setSlice! 0 L).setSlice! 8 R = L ++ R := by
  simp [List.setSlice!, hL, hR]
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem lane_append_right29 (a b : List Nat) (j : Nat) : lane29 (a ++ b) (a.length + j) = lane29 b j := by
  unfold lane29
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem set_two29 (vl vr : List Nat) (hl : vl.length = 8) (hr : vr.length = 8) (x : Nat) :
    (vl ++ vr).set 15 x = vl ++ vr.take 7 ++ [x] := by
  rw [show (15 : Nat) = vl.length + 7 by omega, List.set_append_right, List.set_eq_take_append_cons_drop,
    List.drop_of_length_le (by omega)]
  simp [List.append_assoc]
  intro h
  omega
  all_goals omega

theorem compress_ok29 (platform : I1.PlatformWord64) (L R : Array U32 8#usize)
    (hR7 : (R[7]!).val < pM25) :
    ∃ D, aspis_statement.poseidon2.merkle_node_compress_v3 L R = ok D ∧
      ∀ j, j < 8 → (D[j]!).val = (parentL29 (valsOf29 L) (valsOf29 R)).getD j 0 ∧ (D[j]!).val < pM25 := by
  unfold aspis_statement.poseidon2.merkle_node_compress_v3
  simp only [lift, bind_ok]
  have h1 := Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 16#usize aspis_core.field.M31.ZERO)
    { «end» := aspis_statement.poseidon2.DIGEST_ELEMS } (by rw [digest_elems29]; decide)
  obtain ⟨⟨s, back⟩, hix1, hs1v, hs1l, hb1⟩ := spec_to_ok29 h1
  rw [hix1, bind_ok]
  show ∃ D, (Std.bind (core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy s L.to_slice)
    fun s2 => _) = ok D ∧ _
  have hc1 : core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy s L.to_slice = ok L.to_slice := by
    unfold core.slice.Slice.copy_from_slice
    have hlen : s.len = L.to_slice.len := by
      apply UScalar.val_eq_imp
      rw [Slice.len_val, Slice.len_val, hs1l, Array.length_to_slice, digest_elems29]
    rw [if_pos hlen]
  rw [hc1, bind_ok]
  have h2 := Array.index_mut_SliceIndexRangeFromUsizeSlice (back L.to_slice)
    { start := aspis_statement.poseidon2.DIGEST_ELEMS } (by rw [digest_elems29]; decide)
  obtain ⟨⟨s3, back1⟩, hix2, hs3v, hs3l, hb2⟩ := spec_to_ok29 h2
  rw [hix2, bind_ok]
  show ∃ D, (Std.bind (core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy s3 R.to_slice)
    fun s5 => _) = ok D ∧ _
  have hc2 : core.slice.Slice.copy_from_slice aspis_core.field.M31.Insts.CoreMarkerCopy s3 R.to_slice = ok R.to_slice := by
    unfold core.slice.Slice.copy_from_slice
    have hlen : s3.len = R.to_slice.len := by
      apply UScalar.val_eq_imp
      rw [Slice.len_val, Slice.len_val, hs3l, Array.length_to_slice, digest_elems29]
      rfl
    rw [if_pos hlen]
  rw [hc2, bind_ok]
  have hw : aspis_statement.poseidon2.POSEIDON2_WIDTH.wrapping_sub 1#usize = 15#usize := by
    rw [width29]
    apply UScalar.val_eq_imp
    rw [wrap_sub_small platform _ _ (by decide)]
    rfl
  rw [hw]
  show ∃ D, (Std.bind ((back1 R.to_slice).index_usize 15#usize) fun m => _) = ok D ∧ _
  obtain ⟨m, hm⟩ := idx_ex29 (back1 R.to_slice) 15#usize (by decide)
  rw [hm, bind_ok]
  obtain ⟨m1, hm1⟩ := add_ex29 m aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
  rw [hm1, bind_ok]
  obtain ⟨state3, hu3⟩ := upd_ex29 (back1 R.to_slice) 15#usize m1 (by decide)
  rw [hu3, bind_ok]
  obtain ⟨state4, hp, hpv⟩ := permute_ok29 platform state3
  rw [hp, bind_ok]
  obtain ⟨m2, hm2⟩ := idx_ex29 state4 0#usize (by decide)
  rw [hm2, bind_ok]
  obtain ⟨m3, hm3⟩ := idx_ex29 state4 1#usize (by decide)
  rw [hm3, bind_ok]
  obtain ⟨m4, hm4⟩ := idx_ex29 state4 2#usize (by decide)
  rw [hm4, bind_ok]
  obtain ⟨m5, hm5⟩ := idx_ex29 state4 3#usize (by decide)
  rw [hm5, bind_ok]
  obtain ⟨m6, hm6⟩ := idx_ex29 state4 4#usize (by decide)
  rw [hm6, bind_ok]
  obtain ⟨m7, hm7⟩ := idx_ex29 state4 5#usize (by decide)
  rw [hm7, bind_ok]
  obtain ⟨m8, hm8⟩ := idx_ex29 state4 6#usize (by decide)
  rw [hm8, bind_ok]
  obtain ⟨m9, hm9⟩ := idx_ex29 state4 7#usize (by decide)
  rw [hm9, bind_ok]
  have hLl : (valsOf29 L).length = 8 := by unfold valsOf29; rw [List.length_map, L.property]; rfl
  have hRl : (valsOf29 R).length = 8 := by unfold valsOf29; rw [List.length_map, R.property]; rfl
  have hst2 : (back1 R.to_slice).val = L.val ++ R.val := by
    rw [hb2, hb1]
    have e1 : (Array.repeat 16#usize aspis_core.field.M31.ZERO).val = List.replicate 16 aspis_core.field.M31.ZERO := rfl
    rw [e1, Array.val_to_slice, Array.val_to_slice]
    simp only [digest_elems29]
    exact setslice_two29 _ _ _ L.property R.property
  have hv2 : valsOf29 (back1 R.to_slice) = valsOf29 L ++ valsOf29 R := by
    unfold valsOf29; rw [hst2, List.map_append]
  have rm : m = (back1 R.to_slice)[15]! := index_read _ _ _ hm
  have hm_val : m.val = (R[7]!).val := by
    rw [rm, ← lane_valsOf29 (back1 R.to_slice) 15 (by decide), hv2,
      show (15 : Nat) = (valsOf29 L).length + 7 by omega, lane_append_right29, lane_valsOf29 R 7 (by decide)]
  have hmc : m.val < pM25 := by rw [hm_val]; exact hR7
  have vm1 := stmt_add_val29 m aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK m1 hmc
    (by rw [tweak_val29]; exact tweak_canon29) hm1
  rw [tweak_val29, hm_val] at vm1
  have hset : state3 = (back1 R.to_slice).set 15#usize m1 := update_return_eq_set _ _ _ _ hu3
  have hv3 : valsOf29 state3 = parentIn29 (valsOf29 L) (valsOf29 R) := by
    unfold valsOf29
    rw [hset]
    have e3 : ((back1 R.to_slice).set 15#usize m1).val = (back1 R.to_slice).val.set 15 m1 := Array.set_val_eq _ _ _
    rw [e3, List.map_set]
    have hv2' : (back1 R.to_slice).val.map (fun x => x.val) = (valsOf29 L ++ valsOf29 R) := hv2
    rw [hv2', set_two29 _ _ hLl hRl]
    unfold parentIn29
    rw [vm1.1, ← lane_valsOf29 R 7 (by decide)]
    rfl
  have hlane3 : ∀ j, j < 16 → st25 state3 j = lane29 (parentIn29 (valsOf29 L) (valsOf29 R)) j := by
    intro j hj
    rw [← hv3]
    exact (lane_valsOf29 state3 j hj).symm
  have rd : ∀ (k : Usize) (x : U32), state4.index_usize k = ok x → x = state4[k.val]! := fun k x h => index_read _ _ _ h
  refine ⟨Array.make 8#usize [m2, m3, m4, m5, m6, m7, m8, m9] (by simp), rfl, ?_⟩
  intro j hj
  have hl8 : ∀ k, k < 8 → (state4[k]!).val = (parentL29 (valsOf29 L) (valsOf29 R)).getD k 0 := by
    intro k hk
    have h1 := (hpv k (by omega)).1
    rw [h1, permModel_congr29 _ _ hlane3 k (by omega), ← lane_perm29 _ k (by omega)]
    unfold parentL29 lane29
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [hk]
  have hc8 : ∀ k, k < 8 → (state4[k]!).val < pM25 := fun k hk => (hpv k (by omega)).2
  have e2 : m2 = state4[0]! := rd _ _ hm2
  have e3 : m3 = state4[1]! := rd _ _ hm3
  have e4 : m4 = state4[2]! := rd _ _ hm4
  have e5 : m5 = state4[3]! := rd _ _ hm5
  have e6 : m6 = state4[4]! := rd _ _ hm6
  have e7 : m7 = state4[5]! := rd _ _ hm7
  have e8 : m8 = state4[6]! := rd _ _ hm8
  have e9 : m9 = state4[7]! := rd _ _ hm9
  have hD : (Array.make 8#usize [m2, m3, m4, m5, m6, m7, m8, m9] (by simp))[j]! = state4[j]! := by
    interval_cases j
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
  rw [hD]
  exact ⟨hl8 j hj, hc8 j hj⟩

#print axioms compress_ok29
end I2
