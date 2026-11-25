import Link37d
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- `active_rows` over a slice of rows reads back exactly the membership of each row number. -/
theorem active_rows_37 (platform : I1.PlatformWord64) (rows : Slice U16) (a : Array Bool 1024#usize)
    (h : active_rows rows = ok a) :
    ∀ r, r < 1024 → a.val[r]? = some (inRows37 rows.val r) := by
  unfold active_rows active_rows_loop at h
  dsimp only at h
  have key := I1.loop_return_invariant
    (fun p => active_rows_loop.body rows p.1 p.2)
    (fun p => p.2.val ≤ rows.val.length ∧
      ∀ k, k < 1024 → p.1.val[k]? = some (inRows37 (rows.val.take p.2.val) k))
    (fun out => ∀ k, k < 1024 → out.val[k]? = some (inRows37 rows.val k))
    (by
      rintro ⟨act, idx⟩ ⟨hle, hact⟩ r hr
      dsimp only at hle hact hr
      unfold active_rows_loop.body at hr
      by_cases hlt : idx < Slice.len rows
      · simp only [hlt, ite_true] at hr
        have hlt' : idx.val < rows.val.length := by
          have := (UScalar.lt_equiv idx (Slice.len rows)).mp hlt
          rw [slice_len_val26] at this; exact this
        obtain ⟨i1, hi1, hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift, bind_ok] at hr
        obtain ⟨a2, ha2, hr⟩ := I1.bind_returns _ _ _ hr
        have e := Result.ok_injective hr
        subst e
        have eq := slice_index_read26 rows idx i1 hi1
        have hc : (core.convert.num.FromUsizeU16.from i1).val = i1.val :=
          core.convert.num.FromUsizeU16.from_val_eq i1
        have hu := array_update_get37 act _ _ _ ha2
        have hw := wrap_succ37 idx (Slice.len rows) ((UScalar.lt_equiv idx (Slice.len rows)).mp hlt)
        refine ⟨by rw [hw]; omega, ?_⟩
        intro k hk
        rw [(hu k).2, hw, inRows_take_succ37 rows.val idx.val hlt' k, hc, ← eq]
        have hkl : k < act.val.length := by rw [act.property]; exact hk
        by_cases hki : k = i1.val
        · rw [if_pos hki, if_pos hkl]
          simp [hki]
        · rw [if_neg hki, hact k hk]
          simp [hki, Ne.symm hki]
      · simp only [hlt, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        intro k hk
        have hge : rows.val.length ≤ idx.val := by
          have := (UScalar.le_equiv (Slice.len rows) idx).mp (not_lt.mp hlt)
          rw [slice_len_val26] at this; exact this
        rw [hact k hk, List.take_of_length_le (by omega)])
    (Array.repeat 1024#usize false, 0#usize) ⟨by simp, ?_⟩ a h
  · intro r hr
    exact key r hr
  · intro k hk
    rw [Array.repeat_val, List.getElem?_replicate]
    have h1024 : (1024#usize).val = 1024 := by simp
    simp [h1024, hk, inRows37]

theorem into_iter_next37 {T : Type} (it : alloc.vec.into_iter.IntoIter T) :
    (it.val = [] ∧ alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it)) ∨
    (∃ x xs nx, it.val = x :: xs ∧ alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, nx) ∧ nx.val = xs) := by
  rcases hv : it.val with _ | ⟨x, xs⟩
  · left
    refine ⟨rfl, ?_⟩
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split <;> simp_all
  · right
    have xb : xs.length ≤ Usize.max := by
      have hb := alloc.vec.Vec.property it
      rw [hv] at hb
      simp only [List.length_cons] at hb
      omega
    refine ⟨x, xs, alloc.vec.Vec.from xs xb, rfl, ?_, ?_⟩
    · unfold alloc.vec.into_iter.IteratorIntoIter.next
      split <;> simp_all
    · simp only [alloc.vec.Vec.from]
      exact Slice.from_val _ _
  all_goals skip

/-- The mask-building loop reads back exactly the membership of each row number. -/
theorem masks_loop_37 (platform : I1.PlatformWord64) (iter0 : alloc.vec.into_iter.IntoIter U16)
    (masks0 out : Array U16 64#usize)
    (hm0 : ∀ r, r < 1024 → maskBitB37 masks0 r = false)
    (h : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop iter0 masks0
      = ok out) :
    ∀ r, r < 1024 → maskBitB37 out r = inRows37 iter0.val r := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop at h
  have key := I1.loop_return_invariant
    (fun p => aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body p.1 p.2)
    (fun p => ∃ done, iter0.val = done ++ p.1.val ∧ ∀ r, r < 1024 → maskBitB37 p.2 r = inRows37 done r)
    (fun out => ∀ r, r < 1024 → maskBitB37 out r = inRows37 iter0.val r)
    (by
      rintro ⟨it, ms⟩ ⟨done, hdone, hbits⟩ r hr
      dsimp only at hdone hbits hr
      unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body at hr
      rcases into_iter_next37 it with ⟨hnil, hnext⟩ | ⟨x, xs, nx, hit, hnext, hnx⟩
      · rw [hnext] at hr
        simp only [bind_tc_eq, bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        intro k hk
        rw [hbits k hk, hdone, hnil]
        simp
      · rw [hnext] at hr
        simp only [bind_tc_eq, bind_ok, lift] at hr
        obtain ⟨i5, hi5, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨a, ha, hr⟩ := I1.bind_returns _ _ _ hr
        have e := Result.ok_injective hr
        subst e
        have hs := shr4_val37 platform (core.convert.num.FromUsizeU16.from x)
        have hfv : (core.convert.num.FromUsizeU16.from x).val = x.val := core.convert.num.FromUsizeU16.from_val_eq x
        have hi5' := I2.index_read ms _ _ hi5
        have hmlen : ms.val.length = 64 := ms.property
        have hbd : (Usize.wrapping_shr (core.convert.num.FromUsizeU16.from x) 4#u32).val < ms.val.length :=
          I2.array_index_bound24 _ _ _ hi5
        have hxv : x.val < 1024 := by rw [hs, hfv] at hbd; omega
        have hu := array_update_get37 ms _ _ _ ha
        have hfromu : (core.convert.num.FromU32U16.from x).val = x.val := core.convert.num.FromU32U16.from_val_eq x
        have hq := shl16_one37 ((core.convert.num.FromU32U16.from x) &&& 15#u32)
        have hq2 := and15_val37 (core.convert.num.FromU32U16.from x)
        refine ⟨done ++ [x], ?_, ?_⟩
        · rw [hdone, hit, hnx]; simp
        · intro k hk
          rw [inRows_snoc37, ← hbits k hk]
          simp only [maskBitB37]
          have hkb : k / 16 < ms.val.length := by omega
          have hkb2 : k / 16 < 64 := by omega
          have hget := (hu (k / 16)).2
          by_cases hkw : k / 16 = x.val / 16
          · rw [if_pos (by rw [hs, hfv]; exact hkw), if_pos hkb] at hget
            have hx := getb37 _ _ (by rw [a.property]; simpa using hkb2) _ hget
            rw [hx]
            rw [or16_val37, Nat.testBit_or, hq, hq2, hfromu, Nat.testBit_two_pow]
            have hi5v : i5 = ms.val[x.val / 16]! := by
              rw [hi5', Array.getElem!_Nat_eq, hs, hfv]
            have hi5k : i5 = ms.val[k / 16]! := by rw [hi5v, hkw]
            rw [hi5k]
            have hiff : (x.val % 16 % 16 = k % 16) ↔ (x.val = k) := by omega
            simp only [hiff]
          · rw [if_neg (by rw [hs, hfv]; exact hkw)] at hget
            have hx := getb37 _ _ (by rw [a.property]; simpa using hkb2) _ (by rw [hget]; exact List.getElem?_eq_getElem hkb)
            rw [hx]
            have : ¬ (x.val = k) := fun h => hkw (by rw [← h])
            simp [this, getElem!_pos ms.val (k / 16) hkb])
    (iter0, masks0) ⟨[], by simp, fun r hr => by simp [hm0 r hr, inRows37]⟩ out h
  exact key

end I3
