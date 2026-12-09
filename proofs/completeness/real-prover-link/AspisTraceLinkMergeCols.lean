import AspisTraceLinkBanks

/-! Emitted `aspis_r0_writer_copies.merge_check`, `merge_copy`,
`pair_forest_copy_builder.columns`, `merged_banks`, and `CopyRecords.banks`
composition for the pinned `ProverAspis` extraction. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_statement.pool_v1.pair_forest_copy_builder
open ProverAspis.aspis_r0_writer_copies

private theorem usize_max_ge_16384 : 16384 ≤ UScalar.max .Usize := by
  have h := System.Platform.numBits_eq
  rcases h with h | h <;> simp [UScalar.max, h]

theorem trace_cells_ok : TRACE_CELLS = ok 16384#usize := by
  unfold TRACE_CELLS
  obtain ⟨v, hv, hval⟩ := result_of_spec _ _
    (UScalar.mul_spec (x := 16#usize) (y := 1024#usize) (by have := usize_max_ge_16384; simp only [UScalar.ofNatCore_val_eq]; omega))
  have hveq : v = 16384#usize := by
    apply UScalar.eq_of_val_eq
    simpa using hval
  rw [hv, hveq]

theorem merge_check_loop_spec (stable late : Array U32 16384#usize)
    (hdisj : ∀ k < 16384,
      (isLateRow (k % 1024) = true → stable.val[k]! = 0#u32) ∧
      (isLateRow (k % 1024) = false → late.val[k]! = 0#u32)) :
    ∀ (n : Nat) (i : Usize), i.val + n = 16384 →
      merge_check_loop stable late true i = ok true
  | 0, i, hi => by
      have hi' : i.val = 16384 := by omega
      rw [merge_check_loop, loop]
      have hb : merge_check_loop.body stable late true i = ok (ControlFlow.done true) := by
        unfold merge_check_loop.body
        rw [trace_cells_ok]; simp only [bind_ok]
        have hlt : ¬ i < 16384#usize := by rw [UScalar.lt_equiv]; simp [hi']
        rw [if_neg hlt]
      simp only [hb, bind_ok]
  | n + 1, i, hi => by
      have hi_lt : i.val < 16384 := by omega
      have hb : merge_check_loop.body stable late true i =
          ok (ControlFlow.cont (true, Usize.wrapping_add i 1#usize)) := by
        unfold merge_check_loop.body
        rw [trace_cells_ok]; simp only [bind_ok]
        have hlt : i < 16384#usize := by rw [UScalar.lt_equiv]; simp [hi_lt]
        rw [if_pos hlt]
        obtain ⟨row, hrow, hrowv⟩ := result_of_spec _ _ (UScalar.rem_spec i (y := 1024#usize) (by simp))
        have hrowv' : row.val = i.val % 1024 := by rw [hrowv]; simp
        rw [hrow]; simp only [bind_ok]
        have hok2 :
            (if row >= 544#usize then
              if row < 864#usize then do
                let i2 ← Array.index_usize stable i
                if i2 != 0#u32 then ok false else ok true
              else do
                let i2 ← Array.index_usize late i
                if i2 != 0#u32 then ok false else ok true
            else do
              let i2 ← Array.index_usize late i
              if i2 != 0#u32 then ok false else ok true) = ok true := by
          by_cases h1 : row >= 544#usize
          · rw [if_pos h1]
            have h1' : 544 ≤ i.val % 1024 := by
              have : 544#usize ≤ row := h1
              rw [UScalar.le_equiv] at this; simpa [hrowv'] using this
            by_cases h2 : row < 864#usize
            · rw [if_pos h2]
              have h2' : i.val % 1024 < 864 := by rw [UScalar.lt_equiv] at h2; simpa [hrowv'] using h2
              rw [index_ok_gen stable i (by simpa using hi_lt)]
              have hst : stable.val[i.val]! = 0#u32 := (hdisj i.val hi_lt).1 (by simp [isLateRow, h1', h2'])
              simp [hst]
            · rw [if_neg h2]
              have h2' : ¬ i.val % 1024 < 864 := by rw [UScalar.lt_equiv] at h2; simpa [hrowv'] using h2
              rw [index_ok_gen late i (by simpa using hi_lt)]
              have hlt0 : late.val[i.val]! = 0#u32 := (hdisj i.val hi_lt).2 (by simp [isLateRow, h2'])
              simp [hlt0]
          · rw [if_neg h1]
            have h1' : ¬ 544 ≤ i.val % 1024 := by
              intro hle; apply h1; change 544#usize ≤ row; rw [UScalar.le_equiv]; simpa [hrowv'] using hle
            rw [index_ok_gen late i (by simpa using hi_lt)]
            have hlt0 : late.val[i.val]! = 0#u32 := (hdisj i.val hi_lt).2 (by simp [isLateRow, h1'])
            simp [hlt0]
        rw [hok2]; simp only [lift, bind_ok]
      rw [merge_check_loop, loop]
      simp only [hb, bind_ok]
      have hadd : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [uadd i 1#usize (by simp; omega)]; simp
      exact merge_check_loop_spec stable late hdisj n (Usize.wrapping_add i 1#usize) (by omega)

theorem merge_check_spec (stable late : Array U32 16384#usize)
    (hdisj : ∀ k < 16384,
      (isLateRow (k % 1024) = true → stable.val[k]! = 0#u32) ∧
      (isLateRow (k % 1024) = false → late.val[k]! = 0#u32)) :
    merge_check stable late = ok true :=
  merge_check_loop_spec stable late hdisj 16384 0#usize (by simp)

theorem merge_copy_loop_spec (stable late : Array U32 16384#usize) :
    ∀ (n : Nat) (i : Usize) (out : Array U32 16384#usize), i.val + n = 16384 →
      ∃ out', merge_copy_loop stable late out i = ok out' ∧
        ∀ k < 16384, out'.val[k]! =
          if i.val ≤ k then
            if isLateRow (k % 1024) then late.val[k]! else stable.val[k]!
          else out.val[k]!
  | 0, i, out, hi => by
      have hi' : i.val = 16384 := by omega
      refine ⟨out, ?_, ?_⟩
      · rw [merge_copy_loop, loop]
        have hb : merge_copy_loop.body stable late out i = ok (ControlFlow.done out) := by
          unfold merge_copy_loop.body
          rw [trace_cells_ok]; simp only [bind_ok]
          have hlt : ¬ i < 16384#usize := by rw [UScalar.lt_equiv]; simp [hi']
          rw [if_neg hlt]
        simp only [hb, bind_ok]
      · intro k hk; rw [if_neg (by omega)]
  | n + 1, i, out, hi => by
      have hi_lt : i.val < 16384 := by omega
      let v : U32 := if isLateRow (i.val % 1024) then late.val[i.val]! else stable.val[i.val]!
      have hval :
          (do
            let row ← i % 1024#usize
            if row >= 544#usize then
              if row < 864#usize then Array.index_usize late i
              else Array.index_usize stable i
            else Array.index_usize stable i) = ok v := by
        obtain ⟨row, hrow, hrowv⟩ := result_of_spec _ _ (UScalar.rem_spec i (y := 1024#usize) (by simp))
        have hrowv' : row.val = i.val % 1024 := by rw [hrowv]; simp
        rw [hrow]; simp only [bind_ok]
        by_cases h1 : row >= 544#usize
        · rw [if_pos h1]
          have h1' : 544 ≤ i.val % 1024 := by
            have : 544#usize ≤ row := h1
            rw [UScalar.le_equiv] at this; simpa [hrowv'] using this
          by_cases h2 : row < 864#usize
          · rw [if_pos h2]
            have h2' : i.val % 1024 < 864 := by rw [UScalar.lt_equiv] at h2; simpa [hrowv'] using h2
            rw [index_ok_gen late i (by simpa using hi_lt)]
            simp [v, isLateRow, h1', h2']
          · rw [if_neg h2]
            have h2' : ¬ i.val % 1024 < 864 := by rw [UScalar.lt_equiv] at h2; simpa [hrowv'] using h2
            rw [index_ok_gen stable i (by simpa using hi_lt)]
            simp [v, isLateRow, h2']
        · rw [if_neg h1]
          have h1' : ¬ 544 ≤ i.val % 1024 := by
            intro hle; apply h1; change 544#usize ≤ row; rw [UScalar.le_equiv]; simpa [hrowv'] using hle
          rw [index_ok_gen stable i (by simpa using hi_lt)]
          simp [v, isLateRow, h1']
      have hupd : Array.update out i v = ok (out.set i v) :=
        update_ok out i v (by simpa using hi_lt)
      have hadd : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [uadd i 1#usize (by simp; omega)]; simp
      obtain ⟨out', hout', hspec⟩ := merge_copy_loop_spec stable late n
        (Usize.wrapping_add i 1#usize) (out.set i v) (by omega)
      refine ⟨out', ?_, ?_⟩
      · rw [merge_copy_loop, loop]
        have hb : merge_copy_loop.body stable late out i =
            ok (ControlFlow.cont (out.set i v, Usize.wrapping_add i 1#usize)) := by
          unfold merge_copy_loop.body
          simp only [trace_cells_ok, bind_ok]
          have hlt : i < 16384#usize := by rw [UScalar.lt_equiv]; simp [hi_lt]
          rw [if_pos hlt]
          obtain ⟨row, hrow, hrowv⟩ := result_of_spec _ _ (UScalar.rem_spec i (y := 1024#usize) (by simp))
          rw [hrow]; simp only [bind_ok]
          have hi2 :
              (if row >= 544#usize then
                if row < 864#usize then Array.index_usize late i
                else Array.index_usize stable i
              else Array.index_usize stable i) = ok v := by
            simpa [hrow, bind_ok] using hval
          rw [hi2]; simp only [bind_ok, hupd, lift]
        simp only [hb, bind_ok]
        exact hout'
      · intro k hk
        rw [hspec k hk, hadd]
        by_cases hki : i.val + 1 ≤ k
        · have hle : i.val ≤ k := by omega
          simp [hki, hle]
        · rw [if_neg hki]
          have hset : (out.set i v).val[k]! = if k = i.val then v else out.val[k]! := by
            rw [Array.set_val_eq]
            exact getElem!_set_list out.val i.val k v (by rw [out.property]; simpa using hi_lt)
          rw [hset]
          by_cases hkeq : k = i.val
          · subst hkeq
            simp [v]
          · have hlt' : ¬ i.val ≤ k := by omega
            simp [hkeq, hlt']

theorem merge_copy_spec (stable late : Array U32 16384#usize) :
    ∃ out, merge_copy stable late = ok out ∧
      ∀ k < 16384, out.val[k]! = if isLateRow (k % 1024) then late.val[k]! else stable.val[k]! := by
  unfold merge_copy
  obtain ⟨out, hout, hspec⟩ := merge_copy_loop_spec stable late 16384 0#usize (Array.repeat 16384#usize 0#u32) (by simp)
  exact ⟨out, hout, fun k hk => by simpa using hspec k hk⟩

private local instance : Inhabited ProverAspis.aspis_core.field.M31 := ⟨(0#u32 : U32)⟩

private theorem vec_push_ok_gen {α : Type} (v : alloc.vec.Vec α) (x : α)
    (hlen : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  obtain ⟨v', hv', hval⟩ := result_of_spec _ _ (alloc.vec.Vec.push_spec v x hlen)
  exact ⟨v', hv', hval⟩

theorem columns_loop_spec (slice : Slice U32) (hsl : slice.val.length = 1024) :
    ∀ (n : Nat) (r : Usize) (col : alloc.vec.Vec ProverAspis.aspis_core.field.M31),
      r.val + n = 1024 → col.val.length = r.val →
      (∀ k < r.val, col.val[k]! = slice.val[k]!) →
      ∃ col',
        columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop slice col r = ok col' ∧
        col'.val.length = 1024 ∧
        ∀ k < 1024, col'.val[k]! = slice.val[k]!
  | 0, r, col, hr, hlen, hcol => by
      have hr' : r.val = 1024 := by omega
      refine ⟨col, ?_, by omega, fun k hk => hcol k (by omega)⟩
      rw [columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop, loop]
      have hlt : ¬ r < Slice.len slice := by
        rw [UScalar.lt_equiv]; simp [Slice.len, hsl, hr']
      simp [columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body, hlt]
  | n + 1, r, col, hr, hlen, hcol => by
      have hr_lt : r.val < 1024 := by omega
      have hidx : Slice.index_usize slice r = ok (slice.val[r.val]!) := by
        obtain ⟨v, hv, hvv⟩ := result_of_spec _ _ (Slice.index_usize_spec slice r (by simpa [Slice.length, hsl] using hr_lt))
        rw [hv, hvv]; simp [getElem!_pos, hsl, hr_lt]
      have hmax : col.val.length < Usize.max := by
        have := slice.property; omega
      obtain ⟨col1, hpush, hcol1⟩ := vec_push_ok_gen col (slice.val[r.val]!) hmax
      have hadd : (Usize.wrapping_add r 1#usize).val = r.val + 1 := by
        rw [uadd r 1#usize (by simp; omega)]; simp
      obtain ⟨col', hloop', hlen', hspec'⟩ := columns_loop_spec slice hsl n
        (Usize.wrapping_add r 1#usize) col1
        (by omega) (by rw [hcol1]; simp [hlen, hadd])
        (by
          intro k hk
          rw [hadd] at hk
          rw [hcol1]
          have hlt_app : k < (col.val ++ [slice.val[r.val]!]).length := by simp [hlen]; omega
          rw [getElem!_pos (col.val ++ [slice.val[r.val]!]) k hlt_app]
          by_cases hkr : k < r.val
          · rw [List.getElem_append_left (by omega)]
            have hcolk := hcol k hkr
            rwa [getElem!_pos col.val k (by omega)] at hcolk
          · have hkeq : k = r.val := by omega
            subst hkeq
            rw [List.getElem_append_right (by omega)]
            simp [hlen])
      refine ⟨col', ?_, hlen', hspec'⟩
      rw [columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop, loop]
      have hb : columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body slice col r =
          ok (ControlFlow.cont (col1, Usize.wrapping_add r 1#usize)) := by
        unfold columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body
        have hlt : r < Slice.len slice := by
          rw [UScalar.lt_equiv]; simp [Slice.len, hsl, hr_lt]
        rw [if_pos hlt, hidx]; simp only [bind_ok]
        rw [hpush]; simp only [bind_ok, lift]
      simp only [hb, bind_ok]
      exact hloop'

theorem columns_call_mut_spec (flat : Array U32 16384#usize) (c : Usize) (hc : c.val < 16) :
    ∃ col : alloc.vec.Vec ProverAspis.aspis_core.field.M31,
      columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut flat c = ok (col, flat) ∧
      col.val.length = 1024 ∧
      ∀ r < 1024, col.val[r]! = flat.val[c.val * 1024 + r]! := by
  unfold columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut
  simp only [lift, bind_ok]
  have hi : (Usize.wrapping_mul c 1024#usize).val = c.val * 1024 := by
    rw [umul c 1024#usize (by simp; omega)]; simp
  have hi1 : (Usize.wrapping_add c 1#usize).val = c.val + 1 := by
    rw [uadd c 1#usize (by simp; omega)]; simp
  have hi2 : (Usize.wrapping_mul (Usize.wrapping_add c 1#usize) 1024#usize).val = (c.val + 1) * 1024 := by
    rw [umul (Usize.wrapping_add c 1#usize) 1024#usize (by rw [hi1]; simp; omega), hi1]; simp
  have hsl_ok :
      ∃ sl : Slice U32,
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice U32)) flat
          { start := Usize.wrapping_mul c 1024#usize,
            «end» := Usize.wrapping_mul (Usize.wrapping_add c 1#usize) 1024#usize } = ok sl ∧
        sl.val = flat.val.slice (c.val * 1024) ((c.val + 1) * 1024) := by
    refine ⟨Slice.from (flat.to_slice.val.slice (c.val * 1024) ((c.val + 1) * 1024)) (by
      have := List.slice_length_le (c.val * 1024) ((c.val + 1) * 1024) flat.to_slice.val
      have := flat.to_slice.property
      omega), ?_, by simp [Array.to_slice]⟩
    simp [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.index, Array.to_slice, Slice.subslice,
      hi, hi2]
    omega
  obtain ⟨sl, hsl_ok', hsl_eq⟩ := hsl_ok
  have hsl_len : sl.val.length = 1024 := by
    rw [hsl_eq, List.slice_length]; simp; omega
  rw [hsl_ok']; simp only [bind_ok]
  obtain ⟨col, hcol, hlen, hspec⟩ := columns_loop_spec sl hsl_len 1024 0#usize
    (alloc.vec.Vec.with_capacity ProverAspis.aspis_core.field.M31 (Slice.len sl))
    (by simp) (by simp [alloc.vec.Vec.with_capacity]) (by intro k hk; simp at hk)
  refine ⟨col, ?_, hlen, ?_⟩
  · rw [hcol]; simp only [bind_ok]
  · intro r hr
    rw [hspec r hr, hsl_eq]
    have h1 : r < (flat.val.slice (c.val * 1024) ((c.val + 1) * 1024)).length := by
      rw [List.slice_length]; simp; omega
    have h2 : c.val * 1024 + r < flat.val.length := by simp; omega
    rw [getElem!_pos (flat.val.slice (c.val * 1024) ((c.val + 1) * 1024)) r h1,
        getElem!_pos flat.val (c.val * 1024 + r) h2]
    simp [List.slice, List.getElem_take, List.getElem_drop]

theorem columns_spec (flat : Array U32 16384#usize) :
    ∃ cols : Array (alloc.vec.Vec ProverAspis.aspis_core.field.M31) 16#usize,
      columns flat = ok cols ∧
      ∀ c < 16, (cols.val[c]!).val.length = 1024 ∧
        ∀ r < 1024, (cols.val[c]!).val[r]! = flat.val[c * 1024 + r]! := by
  unfold columns
  have h := core.array.from_fn.spec_stateless 16#usize
    columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 flat
    (post := fun j v =>
      v.1.val.length = 1024 ∧
      (∀ r < 1024, v.1.val[r]! = flat.val[j * 1024 + r]!) ∧
      v.2 = flat)
    (by
      intro i hi
      have hc : i.val < 16 := by simpa using hi
      obtain ⟨col, hcm, hlen, hspec⟩ := columns_call_mut_spec flat i hc
      change WP.spec (columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut flat i) _
      rw [hcm]
      exact (WP.spec_ok _).mpr ⟨hlen, hspec, rfl⟩)
    (by intro i v hv; exact hv.2.2)
  obtain ⟨cols, hcols, hpost⟩ := result_of_spec _ _ h
  refine ⟨cols, hcols, fun c hc => ?_⟩
  have hpc := hpost c (by simpa using hc)
  have hlt : c < cols.val.length := by simp [hc]
  rw [getElem!_pos cols.val c hlt]
  exact ⟨hpc.1, hpc.2.1⟩

theorem merged_banks_of_parts (w : RW) (p : RP) (pt : Parts)
    (hparts : parts w p = ok pt) (hpt : pt.blocks.val.length = 57) :
    ∃ stable late merged,
      merged_banks w p = ok (true, stable, late, merged) ∧
      (∀ k < 16384,
        stable.val[k]! = (if isLateRow (k % 1024) then 0#u32 else copyCellSpec pt (k / 1024) (k % 1024)) ∧
        late.val[k]! = (if isLateRow (k % 1024) then copyCellSpec pt (k / 1024) (k % 1024) else 0#u32) ∧
        merged.val[k]! = copyCellSpec pt (k / 1024) (k % 1024)) := by
  unfold merged_banks
  obtain ⟨stable, late, hloop, hcells⟩ := merged_banks_loop_zero pt hpt
  have hcells_k : ∀ k < 16384,
      stable.val[k]! = (if isLateRow (k % 1024) then 0#u32 else copyCellSpec pt (k / 1024) (k % 1024)) ∧
      late.val[k]! = (if isLateRow (k % 1024) then copyCellSpec pt (k / 1024) (k % 1024) else 0#u32) := by
    intro k hk
    have h := hcells (k / 1024) (by omega) (k % 1024) (by omega)
    rwa [show k / 1024 * 1024 + k % 1024 = k by omega] at h
  have hmc : merge_check stable late = ok true := by
    apply merge_check_spec
    intro k hk
    obtain ⟨hst, hlt⟩ := hcells_k k hk
    exact ⟨fun h => by rw [hst, h]; rfl, fun h => by rw [hlt, h]; rfl⟩
  obtain ⟨merged, hmg, hmgspec⟩ := merge_copy_spec stable late
  refine ⟨stable, late, merged, ?_, fun k hk => ?_⟩
  · rw [hparts]; simp only [bind_ok, trace_cells_ok]
    rw [hloop]; simp [hmc, hmg]
  · obtain ⟨hst, hlt⟩ := hcells_k k hk
    refine ⟨hst, hlt, ?_⟩
    rw [hmgspec k hk, hst, hlt]
    cases isLateRow (k % 1024) <;> rfl

theorem copy_records_banks_of_parts (cr : CopyRecords) (pt : Parts)
    (hparts : parts cr.w cr.p = ok pt) (hpt : pt.blocks.val.length = 57) :
    ∃ cb : CopyBanks,
      CopyRecords.banks cr = ok (some cb) ∧
      ∀ c < 16,
        (cb.stable.val[c]!).val.length = 1024 ∧
        (cb.late.val[c]!).val.length = 1024 ∧
        (cb.merged.val[c]!).val.length = 1024 ∧
        ∀ r < 1024,
          (cb.stable.val[c]!).val[r]! = (if isLateRow r then 0#u32 else copyCellSpec pt c r) ∧
          (cb.late.val[c]!).val[r]! = (if isLateRow r then copyCellSpec pt c r else 0#u32) ∧
          (cb.merged.val[c]!).val[r]! = copyCellSpec pt c r := by
  unfold CopyRecords.banks
  obtain ⟨stable, late, merged, hmb, hcells⟩ := merged_banks_of_parts cr.w cr.p pt hparts hpt
  obtain ⟨cs, hcs, hcsspec⟩ := columns_spec stable
  obtain ⟨cl, hcl, hclspec⟩ := columns_spec late
  obtain ⟨cm, hcm, hcmspec⟩ := columns_spec merged
  refine ⟨{ stable := cs, late := cl, merged := cm }, ?_, fun c hc => ?_⟩
  · rw [hmb]; simp [hcs, hcl, hcm]
  · refine ⟨(hcsspec c hc).1, (hclspec c hc).1, (hcmspec c hc).1, fun r hr => ?_⟩
    have hk : c * 1024 + r < 16384 := by omega
    have hdiv : (c * 1024 + r) / 1024 = c := by omega
    have hmod : (c * 1024 + r) % 1024 = r := by omega
    obtain ⟨hst, hlt, hmg⟩ := hcells (c * 1024 + r) hk
    rw [(hcsspec c hc).2 r hr, (hclspec c hc).2 r hr, (hcmspec c hc).2 r hr, hst, hlt, hmg, hdiv, hmod]
    exact ⟨rfl, rfl, rfl⟩

#print axioms merge_check_spec
#print axioms merge_copy_spec
#print axioms columns_spec
#print axioms merged_banks_of_parts
#print axioms copy_records_banks_of_parts
end AspisRefine.TraceLink
