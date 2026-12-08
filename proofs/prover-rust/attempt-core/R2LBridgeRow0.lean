import R2LBridgeGuard4
import R2LBridgeRow0Masks
import CompilerRowPadActive26g
import PlatformWord
import RegistryForestSchedule10

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable

local instance : Inhabited aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 :=
  ⟨⟨.OwnerOutput, 0#u16, 0#u16⟩⟩

/-- Totality contract for `core::slice::[u16]::sort_unstable`. -/
def StdSortUnstableU16Total : Prop :=
  ∀ s : Slice U16, ∃ s', core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s'

/-- Totality contract for `alloc::vec::Vec<u16>::dedup`. -/
def StdVecDedupU16Total : Prop :=
  ∀ v : alloc.vec.Vec U16,
    ∃ v', alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v'

/-- Row 0 does not appear as a producer or consumer endpoint in `forestModelRows10`. -/
theorem forestModelRows10_no_row0 :
    ∀ x ∈ I2.forestModelRows10, x.producer_row ≠ 0#u16 ∧ x.consumer_row ≠ 0#u16 := by
  decide

/-- Every element pushed by `pool_v1_pair_forest_copy_active_rows_v1_loop` is an
endpoint of some link in `schedule` (or was already in `rows`). -/
theorem active_rows_loop_elems (platform : I1.PlatformWord64)
    (schedule : alloc.vec.Vec aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (rows rowsF : alloc.vec.Vec U16)
    (h : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop
      schedule rows 0#usize = ok rowsF)
    (hinit : ∀ y ∈ rows.val, ∃ x ∈ schedule.val, y = x.producer_row ∨ y = x.consumer_row) :
    ∀ y ∈ rowsF.val, ∃ x ∈ schedule.val, y = x.producer_row ∨ y = x.consumer_row := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop at h
  exact I1.loop_return_invariant
    (fun p =>
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body
        schedule p.1 p.2)
    (fun p => p.2.val ≤ schedule.val.length ∧
      ∀ y ∈ p.1.val, ∃ x ∈ schedule.val, y = x.producer_row ∨ y = x.consumer_row)
    (fun r => ∀ y ∈ r.val, ∃ x ∈ schedule.val, y = x.producer_row ∨ y = x.consumer_row)
    (by
      rintro ⟨rs, idx⟩ ⟨hle, hinv⟩ r hr
      dsimp only at hle hinv hr
      unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body at hr
      by_cases hlt : idx < alloc.vec.Vec.len schedule
      · have hlt' : idx.val < schedule.val.length := by
          have := (UScalar.lt_equiv idx (alloc.vec.Vec.len schedule)).mp hlt
          rw [I3.vec_len_val26] at this
          exact this
        simp only [hlt, ite_true] at hr
        obtain ⟨p, hp, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨rs1, h1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨rs2, h2, hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift, bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have hpv : p = schedule.val[idx.val]! := I3.vec_index_read26 schedule idx p hp
        have hpmem : p ∈ schedule.val := by
          rw [hpv, getElem!_pos schedule.val idx.val hlt']
          exact List.getElem_mem hlt'
        have h1v : rs1.val = rs.val ++ [p.producer_row] := I3.vec_push_read26 rs _ rs1 h1
        have h2v : rs2.val = rs1.val ++ [p.consumer_row] := I3.vec_push_read26 rs1 _ rs2 h2
        have hidx1 : (Usize.wrapping_add idx 1#usize).val ≤ schedule.val.length := by
          have hadd : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
            rw [Usize.wrapping_add_val_eq]
            have h3 : idx.val < (alloc.vec.Vec.len schedule).val := (UScalar.lt_equiv idx _).mp hlt
            have h4 : (alloc.vec.Vec.len schedule).val < Usize.size := by scalar_tac
            rw [Nat.mod_eq_of_lt (by simp; omega)]; simp
          omega
        refine ⟨hidx1, ?_⟩
        intro y hy
        rw [h2v, h1v] at hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with (hy | rfl) | rfl
        · exact hinv y hy
        · exact ⟨p, hpmem, Or.inl rfl⟩
        · exact ⟨p, hpmem, Or.inr rfl⟩
      · simp only [hlt, ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        exact hinv)
    (rows, 0#usize) ⟨by simp, hinit⟩ rowsF h

/-- Whenever `pool_v1_pair_forest_copy_active_rows_v1` succeeds, `0#u16` is not in the
returned row list. -/
theorem active_rows_v1_no_row0 (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (rows2 : alloc.vec.Vec U16)
    (h : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1 =
      ok (.Ok rows2)) :
    0#u16 ∉ rows2.val := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1 at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    have hv : val.val = I2.forestModelRows10 := by
      have := I3.forest_schedule_on_success26 platform tryReserveContents val hr
      rw [this]
      unfold I2.forestVec10
      exact Slice.from_val _ _
    obtain ⟨rows, hrows, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨⟨s, back⟩, hdm, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨s1, hs1, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨rows3, hd, h⟩ := I1.bind_returns _ _ _ h
    have e3 : rows3 = rows2 := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e3
    have e := Result.ok_injective (by simpa only [lift, bind_ok] using hdm)
    simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at e
    obtain ⟨hs, hb⟩ := e
    obtain ⟨hperm, _⟩ := sortRow s s1 hs1
    have hdd := dedupRow _ _ hd
    have hbv : (back s1).val = s1.val := by rw [← hb]; rfl
    have helem := active_rows_loop_elems platform val (alloc.vec.Vec.new U16) rows hrows
      (by intro y hy; simp [alloc.vec.Vec.new] at hy)
    intro hmem
    rw [hdd, hbv, I3.mem_dedupConsec26, hperm.mem_iff, ← hs] at hmem
    obtain ⟨x, hx, hxy⟩ := helem 0#u16 hmem
    rw [hv] at hx
    have hno0 := forestModelRows10_no_row0 x hx
    rcases hxy with hxy | hxy
    · exact hno0.1 hxy.symm
    · exact hno0.2 hxy.symm

/-- Whenever `pool_v1_pair_forest_copy_active_row_masks_v1` returns `Ok active`,
bit 0 of `active[0]!` is clear (`(active[0]! &&& 1#u16) = 0#u16`). -/
theorem active_row_masks_v1_row0_inactive (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (active : Array U16 64#usize)
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active)) :
    (active[0]! &&& 1#u16) = 0#u16 := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 at hmasks
  simp only [bind_tc_eq, bind_ok] at hmasks
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ hmasks
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok rows2 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨iter, hiter, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨masks1, hl, h⟩ := I1.bind_returns _ _ _ h
    have e := core.result.Result.Ok.inj (Result.ok_injective h)
    subst e
    have hitval : iter.val = rows2.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hiter
      have := Result.ok_injective hiter
      rw [← this]
    have hm0 : ∀ r, r < 1024 → I3.maskBitB37 (Array.repeat 64#usize 0#u16) r = false := by
      intro r hr0
      simp only [I3.maskBitB37, Array.repeat_val, List.getElem!_eq_getElem?_getD]
      have h64 : (64#usize).val = 64 := rfl
      rw [h64, List.getElem?_replicate]
      simp [show r / 16 < 64 by omega]
    have hbit := I3.masks_loop_37 platform iter (Array.repeat 64#usize 0#u16) masks1 hm0 hl 0 (by omega)
    have hno0 := active_rows_v1_no_row0 platform tryReserveContents sortRow dedupRow rows2 hr
    have hin : I3.inRows37 iter.val 0 = false := by
      rw [hitval]
      simp only [I3.inRows37, List.any_eq_false]
      intro x hx
      simp only [decide_eq_true_eq]
      intro hxv
      apply hno0
      have : x = 0#u16 := UScalar.eq_of_val_eq (by simpa using hxv)
      subst this
      exact hx
    rw [hin] at hbit
    simp only [I3.maskBitB37, Nat.zero_div, Nat.zero_mod] at hbit
    have hbit0 : (masks1[0]!).val.testBit 0 = false := by
      simpa [Array.getElem!_Nat_eq] using hbit
    apply UScalar.eq_of_val_eq
    have hand : ((masks1[0]! &&& 1#u16) : U16).val = (masks1[0]!).val &&& 1 := rfl
    rw [hand]
    have h0 : (0#u16).val = 0 := rfl
    rw [h0, Nat.and_one_is_mod]
    have hmod : (masks1[0]!).val % 2 = 0 := by
      have := Nat.testBit_zero (masks1[0]!).val
      simp_all
    exact hmod

/-- The Rust refusal branch (`guard4_refuses_when_row0_active`) is unreachable under
the adopted stdlib contracts. -/
theorem guard4_row0_unreachable (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (active : Array U16 64#usize)
    (hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active))
    (hrow0 : (active[0]! &&& 1#u16) ≠ 0#u16) : False :=
  hrow0 (active_row_masks_v1_row0_inactive platform tryReserveContents sortRow dedupRow active hmasks)

/-- Totality of `pool_v1_pair_forest_copy_active_rows_v1_loop` starting from an index
bounded by `schedule.val.length`. -/
theorem active_rows_loop_total (platform : I1.PlatformWord64)
    (schedule : alloc.vec.Vec aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (hlen : schedule.val.length = 136)
    (n : Nat) (rows : alloc.vec.Vec U16) (idx : Usize)
    (hn : n = 136 - idx.val) (hidx : idx.val ≤ 136)
    (hrlen : rows.val.length ≤ 2 * idx.val) :
    ∃ rowsF, aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop
      schedule rows idx = ok rowsF := by
  induction n generalizing rows idx with
  | zero =>
    have hidx_eq : idx.val = 136 := by omega
    have hnot : ¬ idx < alloc.vec.Vec.len schedule := by
      intro hlt
      have := (UScalar.lt_equiv idx (alloc.vec.Vec.len schedule)).mp hlt
      rw [I3.vec_len_val26, hlen] at this
      omega
    refine ⟨rows, ?_⟩
    unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop
    unfold loop
    unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body
    simp [hnot]
  | succ k ih =>
    have hidx_lt : idx.val < 136 := by omega
    have hlt : idx < alloc.vec.Vec.len schedule := by
      apply (UScalar.lt_equiv idx (alloc.vec.Vec.len schedule)).mpr
      rw [I3.vec_len_val26, hlen]
      exact hidx_lt
    have hidx_len : idx.val < schedule.val.length := by omega
    let p : aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 := schedule.val[idx.val]
    have hp : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
        schedule idx = ok p := by
      unfold alloc.vec.Vec.index
      simp only [Slice.index_usize]
      have hget : schedule.slice.val[idx.val]? = some p := List.getElem?_eq_getElem hidx_len
      simp [Slice.getElem?_Usize_eq, hget]
    have hmax_big : 1000 < Usize.max := by
      have := PlatformWord.usize_max_ge
      omega
    have hpush1 : ∃ rs1, alloc.vec.Vec.push rows p.producer_row = ok rs1 ∧
        rs1.val = rows.val ++ [p.producer_row] := by
      unfold alloc.vec.Vec.push
      have hle : rows.val.length + 1 ≤ Usize.max := by omega
      have hcond : (decide (rows.val.length + 1 ≤ U32.max) || decide (rows.val.length + 1 ≤ Usize.max)) = true := by
        simp [hle]
      simp only [hcond, _root_.dite_true]
      refine ⟨_, rfl, ?_⟩
      simp only [alloc.vec.Vec.from, List.concat_eq_append]
      exact Slice.from_val _ _
    obtain ⟨rs1, hrs1, hrs1v⟩ := hpush1
    have hpush2 : ∃ rs2, alloc.vec.Vec.push rs1 p.consumer_row = ok rs2 ∧
        rs2.val = rs1.val ++ [p.consumer_row] := by
      unfold alloc.vec.Vec.push
      have hle : rs1.val.length + 1 ≤ Usize.max := by
        rw [hrs1v, List.length_append, List.length_singleton]
        omega
      have hcond : (decide (rs1.val.length + 1 ≤ U32.max) || decide (rs1.val.length + 1 ≤ Usize.max)) = true := by
        simp [hle]
      simp only [hcond, _root_.dite_true]
      refine ⟨_, rfl, ?_⟩
      simp only [alloc.vec.Vec.from, List.concat_eq_append]
      exact Slice.from_val _ _
    obtain ⟨rs2, hrs2, hrs2v⟩ := hpush2
    let idx1 := Usize.wrapping_add idx 1#usize
    have hidx1_val : idx1.val = idx.val + 1 :=
      PlatformWord.usize_wrapping_add_one idx (by omega)
    have hrs2_len : rs2.val.length ≤ 2 * idx1.val := by
      rw [hrs2v, hrs1v, List.length_append, List.length_append, List.length_singleton,
        List.length_singleton, hidx1_val]
      omega
    obtain ⟨rowsF, hrest⟩ := ih rs2 idx1 (by omega) (by omega) hrs2_len
    refine ⟨rowsF, ?_⟩
    unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop
    apply I2.loop_cont_step10 _ (rows, idx) (rs2, idx1) (ok rowsF) _ hrest
    unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body
    simp only [hlt, ite_true, hp, bind_ok, hrs1, hrs2, lift]
    rfl

/-- Totality of `pool_v1_pair_forest_copy_active_row_masks_v1_loop` when every row
in `iter` is `< 1024`. -/
theorem masks_loop_total (platform : I1.PlatformWord64)
    (l : List U16) (iter : alloc.vec.into_iter.IntoIter U16) (masks : Array U16 64#usize)
    (hl : iter.val = l) (hb : ∀ x ∈ l, x.val < 1024) :
    ∃ out, aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop
      iter masks = ok out := by
  induction l generalizing iter masks with
  | nil =>
    rcases I3.into_iter_next37 iter with ⟨_, hnext⟩ | ⟨_, _, _, hit, _⟩
    · refine ⟨masks, ?_⟩
      unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop
      unfold loop
      unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
      dsimp only
      rw [hnext]
      simp [bind_tc_eq, bind_ok]
    · rw [hl] at hit
      cases hit
  | cons x xs ih =>
    rcases I3.into_iter_next37 iter with ⟨hnil, _⟩ | ⟨x', xs', nx, hit, hnext, hnx⟩
    · rw [hl] at hnil
      cases hnil
    · rw [hl] at hit
      cases hit
      have hx_lt : x.val < 1024 := hb x (by simp)
      have hxs_lt : ∀ y ∈ xs, y.val < 1024 := fun y hy => hb y (by simp [hy])
      let i3 := core.convert.num.FromUsizeU16.from x
      let i4 := Std.Usize.wrapping_shr i3 4#u32
      have hi4_val : i4.val = x.val / 16 := by
        have hs := I3.shr4_val37 platform i3
        have hfv : i3.val = x.val := core.convert.num.FromUsizeU16.from_val_eq x
        rw [hs, hfv]
      have hi4_lt : i4.val < 64 := by omega
      have hi5 : ∃ i5, Array.index_usize masks i4 = ok i5 := by
        unfold Array.index_usize
        have hlen : masks.val.length = 64 := masks.property
        have hget : masks.val[i4.val]? = some masks.val[i4.val] :=
          List.getElem?_eq_getElem (by omega)
        simp [Array.getElem?_Usize_eq, hget]
      obtain ⟨i5, hi5⟩ := hi5
      let i1 := (core.convert.num.FromU32U16.from x) &&& 15#u32
      let i2 := Std.U16.wrapping_shl 1#u16 i1
      let i6 := i5 ||| i2
      have ha : ∃ a, Array.update masks i4 i6 = ok a := by
        unfold Array.update
        have hlen : masks.val.length = 64 := masks.property
        have hget : masks.val[i4.val]? = some masks.val[i4.val] :=
          List.getElem?_eq_getElem (by omega)
        simp [Array.getElem?_Usize_eq, hget]
      obtain ⟨a, ha⟩ := ha
      obtain ⟨out, hrest⟩ := ih nx a hnx hxs_lt
      refine ⟨out, ?_⟩
      unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop
      apply I2.loop_cont_step10 _ (iter, masks) (nx, a) (ok out) _ hrest
      unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
      dsimp only
      rw [hnext]
      simp only [bind_tc_eq, bind_ok, lift]
      change (do
        let i5_v ← Array.index_usize masks i4
        let a_v ← Array.update masks i4 (i5_v ||| i2)
        ok (ControlFlow.cont (nx, a_v))) = ok (ControlFlow.cont (nx, a))
      rw [hi5]
      simp only [bind_ok]
      rw [ha]
      simp only [bind_ok]

/-- `pool_v1_pair_forest_copy_active_row_masks_v1` succeeds unconditionally under the
adopted stdlib contracts, returning a fixed `[u16; 64]` mask table. -/
theorem active_row_masks_v1_ok (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov) :
    ∃ active : Array U16 64#usize,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
        ok (.Ok active) := by
  have hsched := I2.forest_schedule_returns10 platform tryReserveContents reserve72
  have hfv_eq : I2.forestVec10.val = I2.forestModelRows10 := by
    unfold I2.forestVec10
    exact Slice.from_val _ _
  have hflen : I2.forestVec10.val.length = 136 := by
    rw [hfv_eq]
    exact I2.forest_model_length10
  obtain ⟨rows, hrows⟩ := active_rows_loop_total platform I2.forestVec10 hflen 136
    (alloc.vec.Vec.new U16) 0#usize rfl (Nat.zero_le 136) (by simp [alloc.vec.Vec.new])
  let p := alloc.vec.Vec.deref_mut rows
  let s := p.1
  let back := p.2
  obtain ⟨s1, hs1⟩ := sortTotal s
  obtain ⟨rows2, hdedup⟩ := dedupTotal (back s1)
  have hactive_rows :
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1 =
        ok (.Ok rows2) := by
    unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1
    rw [hsched]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    rw [hrows]
    simp only [bind_ok, lift]
    change (let (s, deref_mut_back) := p; do
      let s1 ← core.slice.Slice.sort_unstable core.cmp.OrdU16 s
      let rows2 ← alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 (deref_mut_back s1)
      ok (core.result.Result.Ok rows2)) = ok (core.result.Result.Ok rows2)
    dsimp only
    rw [hs1]
    simp only [bind_ok]
    rw [hdedup]
    simp only [bind_ok]
  have hrows_lt : ∀ y ∈ rows2.val, y.val < 1024 := by
    have helem := active_rows_loop_elems platform I2.forestVec10 (alloc.vec.Vec.new U16) rows hrows
      (by intro y hy; simp [alloc.vec.Vec.new] at hy)
    have hs_eq : s.val = rows.val := rfl
    have hbv : (back s1).val = s1.val := rfl
    obtain ⟨hperm, _⟩ := sortRow s s1 hs1
    have hdd := dedupRow _ _ hdedup
    intro y hy
    rw [hdd, hbv, I3.mem_dedupConsec26, hperm.mem_iff, hs_eq] at hy
    obtain ⟨x, hx, hxy⟩ := helem y hy
    rw [hfv_eq] at hx
    have hbd := I2.forest_row_bounds10 x hx
    rcases hxy with rfl | rfl
    · exact hbd.1
    · exact hbd.2
  let iter := (alloc.vec.IntoIteratorVec.into_iter rows2)
  obtain ⟨it, hit⟩ : ∃ it, alloc.vec.IntoIteratorVec.into_iter rows2 = ok it :=
    ⟨_, rfl⟩
  have hit_val : it.val = rows2.val := by
    unfold alloc.vec.IntoIteratorVec.into_iter at hit
    have := Result.ok_injective hit
    rw [← this]
  obtain ⟨active, hloop⟩ := masks_loop_total platform rows2.val it (Array.repeat 64#usize 0#u16)
    hit_val hrows_lt
  refine ⟨active, ?_⟩
  unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
  rw [hactive_rows]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, hit, hloop]

/-- The fixed `[u16; 64]` active row mask table returned by
`pool_v1_pair_forest_copy_active_row_masks_v1`. -/
def activeRowMasksV1 (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov) : Array U16 64#usize :=
  Classical.choose
    (active_row_masks_v1_ok platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)

theorem activeRowMasksV1_spec (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov) :
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)) :=
  Classical.choose_spec
    (active_row_masks_v1_ok platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)

theorem activeRowMasksV1_row0_inactive (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov) :
    ((activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)[0]! &&& 1#u16) =
      0#u16 :=
  active_row_masks_v1_row0_inactive platform tryReserveContents sortRow dedupRow _
    (activeRowMasksV1_spec platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)

/-- Restated `B_guard4_result` without `hmasks` and `hrow0`. -/
theorem B_guard4_result_no_row0 {Ch : Type} (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) (raw raw1 : RawTrace)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hpadding_corr : Guard4PaddingCorr platform c raw1
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow))
    (hagg_corr : Guard4AggCorr platform c raw1 w publicWeights alpha0 alpha1 queries)
    (hsem_corr : Guard4SemCorr platform c raw1 alpha
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow) gamma) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries =
      ok (decide (PTOP.GuardModel.guard4Fixed c)) :=
  B_guard4_result platform c w alpha publicWeights gamma alpha0 alpha1 queries
    (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    raw raw1
    (activeRowMasksV1_spec platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    (activeRowMasksV1_row0_inactive platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    hw hq hpadding_corr hagg_corr hsem_corr

/-- Restated `B_guard4` (acceptance iff) without `hmasks` and `hrow0`. -/
theorem B_guard4_no_row0 {Ch : Type} (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) (raw raw1 : RawTrace)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hpadding_corr : Guard4PaddingCorr platform c raw1
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow))
    (hagg_corr : Guard4AggCorr platform c raw1 w publicWeights alpha0 alpha1 queries)
    (hsem_corr : Guard4SemCorr platform c raw1 alpha
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow) gamma) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries = ok true ↔
      PTOP.GuardModel.guard4Fixed c :=
  B_guard4 platform c w alpha publicWeights gamma alpha0 alpha1 queries
    (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    raw raw1
    (activeRowMasksV1_spec platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    (activeRowMasksV1_row0_inactive platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    hw hq hpadding_corr hagg_corr hsem_corr

/-- Restated `B_guard4_false` (refusal iff) without `hmasks` and `hrow0`. -/
theorem B_guard4_false_no_row0 {Ch : Type} (platform : I1.PlatformWord64)
    (tryReserveContents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : StdSortUnstableU16Total)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : StdVecDedupU16Total)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    (c : PTOP.GuardModel.Public Ch)
    (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) (raw raw1 : RawTrace)
    (hw : prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw)
    (hq : prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1))
    (hpadding_corr : Guard4PaddingCorr platform c raw1
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow))
    (hagg_corr : Guard4AggCorr platform c raw1 w publicWeights alpha0 alpha1 queries)
    (hsem_corr : Guard4SemCorr platform c raw1 alpha
      (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow) gamma) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries = ok false ↔
      ¬ PTOP.GuardModel.guard4Fixed c :=
  B_guard4_false platform c w alpha publicWeights gamma alpha0 alpha1 queries
    (activeRowMasksV1 platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    raw raw1
    (activeRowMasksV1_spec platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    (activeRowMasksV1_row0_inactive platform tryReserveContents reserve72 sortTotal sortRow dedupTotal dedupRow)
    hw hq hpadding_corr hagg_corr hsem_corr

#print axioms forestModelRows10_no_row0
#print axioms active_rows_v1_no_row0
#print axioms active_row_masks_v1_row0_inactive
#print axioms guard4_row0_unreachable
#print axioms active_row_masks_v1_ok
#print axioms B_guard4_result_no_row0
#print axioms B_guard4_no_row0
#print axioms B_guard4_false_no_row0

end PTOP.R2L.C
end
