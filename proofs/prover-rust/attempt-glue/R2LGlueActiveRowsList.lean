import R2LGlueActiveSet
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding

/-- Totality contract for `core::slice::[u16]::sort_unstable`. -/
def GlueSortUnstableU16Total : Prop :=
  ∀ s : Slice U16, ∃ s', core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s'

/-- Permutation contract for `core::slice::[u16]::sort_unstable` (from `I3.StdSortUnstableU16Adopted16Nov`). -/
def GlueSortUnstableU16Perm : Prop :=
  ∀ s s' : Slice U16, core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s' → s'.val.Perm s.val

/-- Totality contract for `alloc::vec::Vec<u16>::dedup`. -/
def GlueVecDedupU16Total : Prop :=
  ∀ v : alloc.vec.Vec U16,
    ∃ v', alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v'

/-- Membership & length contract for `alloc::vec::Vec<u16>::dedup` (from `I3.StdVecDedupU16Adopted16Nov`). -/
def GlueVecDedupU16Mem : Prop :=
  ∀ v v' : alloc.vec.Vec U16,
    alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v' →
    (∀ y, y ∈ v'.val ↔ y ∈ v.val) ∧ v'.val.length ≤ v.val.length

private theorem uncurry_apply_pair {α β γ : Type} (f : α → β → γ) (p : α × β) :
    (fun (x : α × β) => f x.1 x.2) p = f p.1 p.2 := rfl

private theorem arl_usize_wrapping_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

private theorem active_rows_v1_loop_spec (platform : I1.PlatformWord64)
    (schedule : alloc.vec.Vec PoolV1PairCopyRowLinkV1)
    (hlen : schedule.val.length = 136) :
    ∀ n (rows : alloc.vec.Vec U16) (idx : Usize),
      idx.val + n = 136 →
      rows.val.length + 2 * n < 1000000 →
      ∃ rowsF : alloc.vec.Vec U16,
        pool_v1_pair_forest_copy_active_rows_v1_loop schedule rows idx = ok rowsF ∧
        rowsF.val.length = rows.val.length + 2 * n ∧
        (∀ y : U16, y ∈ rowsF.val ↔
          y ∈ rows.val ∨
          ∃ (j : Nat) (hj : j < schedule.val.length), idx.val ≤ j ∧
            (y = (schedule.val[j]'hj).producer_row ∨ y = (schedule.val[j]'hj).consumer_row)) := by
  intro n
  induction n with
  | zero =>
    intro rows idx hidx hrlen
    have hbody : pool_v1_pair_forest_copy_active_rows_v1_loop.body schedule rows idx =
        ok (ControlFlow.done rows) := by
      unfold pool_v1_pair_forest_copy_active_rows_v1_loop.body
      have hnotlt : ¬ (idx < alloc.vec.Vec.len schedule) := by
        change ¬ (idx.val < schedule.val.length); omega
      simp [hnotlt]
    refine ⟨rows, ?_, by simp, ?_⟩
    · unfold pool_v1_pair_forest_copy_active_rows_v1_loop
      rw [loop]; simp only [hbody, bind_ok]
    · intro y; constructor
      · intro hy; exact Or.inl hy
      · rintro (hy | ⟨j, hj, hj1, _⟩)
        · exact hy
        · omega
  | succ m ih =>
    intro rows idx hidx hrlen
    have hlt : idx < alloc.vec.Vec.len schedule := by
      change idx.val < schedule.val.length; omega
    have hget : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyRowLinkV1)
        schedule idx = ok (schedule.val[idx.val]'(by omega)) := by
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        Slice.index_usize, Slice.getElem?_Usize_eq]
      have hs : (alloc.vec.Vec.slice schedule).val = schedule.val := by cases schedule; rfl
      rw [hs, List.getElem?_eq_getElem (by omega : idx.val < schedule.val.length)]
    let x := schedule.val[idx.val]'(by omega)
    have hpush1 : ∃ r1, alloc.vec.Vec.push rows x.producer_row = ok r1 ∧
        r1.val = rows.val ++ [x.producer_row] := by
      have hle : rows.val.length + 1 ≤ Usize.max :=
        PlatformWord.le_usize_max_of_lt_2_32 (by omega)
      unfold alloc.vec.Vec.push; simp only [hle, decide_true, Bool.or_true, ↓reduceDIte]
      exact ⟨_, rfl, by simp⟩
    obtain ⟨r1, hr1, hr1v⟩ := hpush1
    have hpush2 : ∃ r2, alloc.vec.Vec.push r1 x.consumer_row = ok r2 ∧
        r2.val = r1.val ++ [x.consumer_row] := by
      have hle : r1.val.length + 1 ≤ Usize.max :=
        PlatformWord.le_usize_max_of_lt_2_32 (by rw [hr1v]; simp; omega)
      unfold alloc.vec.Vec.push; simp only [hle, decide_true, Bool.or_true, ↓reduceDIte]
      exact ⟨_, rfl, by simp⟩
    obtain ⟨r2, hr2, hr2v⟩ := hpush2
    have hbody : pool_v1_pair_forest_copy_active_rows_v1_loop.body schedule rows idx =
        ok (ControlFlow.cont (r2, Std.Usize.wrapping_add idx 1#usize)) := by
      unfold pool_v1_pair_forest_copy_active_rows_v1_loop.body
      simp only [hlt, ↓reduceIte, hget, bind_ok]
      rw [hr1]; simp only [bind_ok]
      rw [hr2]; simp only [bind_ok, lift]
    have hidx1 := arl_usize_wrapping_add_val platform idx 1#usize (by simp; omega)
    obtain ⟨rowsF, hrec, hlenF, hmem⟩ := ih r2 (Std.Usize.wrapping_add idx 1#usize)
      (by rw [hidx1]; simp; omega) (by simp [hr2v, hr1v]; omega)
    refine ⟨rowsF, ?_, by rw [hlenF, hr2v, hr1v]; simp; omega, ?_⟩
    · unfold pool_v1_pair_forest_copy_active_rows_v1_loop
      rw [loop]; simp only [uncurry_apply_pair, hbody, bind_ok]
      exact hrec
    · intro y
      rw [hmem, hr2v, hr1v]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (((hy | rfl) | rfl) | ⟨j, hj, hj1, hj3⟩)
        · exact Or.inl hy
        · exact Or.inr ⟨idx.val, by omega, le_refl _, Or.inl rfl⟩
        · exact Or.inr ⟨idx.val, by omega, le_refl _, Or.inr rfl⟩
        · exact Or.inr ⟨j, hj, by rw [hidx1] at hj1; simp at hj1; omega, hj3⟩
      · rintro (hy | ⟨j, hj, hj1, hj3⟩)
        · exact Or.inl (Or.inl (Or.inl hy))
        · by_cases hji : j = idx.val
          · subst hji
            rcases hj3 with rfl | rfl
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨j, hj, by rw [hidx1]; simp; omega, hj3⟩

/-- `pool_v1_pair_forest_copy_active_rows_v1` succeeds and returns the exact set
`forestActiveNatSet` (`214` distinct rows, all `< 1024`, `0 ∉`). -/
theorem pool_v1_pair_forest_copy_active_rows_v1_spec
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem) :
    ∃ rows2 : alloc.vec.Vec U16,
      pool_v1_pair_forest_copy_active_rows_v1 = ok (.Ok rows2) ∧
      (∀ y : U16, y ∈ rows2.val ↔ y.val ∈ forestActiveNatSet) ∧
      rows2.val.length < 100000 := by
  have hsched := I2.forest_schedule_returns10 platform contents reserve72
  have hfv_eq : I2.forestVec10.val = I2.forestModelRows10 := by
    simp [I2.forestVec10, I2.forestModelRows10]
  have hflen : I2.forestVec10.val.length = 136 := by
    rw [hfv_eq]; decide
  obtain ⟨rows, hrows, hrows_len, hrows_mem⟩ :=
    active_rows_v1_loop_spec platform I2.forestVec10 hflen 136
      (alloc.vec.Vec.new U16) 0#usize (by simp) (by simp [alloc.vec.Vec.new])
  let s : Slice U16 := alloc.vec.Vec.deref_mut rows |>.1
  let back : Slice U16 → alloc.vec.Vec U16 := alloc.vec.Vec.deref_mut rows |>.2
  obtain ⟨s1, hs1⟩ := sortTotal s
  obtain ⟨rows2, hdedup⟩ := dedupTotal (back s1)
  have hactive_rows_v1 : pool_v1_pair_forest_copy_active_rows_v1 = ok (.Ok rows2) := by
    unfold pool_v1_pair_forest_copy_active_rows_v1
    rw [hsched]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hrows]; simp only [bind_ok, lift]
    change (do let s' ← core.slice.Slice.sort_unstable core.cmp.OrdU16 s
               let rows1 := back s'
               let rows3 ← alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 rows1
               ok (core.result.Result.Ok rows3)) = ok (.Ok rows2)
    rw [hs1]; simp only [bind_ok]
    rw [hdedup]; simp only [bind_ok]
  have hperm := sortPerm s s1 hs1
  obtain ⟨hdd_mem, hdd_le⟩ := dedupMem (back s1) rows2 hdedup
  have hnew_val : (alloc.vec.Vec.new U16).val = [] := rfl
  have hrows2_mem : ∀ y : U16, y ∈ rows2.val ↔ y.val ∈ forestActiveNatSet := by
    intro y
    rw [hdd_mem y, show (back s1).val = s1.val from rfl, hperm.mem_iff,
      show s.val = rows.val from rfl, hrows_mem y, hnew_val]
    unfold forestActiveNatSet
    rw [mem_foldr_insertSortedDedup]
    simp only [List.not_mem_nil, false_or,
      List.mem_flatMap, List.mem_cons, or_false]
    constructor
    · rintro ⟨j, hj, _, hxy⟩
      refine ⟨I2.forestVec10.val[j]'hj, ?_, ?_⟩
      · rw [← hfv_eq]; exact List.getElem_mem _
      · rcases hxy with rfl | rfl
        · left; rfl
        · right; rfl
    · rintro ⟨x, hx, hxy⟩
      rw [← hfv_eq] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨j, hj, Nat.zero_le _, ?_⟩
      rcases hxy with h | h
      · left; exact UScalar.eq_of_val_eq h
      · right; exact UScalar.eq_of_val_eq h
  have hrows2_len : rows2.val.length < 100000 := by
    have h1 : rows2.val.length ≤ s1.val.length := hdd_le
    have h2 : s1.val.length = rows.val.length := hperm.length_eq
    simp [alloc.vec.Vec.new] at hrows_len
    omega
  exact ⟨rows2, hactive_rows_v1, hrows2_mem, hrows2_len⟩

#print axioms pool_v1_pair_forest_copy_active_rows_v1_spec

end PTOP.R2L.Glue
