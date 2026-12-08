import R2LGuards2Rows
import R2LGuardsActiveMasks

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Per-execution return condition for `pool_v1_pair_forest_copy_active_row_masks_v1`:
asserts that the active-row-mask computation returned `Ok` in this execution (covering
the single `Vec::reserve(_, 72)` allocation in `pool_v1_pair_forest_copy_schedule_v1`
as well as the `Slice::sort_unstable` and `Vec::dedup` calls in
`pool_v1_pair_forest_copy_active_rows_v1`).
This is a per-execution allocation/return condition in the same class as
`weights_total` / `evaluation_total`, not a library row. -/
def ActiveRowMasksReturned : Prop :=
  ∃ active : Array U16 64#usize,
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active)

/-- Whenever `pool_v1_pair_forest_copy_active_row_masks_v1` returns `Ok active`,
the returned table equals the pinned `COPY_ACTIVE_ROW_MASKS`, using ONLY the
owner-adopted rows (`PlatformWord64`, `StdVecReserveContents`,
`StdSortUnstableU16Adopted16Nov`, `StdVecDedupU16Adopted16Nov`) — no `reserve72`,
no `sortTotal`, and no `dedupTotal`. -/
theorem active_row_masks_v1_eq_pinned_of_returned (R : GuardLibraryRows2)
    (active : Array U16 64#usize)
    (hspec : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok active)) :
    active = aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 at hspec
  obtain ⟨r, hr, hspec⟩ := I1.bind_returns _ _ _ hspec
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at hspec
  | Ok rows2 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hspec
    obtain ⟨it, hit, hspec⟩ := I1.bind_returns _ _ _ hspec
    obtain ⟨out, hloop, hspec⟩ := I1.bind_returns _ _ _ hspec
    have hout : out = active := core.result.Result.Ok.inj (Result.ok_injective hspec)
    subst hout
    have hit_val : it.val = rows2.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hit
      have := Result.ok_injective hit
      rw [← this]
    have hcov := I3.active_rows_v1_cover26 R.toPlatform R.toTryReserveContents R.toSortRow R.toDedupRow rows2 hr
    have helem : ∀ y ∈ rows2.val, ∃ x ∈ I2.forestModelRows10,
        y = x.producer_row ∨ y = x.consumer_row := by
      unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1 at hr
      obtain ⟨r1, hr1, hr⟩ := I1.bind_returns _ _ _ hr
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hr
      | Ok sched =>
        have hsched := I3.forest_schedule_on_success26 R.toPlatform R.toTryReserveContents sched hr1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hr
        obtain ⟨rows, hrows, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨⟨s, back⟩, hdm, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨s1, hs1, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨rows3, hd, hr⟩ := I1.bind_returns _ _ _ hr
        have e3 : rows3 = rows2 := core.result.Result.Ok.inj (Result.ok_injective hr)
        subst e3
        have e := Result.ok_injective (by simpa only [lift, bind_ok] using hdm)
        simp only [alloc.vec.Vec.deref_mut, Prod.mk.injEq] at e
        obtain ⟨hs, hb⟩ := e
        obtain ⟨hperm, _⟩ := R.toSortRow s s1 hs1
        have hdd := R.toDedupRow _ _ hd
        have hbv : (back s1).val = s1.val := by rw [← hb]; rfl
        have hloop_elems := active_rows_loop_elems R.toPlatform sched (alloc.vec.Vec.new U16) rows hrows
          (by intro y hy; simp [alloc.vec.Vec.new] at hy)
        have hsched_val : sched.val = I2.forestModelRows10 := by
          rw [hsched]; unfold I2.forestVec10; exact Slice.from_val _ _
        intro y hy
        rw [hdd, hbv, I3.mem_dedupConsec26, hperm.mem_iff, ← hs] at hy
        obtain ⟨x, hx, hxy⟩ := hloop_elems y hy
        rw [hsched_val] at hx
        exact ⟨x, hx, hxy⟩
    have hrows_lt : ∀ y ∈ rows2.val, y.val < 1024 := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := helem y hy
      have hbd := I2.forest_row_bounds10 x hx
      rcases hxy with rfl | rfl
      · exact hbd.1
      · exact hbd.2
    have hbit := masks_loop_getLsbD R.toPlatform rows2.val it (Array.repeat 64#usize 0#u16)
      out hit_val hrows_lt hloop
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · rw [out.property, aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.property]
    · intro i hi1 hi2
      have hi64 : i < 64 := by rw [out.property] at hi1; exact hi1
      have hw : out.val[i] = out.val[i]! := (getElem!_pos out.val i hi1).symm
      have hp : aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i] =
          aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i]! :=
        (getElem!_pos aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val i hi2).symm
      rw [hw, hp]
      apply UScalar.eq_of_val_eq
      change out.val[i]!.bv.toNat = aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i]!.bv.toNat
      apply congrArg BitVec.toNat
      apply BitVec.eq_of_getLsbD_eq
      intro b hb16
      have h1 := hbit ⟨i, hi64⟩ ⟨b, hb16⟩
      have hzero : ((Array.repeat 64#usize 0#u16).val[i]!).bv.getLsbD b = false := by
        rw [getElem!_pos _ i (by rw [(Array.repeat 64#usize 0#u16).property]; exact hi64)]
        simp only [Array.repeat, Array.from_val, List.getElem_replicate]
        exact zero_u16_getLsbD b
      rw [hzero, Bool.false_or] at h1
      rw [h1, pinned_masks_getLsbD ⟨i, hi64⟩ ⟨b, hb16⟩]
      congr 1
      apply propext
      constructor
      · rintro ⟨y, hy, hyeq⟩
        obtain ⟨x, hx, hxy⟩ := helem y hy
        exact ⟨x, hx, by rcases hxy with rfl | rfl; exact Or.inl hyeq; exact Or.inr hyeq⟩
      · rintro ⟨x, hx, hxy⟩
        have hcx := hcov x hx
        rcases hxy with h1 | h2
        · exact ⟨x.producer_row, hcx.1, h1⟩
        · exact ⟨x.consumer_row, hcx.2, h2⟩

/-- Discharges `DynamicActiveMasksMatchPinned` from `GuardLibraryRows2` and the
per-execution return condition `ActiveRowMasksReturned`. -/
theorem dynamicActiveMasksMatchPinned_of_rows2 (R : GuardLibraryRows2)
    (hmasks_exec : ActiveRowMasksReturned) :
    DynamicActiveMasksMatchPinned := by
  obtain ⟨active, hspec⟩ := hmasks_exec
  unfold DynamicActiveMasksMatchPinned
  rwa [active_row_masks_v1_eq_pinned_of_returned R active hspec] at hspec

/-- Discharges `ActiveMasksMatch` at `COPY_ACTIVE_ROW_MASKS` whenever `c.inactive`
matches `guardNativeInactive`. -/
theorem activeMasksMatch_pinned {Ch : Type}
    (c : PTOP.GuardModel.Public Ch)
    (hc : ∀ (r : Usize) (hr : r.val < 1024),
      PTOP.GuardModel.inactive c ⟨r.val, hr⟩ ↔ guardNativeInactive r) :
    ActiveMasksMatch c aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS := by
  intro r hr
  rw [guard4_inactive_pinned r hr]
  congr 1
  simp [hc r hr]

/-- Row 0 is inactive in the pinned `COPY_ACTIVE_ROW_MASKS` table. -/
theorem pinned_row0_inactive :
    (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS[0]! &&& 1#u16) = 0#u16 := by
  rw [Array.getElem!_Nat_eq]
  simp only [aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS, Array.make_val]
  decide

#print axioms active_row_masks_v1_eq_pinned_of_returned
#print axioms dynamicActiveMasksMatchPinned_of_rows2
#print axioms activeMasksMatch_pinned
#print axioms pinned_row0_inactive

end PTOP.R2L.C
end
