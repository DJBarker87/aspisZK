import R2LGuardsRows
import R2LBridgeGuard3
import R2LBridge4Padding

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local instance : Inhabited aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 :=
  ⟨⟨.OwnerOutput, 0#u16, 0#u16⟩⟩

private theorem u16_shl_one_getLsbD_fin :
    ∀ (k' b' : Fin 16),
      (Std.U16.wrapping_shl 1#u16
        (UScalar.ofNatCore k'.val (by change k'.val < 2 ^ 32; have := k'.isLt; omega))).bv.getLsbD b'.val =
        decide (b'.val = k'.val) := by
  decide

theorem u16_shl_one_getLsbD (k b : Nat) (hk : k < 16) (hb : b < 16) :
    (Std.U16.wrapping_shl 1#u16
      (UScalar.ofNatCore k (by change k < 2 ^ 32; omega))).bv.getLsbD b =
      decide (b = k) :=
  u16_shl_one_getLsbD_fin ⟨k, hk⟩ ⟨b, hb⟩

theorem u16_or_getLsbD (x y : U16) (b : Nat) :
    (x ||| y).bv.getLsbD b = (x.bv.getLsbD b || y.bv.getLsbD b) := by
  change (x.bv ||| y.bv).getLsbD b = _
  simp [BitVec.getLsbD_or]

theorem u16_and15_eq_mod (x : U16) :
    ((core.convert.num.FromU32U16.from x) &&& 15#u32) =
      UScalar.ofNatCore (x.val % 16) (by change x.val % 16 < 2 ^ 32; omega) := by
  apply UScalar.eq_of_val_eq
  have hcast : (core.convert.num.FromU32U16.from x).val = x.val :=
    core.convert.num.FromU32U16.from_val_eq x
  have hand : ((core.convert.num.FromU32U16.from x) &&& 15#u32).val =
      (core.convert.num.FromU32U16.from x).val &&& (15#u32).val := by
    exact BitVec.toNat_and _ _
  rw [hand, hcast]
  have h15 : (15#u32).val = 2 ^ 4 - 1 := by decide
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Pure 64-word bit-setter used to characterize `COPY_ACTIVE_ROW_MASKS`. -/
def setMaskBit (l : List U16) (row : Nat) : List U16 :=
  let w := row / 16
  let b := row % 16
  l.set w (l.getD w 0#u16 ||| Std.U16.wrapping_shl 1#u16
    (UScalar.ofNatCore b (by change b < 2 ^ 32; omega)))

theorem setMaskBit_length (l : List U16) (row : Nat) :
    (setMaskBit l row).length = l.length := by
  simp [setMaskBit]

/-- Fold a schedule of copy-row links into the 64-word active-row mask list. -/
def forestMaskList
    (links : List aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1) : List U16 :=
  links.foldl (fun acc x => setMaskBit (setMaskBit acc x.producer_row.val) x.consumer_row.val)
    (List.replicate 64 0#u16)

theorem forestMaskList_eq_pinned :
    forestMaskList I2.forestModelRows10 = aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val := by
  simp only [aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS, Array.make_val]
  decide

private theorem guard4_shifts_get_fin :
    ∀ (k' : Fin 16),
      prover.guard4.SHIFTS.val[k'.val]! =
        UScalar.ofNatCore k'.val (by change k'.val < 2 ^ 32; have := k'.isLt; omega) := by
  simp only [prover.guard4.SHIFTS, Array.make_val]
  decide

attribute [local instance] Classical.propDecidable

theorem setMaskBit_getLsbD (l : List U16) (hl : l.length = 64)
    (row : Nat) (hrow : row < 1024) (w : Fin 64) (b : Fin 16) :
    ((setMaskBit l row)[w.val]!).bv.getLsbD b.val =
      ((l[w.val]!).bv.getLsbD b.val || decide (row = 16 * w.val + b.val)) := by
  unfold setMaskBit
  have hw_lt : row / 16 < l.length := by omega
  have hw_l : w.val < l.length := by omega
  have hw'_lt : w.val < (l.set (row / 16)
      (l.getD (row / 16) 0#u16 ||| Std.U16.wrapping_shl 1#u16
        (UScalar.ofNatCore (row % 16) (by change row % 16 < 2 ^ 32; omega)))).length := by
    simp [hl, w.isLt]
  rw [getElem!_pos _ w.val hw'_lt]
  by_cases hweq : row / 16 = w.val
  · simp only [List.getElem_set, hweq, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hw_l, ← getElem!_pos l w.val hw_l]
    rw [u16_or_getLsbD, u16_shl_one_getLsbD (row % 16) b.val (Nat.mod_lt _ (by decide)) b.isLt]
    congr 1
    simp only [decide_eq_decide]
    constructor <;> intro h <;> omega
  · simp only [List.getElem_set, hweq, ↓reduceIte]
    rw [getElem!_pos l w.val hw_l]
    have hne : row ≠ 16 * w.val + b.val := by omega
    simp [hne]

theorem foldl_setMaskBit_spec
    (links : List aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (init : List U16) (hinit : init.length = 64)
    (hb : ∀ x ∈ links, x.producer_row.val < 1024 ∧ x.consumer_row.val < 1024)
    (w : Fin 64) (b : Fin 16) :
    ((links.foldl
        (fun acc x => setMaskBit (setMaskBit acc x.producer_row.val) x.consumer_row.val)
        init)[w.val]!).bv.getLsbD b.val =
      ((init[w.val]!).bv.getLsbD b.val ||
        decide (∃ x ∈ links,
          x.producer_row.val = 16 * w.val + b.val ∨ x.consumer_row.val = 16 * w.val + b.val)) := by
  induction links generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := hb x (by simp)
    have hxs : ∀ y ∈ xs, y.producer_row.val < 1024 ∧ y.consumer_row.val < 1024 :=
      fun y hy => hb y (by simp [hy])
    have hlen1 : (setMaskBit init x.producer_row.val).length = 64 := by
      rw [setMaskBit_length, hinit]
    have hlen2 : (setMaskBit (setMaskBit init x.producer_row.val) x.consumer_row.val).length = 64 := by
      rw [setMaskBit_length, hlen1]
    rw [ih _ hlen2 hxs]
    rw [setMaskBit_getLsbD _ hlen1 x.consumer_row.val hx.2 w b]
    rw [setMaskBit_getLsbD _ hinit x.producer_row.val hx.1 w b]
    cases h0 : (init[w.val]!).bv.getLsbD b.val <;> simp only [Bool.true_or, Bool.false_or]
    by_cases hp : x.producer_row.val = 16 * w.val + b.val
    · have : ∃ y ∈ x :: xs, y.producer_row.val = 16 * w.val + b.val ∨
          y.consumer_row.val = 16 * w.val + b.val := ⟨x, by simp, Or.inl hp⟩
      simp [hp, this]
    · by_cases hc : x.consumer_row.val = 16 * w.val + b.val
      · have : ∃ y ∈ x :: xs, y.producer_row.val = 16 * w.val + b.val ∨
            y.consumer_row.val = 16 * w.val + b.val := ⟨x, by simp, Or.inr hc⟩
        simp [hp, hc, this]
      · simp only [hp, hc, decide_false, Bool.false_or]
        congr 1
        apply propext
        constructor
        · rintro ⟨y, hy, hyeq⟩; exact ⟨y, List.mem_cons_of_mem x hy, hyeq⟩
        · rintro ⟨y, hy, hyeq⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · rcases hyeq with h1 | h2 <;> contradiction
          · exact ⟨y, hy', hyeq⟩

theorem zero_u16_getLsbD (b : Nat) : (0#u16).bv.getLsbD b = false := by
  change (0#16).getLsbD b = false
  simp

theorem pinned_masks_getLsbD (w : Fin 64) (b : Fin 16) :
    ((aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[w.val]!).bv.getLsbD b.val) =
      decide (∃ x ∈ I2.forestModelRows10,
        x.producer_row.val = 16 * w.val + b.val ∨ x.consumer_row.val = 16 * w.val + b.val) := by
  rw [← forestMaskList_eq_pinned]
  unfold forestMaskList
  have h := foldl_setMaskBit_spec I2.forestModelRows10 (List.replicate 64 0#u16)
    (by simp) I2.forest_row_bounds10 w b
  have hzero : ((List.replicate 64 0#u16)[w.val]!).bv.getLsbD b.val = false := by
    rw [getElem!_pos (List.replicate 64 0#u16) w.val (by simp [w.isLt]), List.getElem_replicate]
    exact zero_u16_getLsbD b.val
  rw [hzero, Bool.false_or] at h
  exact h

/-- Exact bit-level characterization of `pool_v1_pair_forest_copy_active_row_masks_v1_loop`. -/
theorem masks_loop_getLsbD (platform : I1.PlatformWord64)
    (l : List U16) (iter : alloc.vec.into_iter.IntoIter U16)
    (masks out : Array U16 64#usize)
    (hl : iter.val = l) (hb : ∀ x ∈ l, x.val < 1024)
    (h : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop
      iter masks = ok out) :
    ∀ (w : Fin 64) (b : Fin 16),
      (out.val[w.val]!).bv.getLsbD b.val =
        ((masks.val[w.val]!).bv.getLsbD b.val ||
          decide (∃ x ∈ l, x.val = 16 * w.val + b.val)) := by
  induction l generalizing iter masks with
  | nil =>
    rcases I3.into_iter_next37 iter with ⟨_, hnext⟩ | ⟨_, _, _, hit, _⟩
    · have hret :
          aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop
            iter masks = ok masks := by
        unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop
        unfold loop
        unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
        dsimp only
        rw [hnext]
        simp [bind_tc_eq, bind_ok]
      have heq : out = masks := (Result.ok_injective (hret.symm.trans h)).symm
      subst heq
      intro w b; simp
    · rw [hl] at hit; cases hit
  | cons x xs ih =>
    rcases I3.into_iter_next37 iter with ⟨hnil, _⟩ | ⟨x', xs', nx, hit, hnext, hnx⟩
    · rw [hl] at hnil; cases hnil
    · rw [hl] at hit; cases hit
      have hx_lt : x.val < 1024 := hb x (by simp)
      have hxs_lt : ∀ y ∈ xs, y.val < 1024 := fun y hy => hb y (by simp [hy])
      let i3 := core.convert.num.FromUsizeU16.from x
      let i4 := Std.Usize.wrapping_shr i3 4#u32
      have hi4_val : i4.val = x.val / 16 := by
        rw [I3.shr4_val37 platform i3, core.convert.num.FromUsizeU16.from_val_eq x]
      have hi4_lt : i4.val < 64 := by omega
      have hlen : masks.val.length = 64 := masks.property
      have hget : masks.val[i4.val]? = some masks.val[i4.val] :=
        List.getElem?_eq_getElem (by omega)
      have hi5 : Array.index_usize masks i4 = ok masks.val[i4.val] := by
        unfold Array.index_usize
        simp [Array.getElem?_Usize_eq, hget]
      let i1 := (core.convert.num.FromU32U16.from x) &&& 15#u32
      let i2 := Std.U16.wrapping_shl 1#u16 i1
      let i6 := masks.val[i4.val] ||| i2
      obtain ⟨a, ha⟩ : ∃ a, Array.update masks i4 i6 = ok a := by
        unfold Array.update
        simp [Array.getElem?_Usize_eq, hget]
      have ha_val : a.val = masks.val.set i4.val i6 := (I3.array_update_read26 masks i4 i6 a ha).2
      have hbody :
          aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
            iter masks = ok (ControlFlow.cont (nx, a)) := by
        unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body
        rw [hnext]
        simp only [bind_tc_eq, bind_ok, lift]
        change (do
          let i5_v ← Array.index_usize masks i4
          let a_v ← Array.update masks i4 (i5_v ||| i2)
          ok (ControlFlow.cont (nx, a_v))) = ok (ControlFlow.cont (nx, a))
        rw [hi5, bind_ok, ha, bind_ok]
      have hnext_loop :
          aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop
            nx a = ok out := by
        have hstep := I2.loop_cont_step10
          (fun p => aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop.body p.1 p.2)
          (iter, masks) (nx, a)
          (aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop nx a)
          hbody rfl
        exact hstep.symm.trans h
      have hih := ih nx a hnx hxs_lt hnext_loop
      intro w b
      rw [hih w b]
      have ha_bit : (a.val[w.val]!).bv.getLsbD b.val =
          ((masks.val[w.val]!).bv.getLsbD b.val || decide (x.val = 16 * w.val + b.val)) := by
        have ha_set : a.val = setMaskBit masks.val x.val := by
          rw [ha_val]
          unfold setMaskBit
          rw [hi4_val]
          congr 1
          rw [List.getD_eq_getElem _ _ (by omega)]
          have hidx : masks.val[i4.val] = masks.val[x.val / 16] := by
            congr 1
          change masks.val[i4.val] ||| Std.U16.wrapping_shl 1#u16 ((core.convert.num.FromU32U16.from x) &&& 15#u32) = _
          rw [hidx, u16_and15_eq_mod x]
        rw [ha_set]
        exact setMaskBit_getLsbD masks.val hlen x.val hx_lt w b
      rw [ha_bit]
      cases h0 : (masks.val[w.val]!).bv.getLsbD b.val <;> simp only [Bool.true_or, Bool.false_or]
      by_cases hx_eq : x.val = 16 * w.val + b.val
      · have : ∃ y ∈ x :: xs, y.val = 16 * w.val + b.val := ⟨x, by simp, hx_eq⟩
        simp [hx_eq, this]
      · simp only [hx_eq, decide_false, Bool.false_or]
        congr 1
        apply propext
        constructor
        · rintro ⟨y, hy, hyeq⟩; exact ⟨y, List.mem_cons_of_mem x hy, hyeq⟩
        · rintro ⟨y, hy, hyeq⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd hyeq hx_eq
          · exact ⟨y, hy', hyeq⟩

/-- `activeRowMasksV1` equals the pinned `COPY_ACTIVE_ROW_MASKS` table. -/
theorem activeRowMasksV1_eq_pinned (R : GuardLibraryRows) :
    activeRowMasksV1 R.toPlatform R.toTryReserveContents R.toReserve72
      R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow =
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS := by
  have hspec : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok (activeRowMasksV1 R.toPlatform R.toTryReserveContents R.toReserve72
        R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow)) :=
    activeRowMasksV1_spec R.toPlatform R.toTryReserveContents R.toReserve72
      R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow
  generalize hact_def : activeRowMasksV1 R.toPlatform R.toTryReserveContents R.toReserve72
    R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow = active at hspec ⊢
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

/-- Discharges the `DynamicActiveMasksMatchPinned` finding in `B_guard3` from `GuardLibraryRows`. -/
theorem dynamicActiveMasksMatchPinned_of_rows (R : GuardLibraryRows) :
    DynamicActiveMasksMatchPinned := by
  unfold DynamicActiveMasksMatchPinned
  rw [← activeRowMasksV1_eq_pinned R]
  exact activeRowMasksV1_spec R.toPlatform R.toTryReserveContents R.toReserve72
    R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow

/-- `prover.guard4.inactive` on the pinned masks computes `decide (guardNativeInactive r)`. -/
theorem guard4_inactive_pinned (r : Usize) (hr : r.val < 1024) :
    prover.guard4.inactive aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS r =
      ok (decide (guardNativeInactive r)) := by
  unfold prover.guard4.inactive
  have ⟨hi, hival⟩ := inactive_word_spec r
  have ⟨hi2, hi2val⟩ := inactive_bit_spec r
  have hidx1 : Array.index_usize aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS (inactiveWord r) =
      ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[(inactiveWord r).val]! := by
    unfold Array.index_usize
    have h64 : (inactiveWord r).val < 64 := by rw [hival]; omega
    have hlt : (inactiveWord r).val < aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.length := by
      rw [aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.property]; exact h64
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val (inactiveWord r).val hlt]
  have hidx2 : Array.index_usize prover.guard4.SHIFTS (inactiveBit r) =
      ok (UScalar.ofNatCore (r.val % 16) (by change r.val % 16 < 2 ^ 32; omega)) := by
    unfold Array.index_usize
    have h16 : (inactiveBit r).val < 16 := by rw [hi2val]; exact Nat.mod_lt r.val (by decide)
    have hlt : (inactiveBit r).val < prover.guard4.SHIFTS.val.length := by
      rw [prover.guard4.SHIFTS.property]; exact h16
    simp only [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
    congr 1
    rw [← getElem!_pos prover.guard4.SHIFTS.val _ hlt]
    have hg := guard4_shifts_get_fin ⟨(inactiveBit r).val, h16⟩
    simpa [hi2val] using hg
  rw [hi, bind_ok, hidx1, bind_ok, hi2, bind_ok, hidx2, bind_ok]
  simp only [lift, bind_ok]
  have hbit : UScalar.ofNatCore (r.val % 16) (by change r.val % 16 < 2 ^ 32; omega) =
      guardRowBit r := by
    apply UScalar.eq_of_val_eq; rfl
  simp only [hival, hbit, guardNativeInactive]
  congr 1
  simp [beq_iff_eq]

/-- Discharges `ActiveMasksMatch` for `B_guard4` whenever `c.inactive` matches the
fixed code's `guardNativeInactive` predicate (e.g. `issuedEarlyRecord`, `issuedTraceRecord`). -/
theorem activeMasksMatch_of_rows {Ch : Type} (R : GuardLibraryRows)
    (c : PTOP.GuardModel.Public Ch)
    (hc : ∀ (r : Usize) (hr : r.val < 1024),
      PTOP.GuardModel.inactive c ⟨r.val, hr⟩ ↔ guardNativeInactive r) :
    ActiveMasksMatch c
      (activeRowMasksV1 R.toPlatform R.toTryReserveContents R.toReserve72
        R.toSortTotal R.toSortRow R.toDedupTotal R.toDedupRow) := by
  intro r hr
  rw [activeRowMasksV1_eq_pinned R, guard4_inactive_pinned r hr]
  congr 1
  simp [hc r hr]

#print axioms activeRowMasksV1_eq_pinned
#print axioms dynamicActiveMasksMatchPinned_of_rows
#print axioms activeMasksMatch_of_rows

end PTOP.R2L.C
end
