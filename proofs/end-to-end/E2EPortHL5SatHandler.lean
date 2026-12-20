import E2EPortHL5SatPlan
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Runtime6
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

namespace Nine.Input
variable {n : Nine} (x : Input n)

theorem payer_check :
    processor.require_payer_and_system_program x.pa x.sy = .ok (.Ok ()) := by
  have h := x.paFlags
  have he := h.eqRow
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at he
  simp [processor.require_payer_and_system_program, h.id, h.loader, h.paSig, h.paWr,
    h.paEx, h.paOwn, h.syKey, h.syEx, h.sySig, h.syWr, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default, he, Aeneas.Std.bind_tc_eq, bind_ok]

private theorem finish_step {R A : Type} (a : A) (s : List (Entry R)) :
    (liftM (ok a) : Trace R A) s = .ok (a, s) := by
  change plain (ok a) s = _
  simp only [plain, bind_ok]

private theorem step {R A B : Type} (a : A) (f : A → Trace R B) (s : List (Entry R)) :
    (do let b ← liftM (ok a); f b) s = f a s := by
  change (do let (c, u) ← plain (ok a) s; f c u) = _
  simp only [plain, bind_tc_eq, bind_ok]

private theorem run_step {R A B : Type} (m : Trace R A) (f : A → Trace R B) (s t : List (Entry R))
    (a : A) (hm : m s = .ok (a, t)) :
    (do let b ← m; f b) s = f a t := by
  change (do let (c, u) ← m s; f c u) = _
  simp only [hm, bind_tc_eq, bind_ok]

structure Images (data : Slice U8) where
  init : state.PoolInitializationV1
  master : Array U8 384#usize
  lanes : alloc.vec.Vec (Array U8 768#usize)
  native : pair_forest.is_native_initialize_instruction_v1 data = .ok true
  decode : pair_forest.decode_forest_initialization_box_v1 data = .ok (.Ok init)
  count : x.accounts.len = pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT
  unique : processor.require_unique_accounts x.accounts = .ok (.Ok ())
  buildMaster : pair_forest.forest_master_image_box_v1 x.plan.expected_master init x.plan.master_bump =
    .ok (.Ok master)
  buildLanes : pair_forest.genesis_lane_images_v1 x.plan.expected_master x.plan.lane_bumps =
    .ok (.Ok lanes)

variable {data : Slice U8} (p : x.Addresses) (y : x.Images data)
include p y

theorem handler
    (hz : pair_forest.require_initialize_accounts_zeroed_v1 n.pool x.accounts n.created x.rent =
      .ok (.Ok ())) {log : List (Entry RS)}
    (hw : initializeWrites x.accounts n.created y.master y.lanes.deref (n.batch.entries n.jobs) =
      .ok (.Ok (), log)) :
    initializeTrace solana n.pool x.accounts data x.rent () [] = .ok ((.Ok (), ()), log) := by
  have hc : pair_forest.require_exact_account_count x.accounts
      pair_forest.POOL_V1_PAIR_FOREST_NATIVE_INITIALIZE_ACCOUNT_COUNT = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count, y.count]
  simp only [initializeTrace, y.native, step, ↓reduceIte, y.decode, core.result.Result.Insts.CoreOpsTry.branch,
    nativeInitializeTrace, hc, y.unique, x.paAt, x.syAt, x.payer_check, x.planner p,
    y.buildMaster, y.buildLanes]
  rw [run_step _ _ _ _ _ x.create_run]
  simp only [hz, step]
  rw [run_step _ _ _ _ _ hw]
  apply finish_step


omit p y in
private theorem emit_ok {R A B : Type} (a : A) (w : A → Entry R) (f : A → Trace R B) (s : List (Entry R)) :
    (do let b ← emit (ok a) w; f b) s = f a (s ++ [w a]) := by
  apply run_step
  simp only [emit, bind_ok]

omit p in
theorem writes
    (fit : pair_forest.initialize_writes_fit_v1 x.accounts n.created y.master y.lanes.deref =
      .ok (.Ok true))
    (wm : account_write.write_account_data_v1 x.ma 0#usize 384#usize y.master.to_slice = .ok (.Ok ()))
    (im : Fin 8 → Array U8 768#usize)
    (imageAt : ∀ i, Slice.index_usize y.lanes.deref (laneId i) = .ok (im i))
    (wl : ∀ i, account_write.write_account_data_v1 (x.la i) 0#usize 768#usize
      (im i).to_slice = .ok (.Ok ())) (pre : List (Entry RS)) :
    initializeWrites x.accounts n.created y.master y.lanes.deref pre =
      .ok (.Ok (), pre ++ [
        .WRITE x.ma 0#usize 384#usize y.master.to_slice (.Ok ()),
        .WRITE (x.la 0) 0#usize 768#usize (im 0).to_slice (.Ok ()),
        .WRITE (x.la 1) 0#usize 768#usize (im 1).to_slice (.Ok ()),
        .WRITE (x.la 2) 0#usize 768#usize (im 2).to_slice (.Ok ()),
        .WRITE (x.la 3) 0#usize 768#usize (im 3).to_slice (.Ok ()),
        .WRITE (x.la 4) 0#usize 768#usize (im 4).to_slice (.Ok ()),
        .WRITE (x.la 5) 0#usize 768#usize (im 5).to_slice (.Ok ()),
        .WRITE (x.la 6) 0#usize 768#usize (im 6).to_slice (.Ok ()),
        .WRITE (x.la 7) 0#usize 768#usize (im 7).to_slice (.Ok ())]) := by
  have a0 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 0#usize) = .ok (x.la 0) := (x.laneInput 0).entry
  have i0 : Slice.index_usize y.lanes.deref 0#usize = .ok (im 0) := imageAt 0
  have a1 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 1#usize) = .ok (x.la 1) := (x.laneInput 1).entry
  have i1 : Slice.index_usize y.lanes.deref 1#usize = .ok (im 1) := imageAt 1
  have a2 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 2#usize) = .ok (x.la 2) := (x.laneInput 2).entry
  have i2 : Slice.index_usize y.lanes.deref 2#usize = .ok (im 2) := imageAt 2
  have a3 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 3#usize) = .ok (x.la 3) := (x.laneInput 3).entry
  have i3 : Slice.index_usize y.lanes.deref 3#usize = .ok (im 3) := imageAt 3
  have a4 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 4#usize) = .ok (x.la 4) := (x.laneInput 4).entry
  have i4 : Slice.index_usize y.lanes.deref 4#usize = .ok (im 4) := imageAt 4
  have a5 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 5#usize) = .ok (x.la 5) := (x.laneInput 5).entry
  have i5 : Slice.index_usize y.lanes.deref 5#usize = .ok (im 5) := imageAt 5
  have a6 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 6#usize) = .ok (x.la 6) := (x.laneInput 6).entry
  have i6 : Slice.index_usize y.lanes.deref 6#usize = .ok (im 6) := imageAt 6
  have a7 : Slice.index_usize x.accounts (Std.Usize.wrapping_add
      pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX 7#usize) = .ok (x.la 7) := (x.laneInput 7).entry
  have i7 : Slice.index_usize y.lanes.deref 7#usize = .ok (im 7) := imageAt 7
  simp only [initializeWrites, fit, step, ↓reduceIte, x.masterInput.entry,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES,
    AspisE2E.LeafTreeCore.lane_bytes_const_768, lift, write, wm, emit_ok,
    a0,i0,a1,i1,a2,i2,a3,i3,a4,i4,a5,i5,a6,i6,a7,i7,wl, List.append_assoc, List.cons_append, List.nil_append]
  apply finish_step

#print axioms handler
#print axioms writes
end Nine.Input
end AspisE2E.PortH.L5.Sat
