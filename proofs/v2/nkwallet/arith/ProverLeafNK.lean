import AspisV2Prover.Funs
import AspisV2ProverPin8.Funs

/-!
# Unchanged V2-PIN-8 Prover Leaf Equalities (`ProverLeafNK`)

Proves `AspisV2ProverPin8.<f> = AspisV2Prover.<f>` bottom-up for all 1379 unchanged
functions reachable from the V2-PIN-8 prover entry points (88 affected defs excluded).
Each proof unfolds only the target definition and rewrites using its direct callees.
-/

namespace V2.NKWallet.Arith.ProverLeaf
open Aeneas Aeneas.Std AspisV2Prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem eq_Array_Insts_CoreCmpPartialEqArray {T : Type _} {U : Type _} : @AspisV2ProverPin8.Array.Insts.CoreCmpPartialEqArray T U = @AspisV2Prover.Array.Insts.CoreCmpPartialEqArray T U := by
  unfold AspisV2ProverPin8.Array.Insts.CoreCmpPartialEqArray AspisV2Prover.Array.Insts.CoreCmpPartialEqArray
  rfl
private theorem eq_Array_Insts_CoreCmpPartialEqArray_app {T : Type _} {U : Type _} (N : Std.Usize) (cmpPartialEqInst : core.cmp.PartialEq T U) : @AspisV2ProverPin8.Array.Insts.CoreCmpPartialEqArray T U N cmpPartialEqInst = @AspisV2Prover.Array.Insts.CoreCmpPartialEqArray T U N cmpPartialEqInst := congrFun (congrFun ((@eq_Array_Insts_CoreCmpPartialEqArray T U)) N) cmpPartialEqInst
private theorem eq_Array_Insts_CoreCmpPartialEqArray_app1 {T : Type _} {U : Type _} (N : Std.Usize) : @AspisV2ProverPin8.Array.Insts.CoreCmpPartialEqArray T U N = @AspisV2Prover.Array.Insts.CoreCmpPartialEqArray T U N := congrFun (@eq_Array_Insts_CoreCmpPartialEqArray T U) N

theorem eq_Array_Insts_CoreCmpEq {T : Type _} : @AspisV2ProverPin8.Array.Insts.CoreCmpEq T = @AspisV2Prover.Array.Insts.CoreCmpEq T := by
  unfold AspisV2ProverPin8.Array.Insts.CoreCmpEq AspisV2Prover.Array.Insts.CoreCmpEq
  try simp only [eq_Array_Insts_CoreCmpPartialEqArray_app, eq_Array_Insts_CoreCmpPartialEqArray_app1]
  try rfl
private theorem eq_Array_Insts_CoreCmpEq_app {T : Type _} (N : Std.Usize) (cmpEqInst : core.cmp.Eq T) : @AspisV2ProverPin8.Array.Insts.CoreCmpEq T N cmpEqInst = @AspisV2Prover.Array.Insts.CoreCmpEq T N cmpEqInst := congrFun (congrFun ((@eq_Array_Insts_CoreCmpEq T)) N) cmpEqInst
private theorem eq_Array_Insts_CoreCmpEq_app1 {T : Type _} (N : Std.Usize) : @AspisV2ProverPin8.Array.Insts.CoreCmpEq T N = @AspisV2Prover.Array.Insts.CoreCmpEq T N := congrFun (@eq_Array_Insts_CoreCmpEq T) N

theorem eq_Array_Insts_CoreCmpPartialOrdArray {T : Type _} : @AspisV2ProverPin8.Array.Insts.CoreCmpPartialOrdArray T = @AspisV2Prover.Array.Insts.CoreCmpPartialOrdArray T := by
  unfold AspisV2ProverPin8.Array.Insts.CoreCmpPartialOrdArray AspisV2Prover.Array.Insts.CoreCmpPartialOrdArray
  try simp only [eq_Array_Insts_CoreCmpPartialEqArray_app, eq_Array_Insts_CoreCmpPartialEqArray_app1]
  try rfl
private theorem eq_Array_Insts_CoreCmpPartialOrdArray_app {T : Type _} (N : Std.Usize) (cmpPartialOrdInst : core.cmp.PartialOrd T T) : @AspisV2ProverPin8.Array.Insts.CoreCmpPartialOrdArray T N cmpPartialOrdInst = @AspisV2Prover.Array.Insts.CoreCmpPartialOrdArray T N cmpPartialOrdInst := congrFun (congrFun ((@eq_Array_Insts_CoreCmpPartialOrdArray T)) N) cmpPartialOrdInst
private theorem eq_Array_Insts_CoreCmpPartialOrdArray_app1 {T : Type _} (N : Std.Usize) : @AspisV2ProverPin8.Array.Insts.CoreCmpPartialOrdArray T N = @AspisV2Prover.Array.Insts.CoreCmpPartialOrdArray T N := congrFun (@eq_Array_Insts_CoreCmpPartialOrdArray T) N

theorem eq_Array_Insts_CoreCmpOrd {T : Type _} : @AspisV2ProverPin8.Array.Insts.CoreCmpOrd T = @AspisV2Prover.Array.Insts.CoreCmpOrd T := by
  unfold AspisV2ProverPin8.Array.Insts.CoreCmpOrd AspisV2Prover.Array.Insts.CoreCmpOrd
  try simp only [eq_Array_Insts_CoreCmpEq_app, eq_Array_Insts_CoreCmpEq_app1, eq_Array_Insts_CoreCmpPartialOrdArray_app, eq_Array_Insts_CoreCmpPartialOrdArray_app1]
  try rfl
private theorem eq_Array_Insts_CoreCmpOrd_app {T : Type _} (N : Std.Usize) (cmpOrdInst : core.cmp.Ord T) : @AspisV2ProverPin8.Array.Insts.CoreCmpOrd T N cmpOrdInst = @AspisV2Prover.Array.Insts.CoreCmpOrd T N cmpOrdInst := congrFun (congrFun ((@eq_Array_Insts_CoreCmpOrd T)) N) cmpOrdInst
private theorem eq_Array_Insts_CoreCmpOrd_app1 {T : Type _} (N : Std.Usize) : @AspisV2ProverPin8.Array.Insts.CoreCmpOrd T N = @AspisV2Prover.Array.Insts.CoreCmpOrd T N := congrFun (@eq_Array_Insts_CoreCmpOrd T) N

theorem eq_Array_Insts_ZeroizeZeroize {Z : Type _} : @AspisV2ProverPin8.Array.Insts.ZeroizeZeroize Z = @AspisV2Prover.Array.Insts.ZeroizeZeroize Z := by
  unfold AspisV2ProverPin8.Array.Insts.ZeroizeZeroize AspisV2Prover.Array.Insts.ZeroizeZeroize
  rfl
private theorem eq_Array_Insts_ZeroizeZeroize_app {Z : Type _} (N : Std.Usize) (ZeroizeInst : zeroize.Zeroize Z) : @AspisV2ProverPin8.Array.Insts.ZeroizeZeroize Z N ZeroizeInst = @AspisV2Prover.Array.Insts.ZeroizeZeroize Z N ZeroizeInst := congrFun (congrFun ((@eq_Array_Insts_ZeroizeZeroize Z)) N) ZeroizeInst
private theorem eq_Array_Insts_ZeroizeZeroize_app1 {Z : Type _} (N : Std.Usize) : @AspisV2ProverPin8.Array.Insts.ZeroizeZeroize Z N = @AspisV2Prover.Array.Insts.ZeroizeZeroize Z N := congrFun (@eq_Array_Insts_ZeroizeZeroize Z) N

theorem eq_Box_Insts_CoreFmtDebug {T : Type _} : @AspisV2ProverPin8.Box.Insts.CoreFmtDebug T = @AspisV2Prover.Box.Insts.CoreFmtDebug T := by
  unfold AspisV2ProverPin8.Box.Insts.CoreFmtDebug AspisV2Prover.Box.Insts.CoreFmtDebug
  rfl
private theorem eq_Box_Insts_CoreFmtDebug_app {T : Type _} (A : Type _) (corefmtDebugInst : core.fmt.Debug T) : @AspisV2ProverPin8.Box.Insts.CoreFmtDebug T A corefmtDebugInst = @AspisV2Prover.Box.Insts.CoreFmtDebug T A corefmtDebugInst := congrFun (congrFun ((@eq_Box_Insts_CoreFmtDebug T)) A) corefmtDebugInst
private theorem eq_Box_Insts_CoreFmtDebug_app1 {T : Type _} (A : Type _) : @AspisV2ProverPin8.Box.Insts.CoreFmtDebug T A = @AspisV2Prover.Box.Insts.CoreFmtDebug T A := congrFun (@eq_Box_Insts_CoreFmtDebug T) A

theorem eq_Pair_Insts_CoreCmpPartialEqPair {U : Type _} {T : Type _} : @AspisV2ProverPin8.Pair.Insts.CoreCmpPartialEqPair U T = @AspisV2Prover.Pair.Insts.CoreCmpPartialEqPair U T := by
  unfold AspisV2ProverPin8.Pair.Insts.CoreCmpPartialEqPair AspisV2Prover.Pair.Insts.CoreCmpPartialEqPair
  rfl
private theorem eq_Pair_Insts_CoreCmpPartialEqPair_app {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U) (cmpPartialEqInst1 : core.cmp.PartialEq T T) : @AspisV2ProverPin8.Pair.Insts.CoreCmpPartialEqPair U T cmpPartialEqInst cmpPartialEqInst1 = @AspisV2Prover.Pair.Insts.CoreCmpPartialEqPair U T cmpPartialEqInst cmpPartialEqInst1 := congrFun (congrFun ((@eq_Pair_Insts_CoreCmpPartialEqPair U T)) cmpPartialEqInst) cmpPartialEqInst1
private theorem eq_Pair_Insts_CoreCmpPartialEqPair_app1 {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U) : @AspisV2ProverPin8.Pair.Insts.CoreCmpPartialEqPair U T cmpPartialEqInst = @AspisV2Prover.Pair.Insts.CoreCmpPartialEqPair U T cmpPartialEqInst := congrFun (@eq_Pair_Insts_CoreCmpPartialEqPair U T) cmpPartialEqInst

theorem eq_Pair_Insts_CoreCmpEq {U : Type _} {T : Type _} : @AspisV2ProverPin8.Pair.Insts.CoreCmpEq U T = @AspisV2Prover.Pair.Insts.CoreCmpEq U T := by
  unfold AspisV2ProverPin8.Pair.Insts.CoreCmpEq AspisV2Prover.Pair.Insts.CoreCmpEq
  try simp only [eq_Pair_Insts_CoreCmpPartialEqPair_app, eq_Pair_Insts_CoreCmpPartialEqPair_app1]
  try rfl
private theorem eq_Pair_Insts_CoreCmpEq_app {U : Type _} {T : Type _} (cmpEqInst : core.cmp.Eq U) (cmpEqInst1 : core.cmp.Eq T) : @AspisV2ProverPin8.Pair.Insts.CoreCmpEq U T cmpEqInst cmpEqInst1 = @AspisV2Prover.Pair.Insts.CoreCmpEq U T cmpEqInst cmpEqInst1 := congrFun (congrFun ((@eq_Pair_Insts_CoreCmpEq U T)) cmpEqInst) cmpEqInst1
private theorem eq_Pair_Insts_CoreCmpEq_app1 {U : Type _} {T : Type _} (cmpEqInst : core.cmp.Eq U) : @AspisV2ProverPin8.Pair.Insts.CoreCmpEq U T cmpEqInst = @AspisV2Prover.Pair.Insts.CoreCmpEq U T cmpEqInst := congrFun (@eq_Pair_Insts_CoreCmpEq U T) cmpEqInst

theorem eq_Pair_Insts_CoreCmpPartialOrdPair {U : Type _} {T : Type _} : @AspisV2ProverPin8.Pair.Insts.CoreCmpPartialOrdPair U T = @AspisV2Prover.Pair.Insts.CoreCmpPartialOrdPair U T := by
  unfold AspisV2ProverPin8.Pair.Insts.CoreCmpPartialOrdPair AspisV2Prover.Pair.Insts.CoreCmpPartialOrdPair
  try simp only [eq_Pair_Insts_CoreCmpPartialEqPair_app, eq_Pair_Insts_CoreCmpPartialEqPair_app1]
  try rfl
private theorem eq_Pair_Insts_CoreCmpPartialOrdPair_app {U : Type _} {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd U U) (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) : @AspisV2ProverPin8.Pair.Insts.CoreCmpPartialOrdPair U T cmpPartialOrdInst cmpPartialOrdInst1 = @AspisV2Prover.Pair.Insts.CoreCmpPartialOrdPair U T cmpPartialOrdInst cmpPartialOrdInst1 := congrFun (congrFun ((@eq_Pair_Insts_CoreCmpPartialOrdPair U T)) cmpPartialOrdInst) cmpPartialOrdInst1
private theorem eq_Pair_Insts_CoreCmpPartialOrdPair_app1 {U : Type _} {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd U U) : @AspisV2ProverPin8.Pair.Insts.CoreCmpPartialOrdPair U T cmpPartialOrdInst = @AspisV2Prover.Pair.Insts.CoreCmpPartialOrdPair U T cmpPartialOrdInst := congrFun (@eq_Pair_Insts_CoreCmpPartialOrdPair U T) cmpPartialOrdInst

theorem eq_Pair_Insts_CoreCmpOrd {U : Type _} {T : Type _} : @AspisV2ProverPin8.Pair.Insts.CoreCmpOrd U T = @AspisV2Prover.Pair.Insts.CoreCmpOrd U T := by
  unfold AspisV2ProverPin8.Pair.Insts.CoreCmpOrd AspisV2Prover.Pair.Insts.CoreCmpOrd
  try simp only [eq_Pair_Insts_CoreCmpEq_app, eq_Pair_Insts_CoreCmpEq_app1, eq_Pair_Insts_CoreCmpPartialOrdPair_app, eq_Pair_Insts_CoreCmpPartialOrdPair_app1]
  try rfl
private theorem eq_Pair_Insts_CoreCmpOrd_app {U : Type _} {T : Type _} (cmpOrdInst : core.cmp.Ord U) (cmpOrdInst1 : core.cmp.Ord T) : @AspisV2ProverPin8.Pair.Insts.CoreCmpOrd U T cmpOrdInst cmpOrdInst1 = @AspisV2Prover.Pair.Insts.CoreCmpOrd U T cmpOrdInst cmpOrdInst1 := congrFun (congrFun ((@eq_Pair_Insts_CoreCmpOrd U T)) cmpOrdInst) cmpOrdInst1
private theorem eq_Pair_Insts_CoreCmpOrd_app1 {U : Type _} {T : Type _} (cmpOrdInst : core.cmp.Ord U) : @AspisV2ProverPin8.Pair.Insts.CoreCmpOrd U T cmpOrdInst = @AspisV2Prover.Pair.Insts.CoreCmpOrd U T cmpOrdInst := congrFun (@eq_Pair_Insts_CoreCmpOrd U T) cmpOrdInst

theorem eq_Slice_Insts_CoreFmtDebug {T : Type _} : @AspisV2ProverPin8.Slice.Insts.CoreFmtDebug T = @AspisV2Prover.Slice.Insts.CoreFmtDebug T := by
  unfold AspisV2ProverPin8.Slice.Insts.CoreFmtDebug AspisV2Prover.Slice.Insts.CoreFmtDebug
  rfl
private theorem eq_Slice_Insts_CoreFmtDebug_app {T : Type _} (DebugInst : core.fmt.Debug T) : @AspisV2ProverPin8.Slice.Insts.CoreFmtDebug T DebugInst = @AspisV2Prover.Slice.Insts.CoreFmtDebug T DebugInst := congrFun ((@eq_Slice_Insts_CoreFmtDebug T)) DebugInst

theorem eq_U8_Insts_ZeroizeDefaultIsZeroes : AspisV2ProverPin8.U8.Insts.ZeroizeDefaultIsZeroes = AspisV2Prover.U8.Insts.ZeroizeDefaultIsZeroes := by
  unfold AspisV2ProverPin8.U8.Insts.ZeroizeDefaultIsZeroes AspisV2Prover.U8.Insts.ZeroizeDefaultIsZeroes
  rfl

theorem eq_alloc_alloc_Global_Insts_CoreAllocAllocatorClone : AspisV2ProverPin8.alloc.alloc.Global.Insts.CoreAllocAllocatorClone = AspisV2Prover.alloc.alloc.Global.Insts.CoreAllocAllocatorClone := by
  unfold AspisV2ProverPin8.alloc.alloc.Global.Insts.CoreAllocAllocatorClone AspisV2Prover.alloc.alloc.Global.Insts.CoreAllocAllocatorClone
  rfl

theorem eq_aspis_core_digest_Digest32_digest_into_default {Self : Type _} : @AspisV2ProverPin8.aspis_core.digest.Digest32.digest_into.default Self = @AspisV2Prover.aspis_core.digest.Digest32.digest_into.default Self := by
  unfold AspisV2ProverPin8.aspis_core.digest.Digest32.digest_into.default AspisV2Prover.aspis_core.digest.Digest32.digest_into.default
  rfl
private theorem eq_aspis_core_digest_Digest32_digest_into_default_app {Self : Type _} (Digest32Inst : aspis_core.digest.Digest32 Self) (self : Self) (parts : Slice (Slice Std.U8)) (out : Array Std.U8 32#usize) : @AspisV2ProverPin8.aspis_core.digest.Digest32.digest_into.default Self Digest32Inst self parts out = @AspisV2Prover.aspis_core.digest.Digest32.digest_into.default Self Digest32Inst self parts out := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_core_digest_Digest32_digest_into_default Self)) Digest32Inst) self) parts) out
private theorem eq_aspis_core_digest_Digest32_digest_into_default_app1 {Self : Type _} (Digest32Inst : aspis_core.digest.Digest32 Self) : @AspisV2ProverPin8.aspis_core.digest.Digest32.digest_into.default Self Digest32Inst = @AspisV2Prover.aspis_core.digest.Digest32.digest_into.default Self Digest32Inst := congrFun (@eq_aspis_core_digest_Digest32_digest_into_default Self) Digest32Inst

theorem eq_aspis_core_field_CM31_ONE : AspisV2ProverPin8.aspis_core.field.CM31.ONE = AspisV2Prover.aspis_core.field.CM31.ONE := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.ONE AspisV2Prover.aspis_core.field.CM31.ONE
  rfl

theorem eq_aspis_core_field_P : AspisV2ProverPin8.aspis_core.field.P = AspisV2Prover.aspis_core.field.P := by
  unfold AspisV2ProverPin8.aspis_core.field.P AspisV2Prover.aspis_core.field.P
  rfl

theorem eq_aspis_core_field_M31_add : AspisV2ProverPin8.aspis_core.field.M31.add = AspisV2Prover.aspis_core.field.M31.add := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.add AspisV2Prover.aspis_core.field.M31.add
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_CM31_add : AspisV2ProverPin8.aspis_core.field.CM31.add = AspisV2Prover.aspis_core.field.CM31.add := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.add AspisV2Prover.aspis_core.field.CM31.add
  try simp only [eq_aspis_core_field_M31_add]
  try rfl

theorem eq_aspis_core_field_reduce_u64 : AspisV2ProverPin8.aspis_core.field.reduce_u64 = AspisV2Prover.aspis_core.field.reduce_u64 := by
  unfold AspisV2ProverPin8.aspis_core.field.reduce_u64 AspisV2Prover.aspis_core.field.reduce_u64
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_M31_mul : AspisV2ProverPin8.aspis_core.field.M31.mul = AspisV2Prover.aspis_core.field.M31.mul := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.mul AspisV2Prover.aspis_core.field.M31.mul
  try simp only [eq_aspis_core_field_reduce_u64]
  try rfl

theorem eq_aspis_core_field_M31_reduce_u64 : AspisV2ProverPin8.aspis_core.field.M31.reduce_u64 = AspisV2Prover.aspis_core.field.M31.reduce_u64 := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.reduce_u64 AspisV2Prover.aspis_core.field.M31.reduce_u64
  try simp only [eq_aspis_core_field_reduce_u64]
  try rfl

theorem eq_aspis_core_field_M31_sub : AspisV2ProverPin8.aspis_core.field.M31.sub = AspisV2Prover.aspis_core.field.M31.sub := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.sub AspisV2Prover.aspis_core.field.M31.sub
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_CM31_mul : AspisV2ProverPin8.aspis_core.field.CM31.mul = AspisV2Prover.aspis_core.field.CM31.mul := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.mul AspisV2Prover.aspis_core.field.CM31.mul
  try simp only [eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_reduce_u64, eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_aspis_core_field_CM31_new : AspisV2ProverPin8.aspis_core.field.CM31.new = AspisV2Prover.aspis_core.field.CM31.new := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.new AspisV2Prover.aspis_core.field.CM31.new
  rfl

theorem eq_aspis_core_field_M31_double : AspisV2ProverPin8.aspis_core.field.M31.double = AspisV2Prover.aspis_core.field.M31.double := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.double AspisV2Prover.aspis_core.field.M31.double
  try simp only [eq_aspis_core_field_M31_add]
  try rfl

theorem eq_aspis_core_field_CM31_square : AspisV2ProverPin8.aspis_core.field.CM31.square = AspisV2Prover.aspis_core.field.CM31.square := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.square AspisV2Prover.aspis_core.field.CM31.square
  try simp only [eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_reduce_u64, eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_CM31_pow_loop_body : AspisV2ProverPin8.aspis_core.field.CM31.pow_loop.body = AspisV2Prover.aspis_core.field.CM31.pow_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.pow_loop.body AspisV2Prover.aspis_core.field.CM31.pow_loop.body
  try simp only [eq_aspis_core_field_CM31_mul, eq_aspis_core_field_CM31_square]
  try rfl

theorem eq_aspis_core_field_CM31_pow_loop : AspisV2ProverPin8.aspis_core.field.CM31.pow_loop = AspisV2Prover.aspis_core.field.CM31.pow_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.pow_loop AspisV2Prover.aspis_core.field.CM31.pow_loop
  try simp only [eq_aspis_core_field_CM31_pow_loop_body]
  try rfl

theorem eq_aspis_core_field_CM31_pow : AspisV2ProverPin8.aspis_core.field.CM31.pow = AspisV2Prover.aspis_core.field.CM31.pow := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.pow AspisV2Prover.aspis_core.field.CM31.pow
  try simp only [eq_aspis_core_field_CM31_ONE, eq_aspis_core_field_CM31_pow_loop]
  try rfl

theorem eq_aspis_core_field_CM31_sub : AspisV2ProverPin8.aspis_core.field.CM31.sub = AspisV2Prover.aspis_core.field.CM31.sub := by
  unfold AspisV2ProverPin8.aspis_core.field.CM31.sub AspisV2Prover.aspis_core.field.CM31.sub
  try simp only [eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_aspis_core_field_M31_ONE : AspisV2ProverPin8.aspis_core.field.M31.ONE = AspisV2Prover.aspis_core.field.M31.ONE := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.ONE AspisV2Prover.aspis_core.field.M31.ONE
  rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_ONE : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ONE = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ONE := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ONE AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ONE
  try simp only [eq_aspis_core_field_M31_ONE]
  try rfl

theorem eq_aspis_core_field_M31_ZERO : AspisV2ProverPin8.aspis_core.field.M31.ZERO = AspisV2Prover.aspis_core.field.M31.ZERO := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.ZERO AspisV2Prover.aspis_core.field.M31.ZERO
  rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_ZERO : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ZERO = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ZERO := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ZERO AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.ZERO
  try simp only [eq_aspis_core_field_M31_ZERO]
  try rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_add : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.add = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.add := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.add AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.add
  try simp only [eq_aspis_core_field_M31_add]
  try rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_from_m31 : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31 = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31 AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_mul : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.mul = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.mul := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.mul AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.mul
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_aspis_core_field_M31_neg : AspisV2ProverPin8.aspis_core.field.M31.neg = AspisV2Prover.aspis_core.field.M31.neg := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.neg AspisV2Prover.aspis_core.field.M31.neg
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_neg : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.neg = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.neg := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.neg AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.neg
  try simp only [eq_aspis_core_field_M31_neg]
  try rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_sub : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.sub = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.sub := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.sub AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.sub
  try simp only [eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31_eq : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq = AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  rfl

theorem eq_aspis_core_field_M31_pow_loop_body : AspisV2ProverPin8.aspis_core.field.M31.pow_loop.body = AspisV2Prover.aspis_core.field.M31.pow_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.pow_loop.body AspisV2Prover.aspis_core.field.M31.pow_loop.body
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_aspis_core_field_M31_pow_loop : AspisV2ProverPin8.aspis_core.field.M31.pow_loop = AspisV2Prover.aspis_core.field.M31.pow_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.pow_loop AspisV2Prover.aspis_core.field.M31.pow_loop
  try simp only [eq_aspis_core_field_M31_pow_loop_body]
  try rfl

theorem eq_aspis_core_field_M31_pow : AspisV2ProverPin8.aspis_core.field.M31.pow = AspisV2Prover.aspis_core.field.M31.pow := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.pow AspisV2Prover.aspis_core.field.M31.pow
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_pow_loop]
  try rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_try_inv : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.try_inv = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.try_inv := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.try_inv AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.try_inv
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31_eq, eq_aspis_core_field_M31_ZERO, eq_aspis_core_field_M31_pow, eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_core_field_M31_Insts_CoreCmpEq_assert_fields_are_eq : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpEq.assert_fields_are_eq = AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpEq.assert_fields_are_eq := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpEq.assert_fields_are_eq AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

theorem eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31 : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 = AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpPartialEqM31
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31_eq]
  try rfl

theorem eq_aspis_core_field_M31_Insts_CoreCmpEq : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpEq = AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpEq := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCmpEq AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpEq
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpEq_assert_fields_are_eq, eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31]
  try rfl

theorem eq_aspis_core_field_M31_Insts_CoreCloneClone_clone : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCloneClone.clone = AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone.clone := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCloneClone.clone AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone.clone
  rfl

theorem eq_aspis_core_field_M31_Insts_CoreCloneClone : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCloneClone = AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreCloneClone AspisV2Prover.aspis_core.field.M31.Insts.CoreCloneClone
  try simp only [eq_aspis_core_field_M31_Insts_CoreCloneClone_clone]
  try rfl

theorem eq_aspis_core_field_M31_Insts_CoreMarkerCopy : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreMarkerCopy = AspisV2Prover.aspis_core.field.M31.Insts.CoreMarkerCopy := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreMarkerCopy AspisV2Prover.aspis_core.field.M31.Insts.CoreMarkerCopy
  try simp only [eq_aspis_core_field_M31_Insts_CoreCloneClone]
  try rfl

theorem eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField : AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField = AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField AspisV2Prover.aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_ONE, eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_ZERO, eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_add, eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_from_m31, eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_mul, eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_neg, eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_sub, eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_try_inv, eq_aspis_core_field_M31_Insts_CoreCmpEq, eq_aspis_core_field_M31_Insts_CoreMarkerCopy]
  try rfl

theorem eq_aspis_core_field_M31_Insts_CoreFmtDebug_fmt : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug.fmt = AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug.fmt := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug.fmt AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug.fmt
  rfl

theorem eq_aspis_core_field_M31_Insts_CoreFmtDebug : AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug = AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug := by
  unfold AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug
  try simp only [eq_aspis_core_field_M31_Insts_CoreFmtDebug_fmt]
  try rfl

theorem eq_aspis_core_field_QM31_ZERO : AspisV2ProverPin8.aspis_core.field.QM31.ZERO = AspisV2Prover.aspis_core.field.QM31.ZERO := by
  unfold AspisV2ProverPin8.aspis_core.field.QM31.ZERO AspisV2Prover.aspis_core.field.QM31.ZERO
  rfl

theorem eq_aspis_core_field_QM31_add : AspisV2ProverPin8.aspis_core.field.QM31.add = AspisV2Prover.aspis_core.field.QM31.add := by
  unfold AspisV2ProverPin8.aspis_core.field.QM31.add AspisV2Prover.aspis_core.field.QM31.add
  try simp only [eq_aspis_core_field_CM31_add]
  try rfl

theorem eq_aspis_core_field_QM31_sub : AspisV2ProverPin8.aspis_core.field.QM31.sub = AspisV2Prover.aspis_core.field.QM31.sub := by
  unfold AspisV2ProverPin8.aspis_core.field.QM31.sub AspisV2Prover.aspis_core.field.QM31.sub
  try simp only [eq_aspis_core_field_CM31_sub]
  try rfl

theorem eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone_clone : AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCloneClone.clone = AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCloneClone.clone := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCloneClone.clone AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCloneClone.clone
  rfl

theorem eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone : AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCloneClone = AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCloneClone := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCloneClone AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCloneClone
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone_clone]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic.eq
  rfl

theorem eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic_eq : AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq = AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic.eq
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq]
  try rfl

theorem eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic : AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic = AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic AspisV2Prover.aspis_core.field.decic.Decic.Insts.CoreCmpPartialEqDecic
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic_eq]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_ONE : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ONE = AspisV2Prover.aspis_core.field.quintic.Quintic.ONE := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ONE AspisV2Prover.aspis_core.field.quintic.Quintic.ONE
  rfl

theorem eq_aspis_core_field_quintic_Quintic_ZERO : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO = AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO
  rfl

theorem eq_aspis_core_field_decic_Decic_ONE : AspisV2ProverPin8.aspis_core.field.decic.Decic.ONE = AspisV2Prover.aspis_core.field.decic.Decic.ONE := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.ONE AspisV2Prover.aspis_core.field.decic.Decic.ONE
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_aspis_core_field_decic_Decic_ZERO : AspisV2ProverPin8.aspis_core.field.decic.Decic.ZERO = AspisV2Prover.aspis_core.field.decic.Decic.ZERO := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.ZERO AspisV2Prover.aspis_core.field.decic.Decic.ZERO
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_aspis_core_field_quintic_P_U32 : AspisV2ProverPin8.aspis_core.field.quintic.P_U32 = AspisV2Prover.aspis_core.field.quintic.P_U32 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.P_U32 AspisV2Prover.aspis_core.field.quintic.P_U32
  rfl

theorem eq_aspis_core_field_quintic_Quintic_add_loop_body : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop.body = AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop.body AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop.body
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_add_loop : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop = AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_loop AspisV2Prover.aspis_core.field.quintic.Quintic.add_loop
  try simp only [eq_aspis_core_field_quintic_Quintic_add_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_add : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add = AspisV2Prover.aspis_core.field.quintic.Quintic.add := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add AspisV2Prover.aspis_core.field.quintic.Quintic.add
  try simp only [eq_aspis_core_field_quintic_Quintic_add_loop]
  try rfl

theorem eq_aspis_core_field_decic_Decic_add : AspisV2ProverPin8.aspis_core.field.decic.Decic.add = AspisV2Prover.aspis_core.field.decic.Decic.add := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.add AspisV2Prover.aspis_core.field.decic.Decic.add
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_core_field_decic_Decic_add_f : AspisV2ProverPin8.aspis_core.field.decic.Decic.add_f = AspisV2Prover.aspis_core.field.decic.Decic.add_f := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.add_f AspisV2Prover.aspis_core.field.decic.Decic.add_f
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_double : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.double = AspisV2Prover.aspis_core.field.quintic.Quintic.double := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.double AspisV2Prover.aspis_core.field.quintic.Quintic.double
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_core_field_decic_Decic_double : AspisV2ProverPin8.aspis_core.field.decic.Decic.double = AspisV2Prover.aspis_core.field.decic.Decic.double := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.double AspisV2Prover.aspis_core.field.decic.Decic.double
  try simp only [eq_aspis_core_field_quintic_Quintic_double]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_from_limbs : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.from_limbs = AspisV2Prover.aspis_core.field.quintic.Quintic.from_limbs := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.from_limbs AspisV2Prover.aspis_core.field.quintic.Quintic.from_limbs
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_from_le_bytes : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.from_le_bytes = AspisV2Prover.aspis_core.field.quintic.Quintic.from_le_bytes := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.from_le_bytes AspisV2Prover.aspis_core.field.quintic.Quintic.from_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_from_limbs]
  try rfl

theorem eq_aspis_core_field_decic_Decic_from_le_bytes : AspisV2ProverPin8.aspis_core.field.decic.Decic.from_le_bytes = AspisV2Prover.aspis_core.field.decic.Decic.from_le_bytes := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.from_le_bytes AspisV2Prover.aspis_core.field.decic.Decic.from_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_from_le_bytes]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_from_m31 : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.from_m31 = AspisV2Prover.aspis_core.field.quintic.Quintic.from_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.from_m31 AspisV2Prover.aspis_core.field.quintic.Quintic.from_m31
  rfl

theorem eq_aspis_core_field_decic_Decic_from_m31 : AspisV2ProverPin8.aspis_core.field.decic.Decic.from_m31 = AspisV2Prover.aspis_core.field.decic.Decic.from_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.from_m31 AspisV2Prover.aspis_core.field.decic.Decic.from_m31
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_from_m31]
  try rfl

theorem eq_aspis_core_field_quintic_P_U64 : AspisV2ProverPin8.aspis_core.field.quintic.P_U64 = AspisV2Prover.aspis_core.field.quintic.P_U64 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.P_U64 AspisV2Prover.aspis_core.field.quintic.P_U64
  rfl

theorem eq_aspis_core_field_decic_Decic_mul_OFF128 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF128 = AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF128 := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF128 AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF128
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_OFF64 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF64 = AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF64 := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul.OFF64 AspisV2Prover.aspis_core.field.decic.Decic.mul.OFF64
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_quintic_fold_m31 : AspisV2ProverPin8.aspis_core.field.quintic.fold_m31 = AspisV2Prover.aspis_core.field.quintic.fold_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.fold_m31 AspisV2Prover.aspis_core.field.quintic.fold_m31
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul_raw : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_raw = AspisV2Prover.aspis_core.field.quintic.Quintic.mul_raw := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_raw AspisV2Prover.aspis_core.field.quintic.Quintic.mul_raw
  try simp only [eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_quintic_red1 : AspisV2ProverPin8.aspis_core.field.quintic.red1 = AspisV2Prover.aspis_core.field.quintic.red1 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.red1 AspisV2Prover.aspis_core.field.quintic.red1
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul = AspisV2Prover.aspis_core.field.decic.Decic.mul := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul AspisV2Prover.aspis_core.field.decic.Decic.mul
  try simp only [eq_aspis_core_field_decic_Decic_mul_OFF128, eq_aspis_core_field_decic_Decic_mul_OFF64, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_add_OFF128 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF128 = AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF128 := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF128 AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF128
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_add_OFF64 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF64 = AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF64 := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add.OFF64 AspisV2Prover.aspis_core.field.decic.Decic.mul_add.OFF64
  try simp only [eq_aspis_core_field_quintic_P_U64]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_add : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add = AspisV2Prover.aspis_core.field.decic.Decic.mul_add := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_add AspisV2Prover.aspis_core.field.decic.Decic.mul_add
  try simp only [eq_aspis_core_field_decic_Decic_mul_add_OFF128, eq_aspis_core_field_decic_Decic_mul_add_OFF64, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul = AspisV2Prover.aspis_core.field.quintic.Quintic.mul := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul AspisV2Prover.aspis_core.field.quintic.Quintic.mul
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_f : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_f = AspisV2Prover.aspis_core.field.decic.Decic.mul_f := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_f AspisV2Prover.aspis_core.field.decic.Decic.mul_f
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul_add : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_add = AspisV2Prover.aspis_core.field.quintic.Quintic.mul_add := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_add AspisV2Prover.aspis_core.field.quintic.Quintic.mul_add
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_f_add : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_f_add = AspisV2Prover.aspis_core.field.decic.Decic.mul_f_add := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_f_add AspisV2Prover.aspis_core.field.decic.Decic.mul_f_add
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_add]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_mul_m31 : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 = AspisV2Prover.aspis_core.field.quintic.Quintic.mul_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 AspisV2Prover.aspis_core.field.quintic.Quintic.mul_m31
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_decic_Decic_mul_m31 : AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31 = AspisV2Prover.aspis_core.field.decic.Decic.mul_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31 AspisV2Prover.aspis_core.field.decic.Decic.mul_m31
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_aspis_core_field_decic_Decic_new : AspisV2ProverPin8.aspis_core.field.decic.Decic.new = AspisV2Prover.aspis_core.field.decic.Decic.new := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.new AspisV2Prover.aspis_core.field.decic.Decic.new
  rfl

theorem eq_aspis_core_field_quintic_Quintic_sub_loop_body : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.sub_loop.body = AspisV2Prover.aspis_core.field.quintic.Quintic.sub_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.sub_loop.body AspisV2Prover.aspis_core.field.quintic.Quintic.sub_loop.body
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_sub_loop : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.sub_loop = AspisV2Prover.aspis_core.field.quintic.Quintic.sub_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.sub_loop AspisV2Prover.aspis_core.field.quintic.Quintic.sub_loop
  try simp only [eq_aspis_core_field_quintic_Quintic_sub_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_sub : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.sub = AspisV2Prover.aspis_core.field.quintic.Quintic.sub := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.sub AspisV2Prover.aspis_core.field.quintic.Quintic.sub
  try simp only [eq_aspis_core_field_quintic_Quintic_sub_loop]
  try rfl

theorem eq_aspis_core_field_decic_Decic_sub : AspisV2ProverPin8.aspis_core.field.decic.Decic.sub = AspisV2Prover.aspis_core.field.decic.Decic.sub := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.sub AspisV2Prover.aspis_core.field.decic.Decic.sub
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_write_le_bytes : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.write_le_bytes = AspisV2Prover.aspis_core.field.quintic.Quintic.write_le_bytes := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.write_le_bytes AspisV2Prover.aspis_core.field.quintic.Quintic.write_le_bytes
  rfl

theorem eq_aspis_core_field_quintic_Quintic_to_le_bytes : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.to_le_bytes = AspisV2Prover.aspis_core.field.quintic.Quintic.to_le_bytes := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.to_le_bytes AspisV2Prover.aspis_core.field.quintic.Quintic.to_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_write_le_bytes]
  try rfl

theorem eq_aspis_core_field_decic_Decic_to_le_bytes : AspisV2ProverPin8.aspis_core.field.decic.Decic.to_le_bytes = AspisV2Prover.aspis_core.field.decic.Decic.to_le_bytes := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.to_le_bytes AspisV2Prover.aspis_core.field.decic.Decic.to_le_bytes
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_M : AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f.M = AspisV2Prover.aspis_core.field.quintic.gamma_sample_f.M := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f.M AspisV2Prover.aspis_core.field.quintic.gamma_sample_f.M
  rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop0_body : AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop0.body = AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop0.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop0.body AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_M]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop0 : AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop0 = AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop0 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop0 AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop0
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_loop0_body]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop1_body : AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop1.body = AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop1.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop1.body AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_M]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f_loop1 : AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop1 = AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop1 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f_loop1 AspisV2Prover.aspis_core.field.quintic.gamma_sample_f_loop1
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_loop1_body]
  try rfl

theorem eq_aspis_core_field_quintic_gamma_sample_f : AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f = AspisV2Prover.aspis_core.field.quintic.gamma_sample_f := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.gamma_sample_f AspisV2Prover.aspis_core.field.quintic.gamma_sample_f
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f_M, eq_aspis_core_field_quintic_gamma_sample_f_loop0, eq_aspis_core_field_quintic_gamma_sample_f_loop1]
  try rfl

theorem eq_aspis_core_field_quintic_ordinary_sample_f_M : AspisV2ProverPin8.aspis_core.field.quintic.ordinary_sample_f.M = AspisV2Prover.aspis_core.field.quintic.ordinary_sample_f.M := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.ordinary_sample_f.M AspisV2Prover.aspis_core.field.quintic.ordinary_sample_f.M
  rfl

theorem eq_aspis_core_field_quintic_ordinary_sample_f : AspisV2ProverPin8.aspis_core.field.quintic.ordinary_sample_f = AspisV2Prover.aspis_core.field.quintic.ordinary_sample_f := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.ordinary_sample_f AspisV2Prover.aspis_core.field.quintic.ordinary_sample_f
  try simp only [eq_aspis_core_field_quintic_ordinary_sample_f_M]
  try rfl

theorem eq_aspis_core_field_decic_gamma_sample_g : AspisV2ProverPin8.aspis_core.field.decic.gamma_sample_g = AspisV2Prover.aspis_core.field.decic.gamma_sample_g := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.gamma_sample_g AspisV2Prover.aspis_core.field.decic.gamma_sample_g
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f, eq_aspis_core_field_quintic_ordinary_sample_f]
  try rfl

theorem eq_aspis_core_field_decic_ordinary_sample_g : AspisV2ProverPin8.aspis_core.field.decic.ordinary_sample_g = AspisV2Prover.aspis_core.field.decic.ordinary_sample_g := by
  unfold AspisV2ProverPin8.aspis_core.field.decic.ordinary_sample_g AspisV2Prover.aspis_core.field.decic.ordinary_sample_g
  try simp only [eq_aspis_core_field_quintic_ordinary_sample_f]
  try rfl

theorem eq_aspis_core_field_quintic_red_u64 : AspisV2ProverPin8.aspis_core.field.quintic.red_u64 = AspisV2Prover.aspis_core.field.quintic.red_u64 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.red_u64 AspisV2Prover.aspis_core.field.quintic.red_u64
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_quintic_DenseDot_finish : AspisV2ProverPin8.aspis_core.field.quintic.DenseDot.finish = AspisV2Prover.aspis_core.field.quintic.DenseDot.finish := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.DenseDot.finish AspisV2Prover.aspis_core.field.quintic.DenseDot.finish
  try simp only [eq_aspis_core_field_quintic_red_u64]
  try rfl

theorem eq_aspis_core_field_quintic_DenseDot_new : AspisV2ProverPin8.aspis_core.field.quintic.DenseDot.new = AspisV2Prover.aspis_core.field.quintic.DenseDot.new := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.DenseDot.new AspisV2Prover.aspis_core.field.quintic.DenseDot.new
  rfl

theorem eq_aspis_core_field_quintic_DenseDot_push : AspisV2ProverPin8.aspis_core.field.quintic.DenseDot.push = AspisV2Prover.aspis_core.field.quintic.DenseDot.push := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.DenseDot.push AspisV2Prover.aspis_core.field.quintic.DenseDot.push
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw]
  try rfl

theorem eq_aspis_core_field_quintic_FROB1 : AspisV2ProverPin8.aspis_core.field.quintic.FROB1 = AspisV2Prover.aspis_core.field.quintic.FROB1 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.FROB1 AspisV2Prover.aspis_core.field.quintic.FROB1
  rfl

theorem eq_aspis_core_field_quintic_FROB2 : AspisV2ProverPin8.aspis_core.field.quintic.FROB2 = AspisV2Prover.aspis_core.field.quintic.FROB2 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.FROB2 AspisV2Prover.aspis_core.field.quintic.FROB2
  rfl

theorem eq_aspis_core_field_quintic_Prepared_mul : AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul = AspisV2Prover.aspis_core.field.quintic.Prepared.mul := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul AspisV2Prover.aspis_core.field.quintic.Prepared.mul
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Prepared_mul_add : AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul_add = AspisV2Prover.aspis_core.field.quintic.Prepared.mul_add := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Prepared.mul_add AspisV2Prover.aspis_core.field.quintic.Prepared.mul_add
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Prepared_new : AspisV2ProverPin8.aspis_core.field.quintic.Prepared.new = AspisV2Prover.aspis_core.field.quintic.Prepared.new := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Prepared.new AspisV2Prover.aspis_core.field.quintic.Prepared.new
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_ONE : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ONE = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ONE := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ONE AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ONE
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_ZERO : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ZERO = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ZERO := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.ZERO
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_add : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.add = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.add := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.add AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.add
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_from_m31 : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.from_m31 = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.from_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.from_m31 AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.from_m31
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_from_m31, eq_aspis_core_field_quintic_Quintic_from_m31]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_mul : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.mul = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.mul := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.mul AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.mul
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_neg_loop_body : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.neg_loop.body = AspisV2Prover.aspis_core.field.quintic.Quintic.neg_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.neg_loop.body AspisV2Prover.aspis_core.field.quintic.Quintic.neg_loop.body
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_neg_loop : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.neg_loop = AspisV2Prover.aspis_core.field.quintic.Quintic.neg_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.neg_loop AspisV2Prover.aspis_core.field.quintic.Quintic.neg_loop
  try simp only [eq_aspis_core_field_quintic_Quintic_neg_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_neg : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.neg = AspisV2Prover.aspis_core.field.quintic.Quintic.neg := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.neg AspisV2Prover.aspis_core.field.quintic.Quintic.neg
  try simp only [eq_aspis_core_field_quintic_Quintic_neg_loop]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_neg : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.neg = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.neg := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.neg AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.neg
  try simp only [eq_aspis_core_field_quintic_Quintic_neg]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_sub : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.sub = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.sub := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.sub AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.sub
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_core_field_quintic_frob_apply : AspisV2ProverPin8.aspis_core.field.quintic.frob_apply = AspisV2Prover.aspis_core.field.quintic.frob_apply := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.frob_apply AspisV2Prover.aspis_core.field.quintic.frob_apply
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_m31_mul_fast : AspisV2ProverPin8.aspis_core.field.quintic.m31_mul_fast = AspisV2Prover.aspis_core.field.quintic.m31_mul_fast := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_mul_fast AspisV2Prover.aspis_core.field.quintic.m31_mul_fast
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_m31_sqn_loop_body : AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop.body = AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop.body AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop.body
  try simp only [eq_aspis_core_field_quintic_m31_mul_fast]
  try rfl

theorem eq_aspis_core_field_quintic_m31_sqn_loop : AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop = AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn_loop AspisV2Prover.aspis_core.field.quintic.m31_sqn_loop
  try simp only [eq_aspis_core_field_quintic_m31_sqn_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_m31_sqn : AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn = AspisV2Prover.aspis_core.field.quintic.m31_sqn := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_sqn AspisV2Prover.aspis_core.field.quintic.m31_sqn
  try simp only [eq_aspis_core_field_quintic_m31_sqn_loop]
  try rfl

theorem eq_aspis_core_field_quintic_m31_inv : AspisV2ProverPin8.aspis_core.field.quintic.m31_inv = AspisV2Prover.aspis_core.field.quintic.m31_inv := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_inv AspisV2Prover.aspis_core.field.quintic.m31_inv
  try simp only [eq_aspis_core_field_quintic_m31_mul_fast, eq_aspis_core_field_quintic_m31_sqn]
  try rfl

theorem eq_aspis_core_field_quintic_inv_f : AspisV2ProverPin8.aspis_core.field.quintic.inv_f = AspisV2Prover.aspis_core.field.quintic.inv_f := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.inv_f AspisV2Prover.aspis_core.field.quintic.inv_f
  try simp only [eq_aspis_core_field_quintic_FROB1, eq_aspis_core_field_quintic_FROB2, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_frob_apply, eq_aspis_core_field_quintic_m31_inv, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_try_inv : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.try_inv = AspisV2Prover.aspis_core.field.quintic.Quintic.try_inv := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.try_inv AspisV2Prover.aspis_core.field.quintic.Quintic.try_inv
  try simp only [eq_aspis_core_field_quintic_inv_f]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_try_inv : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.try_inv = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.try_inv := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.try_inv AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField.try_inv
  try simp only [eq_aspis_core_field_quintic_Quintic_try_inv]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpEq_assert_fields_are_eq : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq.assert_fields_are_eq = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq.assert_fields_are_eq := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq.assert_fields_are_eq AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq.assert_fields_are_eq
  rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpPartialEqQuintic
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpEq : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCmpEq
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpEq_assert_fields_are_eq, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone_clone : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone
  rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone_clone]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField = AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField AspisV2Prover.aspis_core.field.quintic.Quintic.Insts.Aspis_coreR0ScalarCodeField
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_ONE, eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_add, eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_from_m31, eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_mul, eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_neg, eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_sub, eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField_try_inv, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpEq, eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_add_m31 : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_m31 = AspisV2Prover.aspis_core.field.quintic.Quintic.add_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.add_m31 AspisV2Prover.aspis_core.field.quintic.Quintic.add_m31
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_square : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.square = AspisV2Prover.aspis_core.field.quintic.Quintic.square := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.square AspisV2Prover.aspis_core.field.quintic.Quintic.square
  try simp only [eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_pow_loop_body : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow_loop.body = AspisV2Prover.aspis_core.field.quintic.Quintic.pow_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow_loop.body AspisV2Prover.aspis_core.field.quintic.Quintic.pow_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_pow_loop : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow_loop = AspisV2Prover.aspis_core.field.quintic.Quintic.pow_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow_loop AspisV2Prover.aspis_core.field.quintic.Quintic.pow_loop
  try simp only [eq_aspis_core_field_quintic_Quintic_pow_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_pow : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow = AspisV2Prover.aspis_core.field.quintic.Quintic.pow := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow AspisV2Prover.aspis_core.field.quintic.Quintic.pow
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_pow_loop]
  try rfl

theorem eq_aspis_core_field_quintic_Quintic_pow5 : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow5 = AspisV2Prover.aspis_core.field.quintic.Quintic.pow5 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.pow5 AspisV2Prover.aspis_core.field.quintic.Quintic.pow5
  try simp only [eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square]
  try rfl

theorem eq_aspis_core_field_quintic_QuinticCirclePoint_Insts_CoreCmpPartialEqQuinticCirclePoint_eq : AspisV2ProverPin8.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq = AspisV2Prover.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq AspisV2Prover.aspis_core.field.quintic.QuinticCirclePoint.Insts.CoreCmpPartialEqQuinticCirclePoint.eq
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq]
  try rfl

theorem eq_aspis_core_field_quintic_ScalarDot_finish : AspisV2ProverPin8.aspis_core.field.quintic.ScalarDot.finish = AspisV2Prover.aspis_core.field.quintic.ScalarDot.finish := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.ScalarDot.finish AspisV2Prover.aspis_core.field.quintic.ScalarDot.finish
  try simp only [eq_aspis_core_field_quintic_red_u64]
  try rfl

theorem eq_aspis_core_field_quintic_ScalarDot_new : AspisV2ProverPin8.aspis_core.field.quintic.ScalarDot.new = AspisV2Prover.aspis_core.field.quintic.ScalarDot.new := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.ScalarDot.new AspisV2Prover.aspis_core.field.quintic.ScalarDot.new
  rfl

theorem eq_aspis_core_field_quintic_ScalarDot_push : AspisV2ProverPin8.aspis_core.field.quintic.ScalarDot.push = AspisV2Prover.aspis_core.field.quintic.ScalarDot.push := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.ScalarDot.push AspisV2Prover.aspis_core.field.quintic.ScalarDot.push
  try simp only [eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_aspis_core_field_quintic_circle_point_from_param_f : AspisV2ProverPin8.aspis_core.field.quintic.circle_point_from_param_f = AspisV2Prover.aspis_core.field.quintic.circle_point_from_param_f := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.circle_point_from_param_f AspisV2Prover.aspis_core.field.quintic.circle_point_from_param_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_double, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_inv_f]
  try rfl

theorem eq_aspis_core_field_quintic_double_x_f : AspisV2ProverPin8.aspis_core.field.quintic.double_x_f = AspisV2Prover.aspis_core.field.quintic.double_x_f := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.double_x_f AspisV2Prover.aspis_core.field.quintic.double_x_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_core_field_quintic_m31_dot_loop_body : AspisV2ProverPin8.aspis_core.field.quintic.m31_dot_loop.body = AspisV2Prover.aspis_core.field.quintic.m31_dot_loop.body := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_dot_loop.body AspisV2Prover.aspis_core.field.quintic.m31_dot_loop.body
  try simp only [eq_aspis_core_field_quintic_ScalarDot_push]
  try rfl

theorem eq_aspis_core_field_quintic_m31_dot_loop : AspisV2ProverPin8.aspis_core.field.quintic.m31_dot_loop = AspisV2Prover.aspis_core.field.quintic.m31_dot_loop := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_dot_loop AspisV2Prover.aspis_core.field.quintic.m31_dot_loop
  try simp only [eq_aspis_core_field_quintic_m31_dot_loop_body]
  try rfl

theorem eq_aspis_core_field_quintic_m31_dot : AspisV2ProverPin8.aspis_core.field.quintic.m31_dot = AspisV2Prover.aspis_core.field.quintic.m31_dot := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.m31_dot AspisV2Prover.aspis_core.field.quintic.m31_dot
  try simp only [eq_aspis_core_field_quintic_ScalarDot_finish, eq_aspis_core_field_quintic_ScalarDot_new, eq_aspis_core_field_quintic_m31_dot_loop]
  try rfl

theorem eq_aspis_core_field_quintic_pack_base4 : AspisV2ProverPin8.aspis_core.field.quintic.pack_base4 = AspisV2Prover.aspis_core.field.quintic.pack_base4 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.pack_base4 AspisV2Prover.aspis_core.field.quintic.pack_base4
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_core_field_quintic_sum_products4 : AspisV2ProverPin8.aspis_core.field.quintic.sum_products4 = AspisV2Prover.aspis_core.field.quintic.sum_products4 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.sum_products4 AspisV2Prover.aspis_core.field.quintic.sum_products4
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_aspis_core_r0_Error_Insts_CoreFmtDebug_fmt : AspisV2ProverPin8.aspis_core.r0.Error.Insts.CoreFmtDebug.fmt = AspisV2Prover.aspis_core.r0.Error.Insts.CoreFmtDebug.fmt := by
  unfold AspisV2ProverPin8.aspis_core.r0.Error.Insts.CoreFmtDebug.fmt AspisV2Prover.aspis_core.r0.Error.Insts.CoreFmtDebug.fmt
  rfl

theorem eq_aspis_core_r0_Error_Insts_CoreFmtDebug : AspisV2ProverPin8.aspis_core.r0.Error.Insts.CoreFmtDebug = AspisV2Prover.aspis_core.r0.Error.Insts.CoreFmtDebug := by
  unfold AspisV2ProverPin8.aspis_core.r0.Error.Insts.CoreFmtDebug AspisV2Prover.aspis_core.r0.Error.Insts.CoreFmtDebug
  try simp only [eq_aspis_core_r0_Error_Insts_CoreFmtDebug_fmt]
  try rfl

theorem eq_aspis_core_r0_FIBRE_COUNT : AspisV2ProverPin8.aspis_core.r0.FIBRE_COUNT = AspisV2Prover.aspis_core.r0.FIBRE_COUNT := by
  unfold AspisV2ProverPin8.aspis_core.r0.FIBRE_COUNT AspisV2Prover.aspis_core.r0.FIBRE_COUNT
  rfl

theorem eq_aspis_core_r0_domain_FibreIndex_get : AspisV2ProverPin8.aspis_core.r0.domain.FibreIndex.get = AspisV2Prover.aspis_core.r0.domain.FibreIndex.get := by
  unfold AspisV2ProverPin8.aspis_core.r0.domain.FibreIndex.get AspisV2Prover.aspis_core.r0.domain.FibreIndex.get
  rfl

theorem eq_aspis_core_r0_domain_FibreIndex_new : AspisV2ProverPin8.aspis_core.r0.domain.FibreIndex.new = AspisV2Prover.aspis_core.r0.domain.FibreIndex.new := by
  unfold AspisV2ProverPin8.aspis_core.r0.domain.FibreIndex.new AspisV2Prover.aspis_core.r0.domain.FibreIndex.new
  try simp only [eq_aspis_core_r0_FIBRE_COUNT]
  try rfl

theorem eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_clone {E : Type _} : @AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone E = @AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone E := by
  unfold AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone
  rfl
private theorem eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_clone_app {E : Type _} (corecloneCloneInst : core.clone.Clone E) (self : aspis_core.r0.domain.Point E) : @AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone E corecloneCloneInst self = @AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone E corecloneCloneInst self := congrFun (congrFun ((@eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_clone E)) corecloneCloneInst) self
private theorem eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_clone_app1 {E : Type _} (corecloneCloneInst : core.clone.Clone E) : @AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone E corecloneCloneInst = @AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreCloneClone.clone E corecloneCloneInst := congrFun (@eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_clone E) corecloneCloneInst

theorem eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone {E : Type _} : @AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreCloneClone E = @AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreCloneClone E := by
  unfold AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreCloneClone AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreCloneClone
  try simp only [eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_clone_app, eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_clone_app1]
  try rfl
private theorem eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_app {E : Type _} (corecloneCloneInst : core.clone.Clone E) : @AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreCloneClone E corecloneCloneInst = @AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreCloneClone E corecloneCloneInst := congrFun ((@eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone E)) corecloneCloneInst

theorem eq_aspis_core_r0_domain_Point_Insts_CoreMarkerCopy {E : Type _} : @AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreMarkerCopy E = @AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreMarkerCopy E := by
  unfold AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreMarkerCopy AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreMarkerCopy
  try simp only [eq_aspis_core_r0_domain_Point_Insts_CoreCloneClone_app]
  try rfl
private theorem eq_aspis_core_r0_domain_Point_Insts_CoreMarkerCopy_app {E : Type _} (coremarkerCopyInst : core.marker.Copy E) : @AspisV2ProverPin8.aspis_core.r0.domain.Point.Insts.CoreMarkerCopy E coremarkerCopyInst = @AspisV2Prover.aspis_core.r0.domain.Point.Insts.CoreMarkerCopy E coremarkerCopyInst := congrFun ((@eq_aspis_core_r0_domain_Point_Insts_CoreMarkerCopy E)) coremarkerCopyInst

theorem eq_aspis_core_r0_domain_rev18 : AspisV2ProverPin8.aspis_core.r0.domain.rev18 = AspisV2Prover.aspis_core.r0.domain.rev18 := by
  unfold AspisV2ProverPin8.aspis_core.r0.domain.rev18 AspisV2Prover.aspis_core.r0.domain.rev18
  rfl

theorem eq_aspis_core_r0_domain_fibre_point {E : Type _} : @AspisV2ProverPin8.aspis_core.r0.domain.fibre_point E = @AspisV2Prover.aspis_core.r0.domain.fibre_point E := by
  unfold AspisV2ProverPin8.aspis_core.r0.domain.fibre_point AspisV2Prover.aspis_core.r0.domain.fibre_point
  try simp only [eq_aspis_core_field_CM31_new, eq_aspis_core_field_CM31_pow, eq_aspis_core_r0_domain_rev18]
  try rfl
private theorem eq_aspis_core_r0_domain_fibre_point_app {E : Type _} (scalarCodeFieldInst : aspis_core.r0.scalar.CodeField E) (u : aspis_core.r0.domain.FibreIndex) : @AspisV2ProverPin8.aspis_core.r0.domain.fibre_point E scalarCodeFieldInst u = @AspisV2Prover.aspis_core.r0.domain.fibre_point E scalarCodeFieldInst u := congrFun (congrFun ((@eq_aspis_core_r0_domain_fibre_point E)) scalarCodeFieldInst) u
private theorem eq_aspis_core_r0_domain_fibre_point_app1 {E : Type _} (scalarCodeFieldInst : aspis_core.r0.scalar.CodeField E) : @AspisV2ProverPin8.aspis_core.r0.domain.fibre_point E scalarCodeFieldInst = @AspisV2Prover.aspis_core.r0.domain.fibre_point E scalarCodeFieldInst := congrFun (@eq_aspis_core_r0_domain_fibre_point E) scalarCodeFieldInst

theorem eq_aspis_core_r0_fold_phi_inverse {E : Type _} : @AspisV2ProverPin8.aspis_core.r0.fold.phi_inverse E = @AspisV2Prover.aspis_core.r0.fold.phi_inverse E := by
  unfold AspisV2ProverPin8.aspis_core.r0.fold.phi_inverse AspisV2Prover.aspis_core.r0.fold.phi_inverse
  rfl
private theorem eq_aspis_core_r0_fold_phi_inverse_app {E : Type _} (scalarCodeFieldInst : aspis_core.r0.scalar.CodeField E) (x : E) (y : E) (h : Array E 4#usize) : @AspisV2ProverPin8.aspis_core.r0.fold.phi_inverse E scalarCodeFieldInst x y h = @AspisV2Prover.aspis_core.r0.fold.phi_inverse E scalarCodeFieldInst x y h := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_core_r0_fold_phi_inverse E)) scalarCodeFieldInst) x) y) h
private theorem eq_aspis_core_r0_fold_phi_inverse_app1 {E : Type _} (scalarCodeFieldInst : aspis_core.r0.scalar.CodeField E) : @AspisV2ProverPin8.aspis_core.r0.fold.phi_inverse E scalarCodeFieldInst = @AspisV2Prover.aspis_core.r0.fold.phi_inverse E scalarCodeFieldInst := congrFun (@eq_aspis_core_r0_fold_phi_inverse E) scalarCodeFieldInst

theorem eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once {T : Type _} : @AspisV2ProverPin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T = @AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T := by
  unfold AspisV2ProverPin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once
  rfl
private theorem eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) (c : aspis_core.r0.heap.filled.closure T) (tupled_args : alloc.collections.TryReserveError) : @AspisV2ProverPin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T coremarkerCopyInst c tupled_args = @AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T coremarkerCopyInst c tupled_args := congrFun (congrFun (congrFun ((@eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once T)) coremarkerCopyInst) c) tupled_args
private theorem eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once_app1 {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T coremarkerCopyInst = @AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once T coremarkerCopyInst := congrFun (@eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once T) coremarkerCopyInst

theorem eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError {T : Type _} : @AspisV2ProverPin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError T = @AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError T := by
  unfold AspisV2ProverPin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError
  try simp only [eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once_app, eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_call_once_app1]
  try rfl
private theorem eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError T coremarkerCopyInst = @AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError T coremarkerCopyInst := congrFun ((@eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError T)) coremarkerCopyInst

theorem eq_aspis_core_r0_heap_filled {T : Type _} : @AspisV2ProverPin8.aspis_core.r0.heap.filled T = @AspisV2Prover.aspis_core.r0.heap.filled T := by
  unfold AspisV2ProverPin8.aspis_core.r0.heap.filled AspisV2Prover.aspis_core.r0.heap.filled
  try simp only [eq_aspis_core_r0_heap_filled_closure_Insts_CoreOpsFunctionFnOnceTupleTryReserveErrorError_app]
  try rfl
private theorem eq_aspis_core_r0_heap_filled_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) (n : Std.Usize) (value : T) : @AspisV2ProverPin8.aspis_core.r0.heap.filled T coremarkerCopyInst n value = @AspisV2Prover.aspis_core.r0.heap.filled T coremarkerCopyInst n value := congrFun (congrFun (congrFun ((@eq_aspis_core_r0_heap_filled T)) coremarkerCopyInst) n) value
private theorem eq_aspis_core_r0_heap_filled_app1 {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.aspis_core.r0.heap.filled T coremarkerCopyInst = @AspisV2Prover.aspis_core.r0.heap.filled T coremarkerCopyInst := congrFun (@eq_aspis_core_r0_heap_filled T) coremarkerCopyInst

theorem eq_aspis_core_r0_merkle_C1_TAG : AspisV2ProverPin8.aspis_core.r0.merkle.C1_TAG = AspisV2Prover.aspis_core.r0.merkle.C1_TAG := by
  unfold AspisV2ProverPin8.aspis_core.r0.merkle.C1_TAG AspisV2Prover.aspis_core.r0.merkle.C1_TAG
  rfl

theorem eq_aspis_core_r0_merkle_C2_TAG : AspisV2ProverPin8.aspis_core.r0.merkle.C2_TAG = AspisV2Prover.aspis_core.r0.merkle.C2_TAG := by
  unfold AspisV2ProverPin8.aspis_core.r0.merkle.C2_TAG AspisV2Prover.aspis_core.r0.merkle.C2_TAG
  rfl

theorem eq_aspis_core_r0_transport_PADS : AspisV2ProverPin8.aspis_core.r0.transport.PADS = AspisV2Prover.aspis_core.r0.transport.PADS := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.PADS AspisV2Prover.aspis_core.r0.transport.PADS
  rfl

theorem eq_aspis_core_r0_transport_PAD_ROWS : AspisV2ProverPin8.aspis_core.r0.transport.PAD_ROWS = AspisV2Prover.aspis_core.r0.transport.PAD_ROWS := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.PAD_ROWS AspisV2Prover.aspis_core.r0.transport.PAD_ROWS
  rfl

theorem eq_aspis_core_r0_transport_PIVOT : AspisV2ProverPin8.aspis_core.r0.transport.PIVOT = AspisV2Prover.aspis_core.r0.transport.PIVOT := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.PIVOT AspisV2Prover.aspis_core.r0.transport.PIVOT
  rfl

theorem eq_aspis_core_r0_transport_order_loop0_loop0_body : AspisV2ProverPin8.aspis_core.r0.transport.order_loop0_loop0.body = AspisV2Prover.aspis_core.r0.transport.order_loop0_loop0.body := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.order_loop0_loop0.body AspisV2Prover.aspis_core.r0.transport.order_loop0_loop0.body
  try simp only [eq_aspis_core_r0_transport_PIVOT]
  try rfl

theorem eq_aspis_core_r0_transport_order_loop0_loop0 : AspisV2ProverPin8.aspis_core.r0.transport.order_loop0_loop0 = AspisV2Prover.aspis_core.r0.transport.order_loop0_loop0 := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.order_loop0_loop0 AspisV2Prover.aspis_core.r0.transport.order_loop0_loop0
  try simp only [eq_aspis_core_r0_transport_order_loop0_loop0_body]
  try rfl

theorem eq_aspis_core_r0_transport_order_loop0_body : AspisV2ProverPin8.aspis_core.r0.transport.order_loop0.body = AspisV2Prover.aspis_core.r0.transport.order_loop0.body := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.order_loop0.body AspisV2Prover.aspis_core.r0.transport.order_loop0.body
  try simp only [eq_aspis_core_r0_transport_PADS, eq_aspis_core_r0_transport_PAD_ROWS, eq_aspis_core_r0_transport_PIVOT, eq_aspis_core_r0_transport_order_loop0_loop0]
  try rfl

theorem eq_aspis_core_r0_transport_order_loop0 : AspisV2ProverPin8.aspis_core.r0.transport.order_loop0 = AspisV2Prover.aspis_core.r0.transport.order_loop0 := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.order_loop0 AspisV2Prover.aspis_core.r0.transport.order_loop0
  try simp only [eq_aspis_core_r0_transport_order_loop0_body]
  try rfl

theorem eq_aspis_core_r0_transport_order : AspisV2ProverPin8.aspis_core.r0.transport.order = AspisV2Prover.aspis_core.r0.transport.order := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.order AspisV2Prover.aspis_core.r0.transport.order
  try simp only [eq_aspis_core_r0_transport_PADS, eq_aspis_core_r0_transport_PAD_ROWS, eq_aspis_core_r0_transport_order_loop0]
  try rfl

theorem eq_aspis_core_r0_transport_COEFFICIENT_TO_ROW : AspisV2ProverPin8.aspis_core.r0.transport.COEFFICIENT_TO_ROW = AspisV2Prover.aspis_core.r0.transport.COEFFICIENT_TO_ROW := by
  unfold AspisV2ProverPin8.aspis_core.r0.transport.COEFFICIENT_TO_ROW AspisV2Prover.aspis_core.r0.transport.COEFFICIENT_TO_ROW
  try simp only [eq_aspis_core_r0_transport_order]
  try rfl

theorem eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 : AspisV2ProverPin8.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 = AspisV2Prover.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1 AspisV2Prover.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1
  rfl

theorem eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 : AspisV2ProverPin8.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 = AspisV2Prover.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 AspisV2Prover.aspis_core.state_only_hiding.PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
  rfl

theorem eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT : AspisV2ProverPin8.aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT = AspisV2Prover.aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT AspisV2Prover.aspis_core.state_only_hiding.PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
  rfl

theorem eq_aspis_core_state_only_hiding_STATE_ONLY_HIDING_CONTEXT_VERSION : AspisV2ProverPin8.aspis_core.state_only_hiding.STATE_ONLY_HIDING_CONTEXT_VERSION = AspisV2Prover.aspis_core.state_only_hiding.STATE_ONLY_HIDING_CONTEXT_VERSION := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.STATE_ONLY_HIDING_CONTEXT_VERSION AspisV2Prover.aspis_core.state_only_hiding.STATE_ONLY_HIDING_CONTEXT_VERSION
  rfl

theorem eq_aspis_core_state_only_hiding_StateOnlyHidingContext_Insts_CoreCmpPartialEqStateOnlyHidingContext_eq : AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq = AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq
  rfl

theorem eq_aspis_core_state_only_hiding_StateOnlyHidingContext_Insts_CoreCmpPartialEqStateOnlyHidingContext : AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext = AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
  try simp only [eq_aspis_core_state_only_hiding_StateOnlyHidingContext_Insts_CoreCmpPartialEqStateOnlyHidingContext_eq]
  try rfl

theorem eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode : AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.encode = AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.encode := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.encode AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.encode
  try simp only [eq_aspis_core_state_only_hiding_STATE_ONLY_HIDING_CONTEXT_VERSION]
  try rfl

theorem eq_aspis_core_state_only_hiding_StateOnlyHidingContext_pool_v1_pair_forest_v1 : AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 = AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 := by
  unfold AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1
  try simp only [eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1, eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1]
  try rfl

theorem eq_aspis_core_state_only_private_merkle_DOM_LEAF : AspisV2ProverPin8.aspis_core.state_only_private_merkle.DOM_LEAF = AspisV2Prover.aspis_core.state_only_private_merkle.DOM_LEAF := by
  unfold AspisV2ProverPin8.aspis_core.state_only_private_merkle.DOM_LEAF AspisV2Prover.aspis_core.state_only_private_merkle.DOM_LEAF
  rfl

theorem eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest {H : Type _} : @AspisV2ProverPin8.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest H = @AspisV2Prover.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest H := by
  unfold AspisV2ProverPin8.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest AspisV2Prover.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest
  try simp only [eq_aspis_core_state_only_private_merkle_DOM_LEAF]
  try rfl
private theorem eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app {H : Type _} (digestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (tree_tag : Std.U8) (value : Slice Std.U8) (salt : Array Std.U8 32#usize) : @AspisV2ProverPin8.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest H digestDigest32Inst hash tree_tag value salt = @AspisV2Prover.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest H digestDigest32Inst hash tree_tag value salt := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest H)) digestDigest32Inst) hash) tree_tag) value) salt
private theorem eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app1 {H : Type _} (digestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest H digestDigest32Inst = @AspisV2Prover.aspis_core.state_only_private_merkle.private_leaf_hash_with_digest H digestDigest32Inst := congrFun (@eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest H) digestDigest32Inst

theorem eq_aspis_prover_state_only_entropy_LEAF_SALT_DOMAIN : AspisV2ProverPin8.aspis_prover.state_only_entropy.LEAF_SALT_DOMAIN = AspisV2Prover.aspis_prover.state_only_entropy.LEAF_SALT_DOMAIN := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.LEAF_SALT_DOMAIN AspisV2Prover.aspis_prover.state_only_entropy.LEAF_SALT_DOMAIN
  rfl

theorem eq_aspis_prover_state_only_entropy_POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN : AspisV2ProverPin8.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN = AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN
  rfl

theorem eq_aspis_prover_state_only_entropy_POOL_V1_PRIVATE_WIRE_DESCRIPTOR : AspisV2ProverPin8.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_WIRE_DESCRIPTOR = AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_WIRE_DESCRIPTOR := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_WIRE_DESCRIPTOR AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_PRIVATE_WIRE_DESCRIPTOR
  rfl

theorem eq_aspis_prover_state_only_entropy_POOL_V1_SOURCE_SEED_DOMAIN : AspisV2ProverPin8.aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN = AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN AspisV2Prover.aspis_prover.state_only_entropy.POOL_V1_SOURCE_SEED_DOMAIN
  rfl

theorem eq_aspis_prover_state_only_entropy_PreReservedNonce_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore_reserve : AspisV2ProverPin8.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve = AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
  rfl

theorem eq_aspis_prover_state_only_entropy_PreReservedNonce_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore : AspisV2ProverPin8.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore = AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore AspisV2Prover.aspis_prover.state_only_entropy.PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
  try simp only [eq_aspis_prover_state_only_entropy_PreReservedNonce_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore_reserve]
  try rfl

theorem eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_validate_pool_v1_context : AspisV2ProverPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context = AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
  try simp only [eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1, eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1, eq_aspis_core_state_only_hiding_PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT, eq_aspis_core_state_only_hiding_StateOnlyHidingContext_Insts_CoreCmpPartialEqStateOnlyHidingContext]
  try rfl

theorem eq_aspis_prover_state_only_entropy_pool_v1_private_attempt_binding_with_digest {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest H = @AspisV2Prover.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest AspisV2Prover.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest
  try simp only [eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode, eq_aspis_prover_state_only_entropy_POOL_V1_PRIVATE_ATTEMPT_BINDING_DOMAIN, eq_aspis_prover_state_only_entropy_POOL_V1_PRIVATE_WIRE_DESCRIPTOR]
  try rfl
private theorem eq_aspis_prover_state_only_entropy_pool_v1_private_attempt_binding_with_digest_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (precommit_binding : Array Std.U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext) : @AspisV2ProverPin8.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest H aspis_coredigestDigest32Inst hash precommit_binding context = @AspisV2Prover.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest H aspis_coredigestDigest32Inst hash precommit_binding context := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_entropy_pool_v1_private_attempt_binding_with_digest H)) aspis_coredigestDigest32Inst) hash) precommit_binding) context
private theorem eq_aspis_prover_state_only_entropy_pool_v1_private_attempt_binding_with_digest_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_entropy_pool_v1_private_attempt_binding_with_digest H) aspis_coredigestDigest32Inst

theorem eq_zeroize_Zeroize_Blanket {Z : Type _} : @AspisV2ProverPin8.zeroize.Zeroize.Blanket Z = @AspisV2Prover.zeroize.Zeroize.Blanket Z := by
  unfold AspisV2ProverPin8.zeroize.Zeroize.Blanket AspisV2Prover.zeroize.Zeroize.Blanket
  rfl
private theorem eq_zeroize_Zeroize_Blanket_app {Z : Type _} (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) : @AspisV2ProverPin8.zeroize.Zeroize.Blanket Z DefaultIsZeroesInst = @AspisV2Prover.zeroize.Zeroize.Blanket Z DefaultIsZeroesInst := congrFun ((@eq_zeroize_Zeroize_Blanket Z)) DefaultIsZeroesInst

theorem eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest H = @AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
  try simp only [eq_Array_Insts_ZeroizeZeroize_app, eq_Array_Insts_ZeroizeZeroize_app1, eq_U8_Insts_ZeroizeDefaultIsZeroes, eq_aspis_prover_state_only_entropy_LEAF_SALT_DOMAIN, eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_validate_pool_v1_context, eq_aspis_prover_state_only_entropy_pool_v1_private_attempt_binding_with_digest_app, eq_aspis_prover_state_only_entropy_pool_v1_private_attempt_binding_with_digest_app1, eq_zeroize_Zeroize_Blanket_app]
  try rfl
private theorem eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets) (hash : H) (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (tree_tag : Std.U8) (leaf_index : Std.U32) : @AspisV2ProverPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest H aspis_coredigestDigest32Inst self hash context tree_tag leaf_index = @AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest H aspis_coredigestDigest32Inst self hash context tree_tag leaf_index := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest H)) aspis_coredigestDigest32Inst) self) hash) context) tree_tag) leaf_index
private theorem eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_entropy_ReservedStateOnlyAttemptSecrets_derive_pool_v1_leaf_salt_with_digest H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_entropy_StateOnlyAttemptSecrets_deterministic_spend_fixture : AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture = AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  try simp only [eq_Array_Insts_ZeroizeZeroize_app, eq_Array_Insts_ZeroizeZeroize_app1, eq_U8_Insts_ZeroizeDefaultIsZeroes, eq_zeroize_Zeroize_Blanket_app]
  try rfl

theorem eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore_reserve : AspisV2ProverPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve = AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
  try simp only [eq_Array_Insts_CoreCmpOrd_app, eq_Array_Insts_CoreCmpOrd_app1, eq_Pair_Insts_CoreCmpOrd_app, eq_Pair_Insts_CoreCmpOrd_app1, eq_alloc_alloc_Global_Insts_CoreAllocAllocatorClone]
  try rfl

theorem eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore : AspisV2ProverPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore = AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
  try simp only [eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_Aspis_proverState_only_hidingStateOnlyMaskNonceStore_reserve]
  try rfl

theorem eq_aspis_prover_state_only_hiding_InMemoryStateOnlyMaskNonceStore_Insts_CoreDefaultDefault_default : AspisV2ProverPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default = AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default
  rfl

theorem eq_aspis_prover_state_only_hiding_MASK_EXPAND_DOMAIN : AspisV2ProverPin8.aspis_prover.state_only_hiding.MASK_EXPAND_DOMAIN = AspisV2Prover.aspis_prover.state_only_hiding.MASK_EXPAND_DOMAIN := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.MASK_EXPAND_DOMAIN AspisV2Prover.aspis_prover.state_only_hiding.MASK_EXPAND_DOMAIN
  rfl

theorem eq_aspis_prover_state_only_hiding_MASK_SAMPLE_RETRY_LIMIT : AspisV2ProverPin8.aspis_prover.state_only_hiding.MASK_SAMPLE_RETRY_LIMIT = AspisV2Prover.aspis_prover.state_only_hiding.MASK_SAMPLE_RETRY_LIMIT := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.MASK_SAMPLE_RETRY_LIMIT AspisV2Prover.aspis_prover.state_only_hiding.MASK_SAMPLE_RETRY_LIMIT
  rfl

theorem eq_aspis_prover_state_only_hiding_MASK_SEED_DOMAIN : AspisV2ProverPin8.aspis_prover.state_only_hiding.MASK_SEED_DOMAIN = AspisV2Prover.aspis_prover.state_only_hiding.MASK_SEED_DOMAIN := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.MASK_SEED_DOMAIN AspisV2Prover.aspis_prover.state_only_hiding.MASK_SEED_DOMAIN
  rfl

theorem eq_aspis_prover_state_only_hiding_state_only_mask_expander_block {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.state_only_mask_expander_block H = @AspisV2Prover.aspis_prover.state_only_hiding.state_only_mask_expander_block H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.state_only_mask_expander_block AspisV2Prover.aspis_prover.state_only_hiding.state_only_mask_expander_block
  try simp only [eq_aspis_prover_state_only_hiding_MASK_EXPAND_DOMAIN]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_state_only_mask_expander_block_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (seed : Array Std.U8 32#usize) (counter : Std.U64) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.state_only_mask_expander_block H aspis_coredigestDigest32Inst hash seed counter = @AspisV2Prover.aspis_prover.state_only_hiding.state_only_mask_expander_block H aspis_coredigestDigest32Inst hash seed counter := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_state_only_mask_expander_block H)) aspis_coredigestDigest32Inst) hash) seed) counter
private theorem eq_aspis_prover_state_only_hiding_state_only_mask_expander_block_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.state_only_mask_expander_block H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.state_only_mask_expander_block H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_state_only_mask_expander_block H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_SeedExpander_next_word {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.next_word H = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.next_word H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.next_word AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.next_word
  try simp only [eq_aspis_prover_state_only_hiding_state_only_mask_expander_block_app, eq_aspis_prover_state_only_hiding_state_only_mask_expander_block_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_next_word_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : aspis_prover.state_only_hiding.SeedExpander H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.next_word H aspis_coredigestDigest32Inst self = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.next_word H aspis_coredigestDigest32Inst self := congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_SeedExpander_next_word H)) aspis_coredigestDigest32Inst) self
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_next_word_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.next_word H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.next_word H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_SeedExpander_next_word H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_body {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body H = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body
  try simp only [eq_aspis_core_field_P, eq_aspis_prover_state_only_hiding_SeedExpander_next_word_app, eq_aspis_prover_state_only_hiding_SeedExpander_next_word_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (self : aspis_prover.state_only_hiding.SeedExpander H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body H aspis_coredigestDigest32Inst iter self = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body H aspis_coredigestDigest32Inst iter self := congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_body H)) aspis_coredigestDigest32Inst) iter) self
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop.body H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_body H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop H = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop
  try simp only [eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_body_app, eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_body_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (self : aspis_prover.state_only_hiding.SeedExpander H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop H aspis_coredigestDigest32Inst iter self = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop H aspis_coredigestDigest32Inst iter self := congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop H)) aspis_coredigestDigest32Inst) iter) self
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31_loop H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31_loop H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31 {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31 H = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31 H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31 AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31
  try simp only [eq_aspis_prover_state_only_hiding_MASK_SAMPLE_RETRY_LIMIT, eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_app, eq_aspis_prover_state_only_hiding_SeedExpander_m31_loop_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : aspis_prover.state_only_hiding.SeedExpander H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31 H aspis_coredigestDigest32Inst self = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31 H aspis_coredigestDigest32Inst self := congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_SeedExpander_m31 H)) aspis_coredigestDigest32Inst) self
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_m31_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.m31 H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.m31 H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_SeedExpander_m31 H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_SeedExpander_new {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.new H = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.new H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.new AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.new
  rfl
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_new_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (seed : Array Std.U8 32#usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.new H aspis_coredigestDigest32Inst hash seed = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.new H aspis_coredigestDigest32Inst hash seed := congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_SeedExpander_new H)) aspis_coredigestDigest32Inst) hash) seed
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_new_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.new H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.new H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_SeedExpander_new H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_SeedExpander_qm31 {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.qm31 H = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.qm31 H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.qm31 AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.qm31
  try simp only [eq_aspis_core_field_CM31_new, eq_aspis_prover_state_only_hiding_SeedExpander_m31_app, eq_aspis_prover_state_only_hiding_SeedExpander_m31_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_qm31_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : aspis_prover.state_only_hiding.SeedExpander H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.qm31 H aspis_coredigestDigest32Inst self = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.qm31 H aspis_coredigestDigest32Inst self := congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_SeedExpander_qm31 H)) aspis_coredigestDigest32Inst) self
private theorem eq_aspis_prover_state_only_hiding_SeedExpander_qm31_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.SeedExpander.qm31 H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander.qm31 H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_SeedExpander_qm31 H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_active_rows_loop_body : AspisV2ProverPin8.aspis_prover.state_only_hiding.active_rows_loop.body = AspisV2Prover.aspis_prover.state_only_hiding.active_rows_loop.body := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.active_rows_loop.body AspisV2Prover.aspis_prover.state_only_hiding.active_rows_loop.body
  rfl

theorem eq_aspis_prover_state_only_hiding_active_rows_loop : AspisV2ProverPin8.aspis_prover.state_only_hiding.active_rows_loop = AspisV2Prover.aspis_prover.state_only_hiding.active_rows_loop := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.active_rows_loop AspisV2Prover.aspis_prover.state_only_hiding.active_rows_loop
  try simp only [eq_aspis_prover_state_only_hiding_active_rows_loop_body]
  try rfl

theorem eq_aspis_prover_state_only_hiding_active_rows : AspisV2ProverPin8.aspis_prover.state_only_hiding.active_rows = AspisV2Prover.aspis_prover.state_only_hiding.active_rows := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.active_rows AspisV2Prover.aspis_prover.state_only_hiding.active_rows
  try simp only [eq_aspis_prover_state_only_hiding_active_rows_loop]
  try rfl

theorem eq_aspis_prover_state_only_hiding_inactive_m31_sum_except_step : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except_step = AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except_step := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except_step AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except_step
  try simp only [eq_aspis_core_field_M31_add]
  try rfl

theorem eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS : AspisV2ProverPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = AspisV2Prover.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS := by
  unfold AspisV2ProverPin8.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS AspisV2Prover.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  rfl

theorem eq_aspis_prover_state_only_hiding_inactive_m31_sum_except_loop_body : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body = AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop.body
  try simp only [eq_aspis_prover_state_only_hiding_inactive_m31_sum_except_step, eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl

theorem eq_aspis_prover_state_only_hiding_inactive_m31_sum_except_loop : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop = AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except_loop
  try simp only [eq_aspis_prover_state_only_hiding_inactive_m31_sum_except_loop_body]
  try rfl

theorem eq_aspis_prover_state_only_hiding_inactive_m31_sum_except : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except = AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_m31_sum_except AspisV2Prover.aspis_prover.state_only_hiding.inactive_m31_sum_except
  try simp only [eq_aspis_core_field_M31_ZERO, eq_aspis_prover_state_only_hiding_inactive_m31_sum_except_loop]
  try rfl

theorem eq_aspis_prover_state_only_hiding_balance_m31_copy_inactive : AspisV2ProverPin8.aspis_prover.state_only_hiding.balance_m31_copy_inactive = AspisV2Prover.aspis_prover.state_only_hiding.balance_m31_copy_inactive := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.balance_m31_copy_inactive AspisV2Prover.aspis_prover.state_only_hiding.balance_m31_copy_inactive
  try simp only [eq_aspis_core_field_M31_ZERO, eq_aspis_core_field_M31_sub, eq_aspis_prover_state_only_hiding_inactive_m31_sum_except, eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl

theorem eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except_step : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except_step = AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except_step := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except_step AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except_step
  try simp only [eq_aspis_core_field_QM31_add]
  try rfl

theorem eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except_loop_body : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body = AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop.body
  try simp only [eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except_step, eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl

theorem eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except_loop : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop = AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except_loop
  try simp only [eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except_loop_body]
  try rfl

theorem eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except : AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except = AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.inactive_qm31_sum_except AspisV2Prover.aspis_prover.state_only_hiding.inactive_qm31_sum_except
  try simp only [eq_aspis_core_field_QM31_ZERO, eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except_loop]
  try rfl

theorem eq_aspis_prover_state_only_hiding_balance_qm31_copy_inactive : AspisV2ProverPin8.aspis_prover.state_only_hiding.balance_qm31_copy_inactive = AspisV2Prover.aspis_prover.state_only_hiding.balance_qm31_copy_inactive := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.balance_qm31_copy_inactive AspisV2Prover.aspis_prover.state_only_hiding.balance_qm31_copy_inactive
  try simp only [eq_aspis_core_field_QM31_ZERO, eq_aspis_core_field_QM31_sub, eq_aspis_prover_state_only_hiding_inactive_qm31_sum_except, eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl

theorem eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once {H : Type _} {T1 : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once H T1 = @AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once H T1 := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once
  rfl
private theorem eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once_app {H : Type _} {T1 : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (StateOnlyMaskNonceStoreInst : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T1) (c : aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure H T1) (tupled_args : aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once H T1 aspis_coredigestDigest32Inst StateOnlyMaskNonceStoreInst c tupled_args = @AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once H T1 aspis_coredigestDigest32Inst StateOnlyMaskNonceStoreInst c tupled_args := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once H T1)) aspis_coredigestDigest32Inst) StateOnlyMaskNonceStoreInst) c) tupled_args
private theorem eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once_app1 {H : Type _} {T1 : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once H T1 aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once H T1 aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once H T1) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError {H : Type _} {T1 : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1 = @AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1 := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError
  try simp only [eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once_app, eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_app {H : Type _} {T1 : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (StateOnlyMaskNonceStoreInst : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T1) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1 aspis_coredigestDigest32Inst StateOnlyMaskNonceStoreInst = @AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1 aspis_coredigestDigest32Inst StateOnlyMaskNonceStoreInst := congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1)) aspis_coredigestDigest32Inst) StateOnlyMaskNonceStoreInst
private theorem eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_app1 {H : Type _} {T1 : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1 aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1 aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref_closure_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError H T1) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_derive_state_only_mask_seed_from_entropy_ref {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref H = @AspisV2Prover.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref AspisV2Prover.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref
  try simp only [eq_aspis_core_state_only_hiding_StateOnlyHidingContext_encode, eq_aspis_prover_state_only_hiding_MASK_SEED_DOMAIN]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_derive_state_only_mask_seed_from_entropy_ref_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (precommit_binding : Array Std.U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext) (private_entropy : Array Std.U8 32#usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref H aspis_coredigestDigest32Inst hash precommit_binding context private_entropy = @AspisV2Prover.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref H aspis_coredigestDigest32Inst hash precommit_binding context private_entropy := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_derive_state_only_mask_seed_from_entropy_ref H)) aspis_coredigestDigest32Inst) hash) precommit_binding) context) private_entropy
private theorem eq_aspis_prover_state_only_hiding_derive_state_only_mask_seed_from_entropy_ref_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.derive_state_only_mask_seed_from_entropy_ref H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_derive_state_only_mask_seed_from_entropy_ref H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_first_inactive_row_step : AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row_step = AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row_step := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row_step AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row_step
  try simp only [eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl

theorem eq_aspis_prover_state_only_hiding_first_inactive_row_loop_body : AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row_loop.body = AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row_loop.body := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row_loop.body AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row_loop.body
  try simp only [eq_aspis_prover_state_only_hiding_first_inactive_row_step]
  try rfl

theorem eq_aspis_prover_state_only_hiding_first_inactive_row_loop : AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row_loop = AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row_loop := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row_loop AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row_loop
  try simp only [eq_aspis_prover_state_only_hiding_first_inactive_row_loop_body]
  try rfl

theorem eq_aspis_prover_state_only_hiding_first_inactive_row : AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row = AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.first_inactive_row AspisV2Prover.aspis_prover.state_only_hiding.first_inactive_row
  try simp only [eq_aspis_prover_state_only_hiding_first_inactive_row_loop, eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl

theorem eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_Insts_CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024_call_once : AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once = AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once
  try simp only [eq_aspis_prover_state_only_hiding_active_rows]
  try rfl

theorem eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_Insts_CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024 : AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024 = AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024 := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024 AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024
  try simp only [eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_Insts_CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024_call_once]
  try rfl

theorem eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_1_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once : AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once = AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once
  rfl

theorem eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_1_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError : AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError = AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError
  try simp only [eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_1_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_link : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.link = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.link := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.link AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.link
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_membership_hash_block_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_membership_hash_block_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_membership_hash_block_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_membership_hash_block_v1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_membership_hash_block_v1
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_path_base_row_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_path_base_row_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_path_base_row_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_path_base_row_v1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_path_base_row_v1
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_forest_private_path_links : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_private_path_links = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_private_path_links := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_private_path_links AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_private_path_links
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_link, eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_membership_hash_block_v1, eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_path_base_row_v1, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1.body
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_forest_private_path_links]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_ROWS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_endpoint_counts_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_endpoint_counts_loop : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_endpoint_counts_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_endpoint_counts : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_endpoint_counts_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_links_without_private_paths_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_links_without_private_paths_loop : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_links_without_private_paths_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_links_without_private_paths : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_links_without_private_paths_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_POOL_V1_PAIR_COPY_ROW_LINKS_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_link : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.link = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.link := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.link AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.link
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0.body = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0.body AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_link]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop0
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0.body = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0.body AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_link]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1.body = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1.body AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_link]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_endpoint_counts_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop.body = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop.body AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_endpoint_counts_loop : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts_loop
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_endpoint_counts_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_endpoint_counts : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.endpoint_counts
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_endpoint_counts_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_AUX_BLOCKS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_POSEIDON_BLOCKS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_BLOCKS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_BLOCKS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_BLOCKS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_BLOCKS
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_POSEIDON_ROW_END : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_POSEIDON_BLOCKS, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_AUX_ROW_START : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_START = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_START := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_START AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_START
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_POSEIDON_ROW_END]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_AUX_ROW_END : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_END = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_END := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_END AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_END
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_AUX_BLOCKS, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_AUX_ROW_START, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_VALUE_AUX_ROW_START : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_AUX_ROW_END]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_VALUE_AUX_ROW_START]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_VALUE_AUX_ROW_START]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PRIVATE_DIRECTIONS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_pool_v1_pair_path_base_row_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1 AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_AUX_ROW_START, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PRIVATE_DIRECTIONS, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_POOL_V1_PAIR_COPY_ROW_LINKS_V1, eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0, eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1, eq_aspis_statement_pool_v1_pair_tree_hiding_endpoint_counts, eq_aspis_statement_pool_v1_pair_tree_hiding_link, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW, eq_aspis_statement_pool_v1_pair_tree_profile_pool_v1_pair_path_base_row_v1]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_POOL_V1_PAIR_COPY_ROW_LINKS_V1, eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop0, eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1_loop1, eq_aspis_statement_pool_v1_pair_tree_hiding_link, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PRIVATE_DIRECTIONS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop0, eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1_loop1, eq_aspis_statement_pool_v1_pair_forest_hiding_endpoint_counts, eq_aspis_statement_pool_v1_pair_forest_hiding_links_without_private_paths, eq_aspis_statement_pool_v1_pair_tree_hiding_build_pool_v1_pair_copy_row_schedule_v1]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_copy_active_rows_v1_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop.body
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_copy_active_rows_v1_loop : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1_loop
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_copy_active_rows_v1_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_copy_active_rows_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1, eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_copy_active_rows_v1_loop]
  try rfl

theorem eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows : AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows = AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows AspisV2Prover.aspis_prover.state_only_hiding.pool_v1_pair_forest_copy_active_rows
  try simp only [eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_Insts_CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024, eq_aspis_prover_state_only_hiding_pool_v1_pair_forest_copy_active_rows_closure_1_Insts_CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError, eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_copy_active_rows_v1]
  try rfl

theorem eq_aspis_prover_state_only_hiding_sample_m31_into_loop_body {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop.body H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop.body H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop.body AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop.body
  try simp only [eq_aspis_prover_state_only_hiding_SeedExpander_m31_app, eq_aspis_prover_state_only_hiding_SeedExpander_m31_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_m31_into_loop_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (count : Std.Usize) (expander : aspis_prover.state_only_hiding.SeedExpander H) (values : alloc.vec.Vec aspis_core.field.M31) (index : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop.body H aspis_coredigestDigest32Inst count expander values index = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop.body H aspis_coredigestDigest32Inst count expander values index := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_m31_into_loop_body H)) aspis_coredigestDigest32Inst) count) expander) values) index
private theorem eq_aspis_prover_state_only_hiding_sample_m31_into_loop_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop.body H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop.body H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_m31_into_loop_body H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_m31_into_loop {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop
  try simp only [eq_aspis_prover_state_only_hiding_sample_m31_into_loop_body_app, eq_aspis_prover_state_only_hiding_sample_m31_into_loop_body_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_m31_into_loop_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (values : alloc.vec.Vec aspis_core.field.M31) (count : Std.Usize) (index : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop H aspis_coredigestDigest32Inst expander values count index = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop H aspis_coredigestDigest32Inst expander values count index := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_m31_into_loop H)) aspis_coredigestDigest32Inst) expander) values) count) index
private theorem eq_aspis_prover_state_only_hiding_sample_m31_into_loop_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into_loop H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into_loop H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_m31_into_loop H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_m31_into {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into
  try simp only [eq_aspis_prover_state_only_hiding_sample_m31_into_loop_app, eq_aspis_prover_state_only_hiding_sample_m31_into_loop_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_m31_into_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (values : alloc.vec.Vec aspis_core.field.M31) (count : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into H aspis_coredigestDigest32Inst expander values count = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into H aspis_coredigestDigest32Inst expander values count := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_m31_into H)) aspis_coredigestDigest32Inst) expander) values) count
private theorem eq_aspis_prover_state_only_hiding_sample_m31_into_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_m31_into H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_m31_into H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_m31_into H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_mask_cells {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_cells H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_cells H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_cells AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_cells
  try simp only [eq_aspis_prover_state_only_hiding_sample_m31_into_app, eq_aspis_prover_state_only_hiding_sample_m31_into_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_mask_cells_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (count : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_cells H aspis_coredigestDigest32Inst expander count = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_cells H aspis_coredigestDigest32Inst expander count := congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_mask_cells H)) aspis_coredigestDigest32Inst) expander) count
private theorem eq_aspis_prover_state_only_hiding_sample_mask_cells_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_cells H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_cells H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_mask_cells H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_mask_column {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_column H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_column H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_column AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_column
  try simp only [eq_aspis_prover_state_only_hiding_balance_m31_copy_inactive, eq_aspis_prover_state_only_hiding_sample_m31_into_app, eq_aspis_prover_state_only_hiding_sample_m31_into_app1, eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_mask_column_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (active : Array Bool 1024#usize) (dependent : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_column H aspis_coredigestDigest32Inst expander active dependent = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_column H aspis_coredigestDigest32Inst expander active dependent := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_mask_column H)) aspis_coredigestDigest32Inst) expander) active) dependent
private theorem eq_aspis_prover_state_only_hiding_sample_mask_column_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_column H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_column H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_mask_column H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_mask_columns {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_columns H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_columns H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_columns AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_columns
  try simp only [eq_aspis_prover_state_only_hiding_sample_mask_column_app, eq_aspis_prover_state_only_hiding_sample_mask_column_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_mask_columns_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (active : Array Bool 1024#usize) (dependent : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_columns H aspis_coredigestDigest32Inst expander active dependent = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_columns H aspis_coredigestDigest32Inst expander active dependent := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_mask_columns H)) aspis_coredigestDigest32Inst) expander) active) dependent
private theorem eq_aspis_prover_state_only_hiding_sample_mask_columns_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_columns H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_columns H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_mask_columns H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_body {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop.body H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop.body H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop.body AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop.body
  try simp only [eq_aspis_prover_state_only_hiding_SeedExpander_qm31_app, eq_aspis_prover_state_only_hiding_SeedExpander_qm31_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (count : Std.Usize) (expander : aspis_prover.state_only_hiding.SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (index : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop.body H aspis_coredigestDigest32Inst count expander values index = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop.body H aspis_coredigestDigest32Inst count expander values index := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_body H)) aspis_coredigestDigest32Inst) count) expander) values) index
private theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop.body H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop.body H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_body H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_loop {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop
  try simp only [eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_body_app, eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_body_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (count : Std.Usize) (index : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop H aspis_coredigestDigest32Inst expander values count index = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop H aspis_coredigestDigest32Inst expander values count index := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_qm31_into_loop H)) aspis_coredigestDigest32Inst) expander) values) count) index
private theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into_loop H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into_loop H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_qm31_into_loop H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_qm31_into {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into
  try simp only [eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_app, eq_aspis_prover_state_only_hiding_sample_qm31_into_loop_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (count : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into H aspis_coredigestDigest32Inst expander values count = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into H aspis_coredigestDigest32Inst expander values count := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_qm31_into H)) aspis_coredigestDigest32Inst) expander) values) count
private theorem eq_aspis_prover_state_only_hiding_sample_qm31_into_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_qm31_into H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_qm31_into H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_qm31_into H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_mask_g {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_g H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_g H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_g AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_g
  try simp only [eq_aspis_prover_state_only_hiding_balance_qm31_copy_inactive, eq_aspis_prover_state_only_hiding_sample_qm31_into_app, eq_aspis_prover_state_only_hiding_sample_qm31_into_app1, eq_aspis_statement_state_only_poseidon_STATE_ONLY_POSEIDON_TRACE_ROWS]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_mask_g_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (active : Array Bool 1024#usize) (dependent : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_g H aspis_coredigestDigest32Inst expander active dependent = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_g H aspis_coredigestDigest32Inst expander active dependent := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_mask_g H)) aspis_coredigestDigest32Inst) expander) active) dependent
private theorem eq_aspis_prover_state_only_hiding_sample_mask_g_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_g H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_g H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_mask_g H) aspis_coredigestDigest32Inst

theorem eq_aspis_prover_state_only_hiding_sample_mask_h1_padding_row {H : Type _} : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_row H = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_row H := by
  unfold AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_row AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_row
  try simp only [eq_aspis_core_field_QM31_ZERO, eq_aspis_prover_state_only_hiding_SeedExpander_qm31_app, eq_aspis_prover_state_only_hiding_SeedExpander_qm31_app1]
  try rfl
private theorem eq_aspis_prover_state_only_hiding_sample_mask_h1_padding_row_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (expander : aspis_prover.state_only_hiding.SeedExpander H) (row : Std.Usize) (is_active : Bool) (dependent : Std.Usize) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_row H aspis_coredigestDigest32Inst expander row is_active dependent = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_row H aspis_coredigestDigest32Inst expander row is_active dependent := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_prover_state_only_hiding_sample_mask_h1_padding_row H)) aspis_coredigestDigest32Inst) expander) row) is_active) dependent
private theorem eq_aspis_prover_state_only_hiding_sample_mask_h1_padding_row_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.aspis_prover.state_only_hiding.sample_mask_h1_padding_row H aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_row H aspis_coredigestDigest32Inst := congrFun (@eq_aspis_prover_state_only_hiding_sample_mask_h1_padding_row H) aspis_coredigestDigest32Inst

theorem eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop = AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop
  try simp only [eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f = AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.successor_point_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.successor_point_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f = AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.xor12_point_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f AspisV2Prover.aspis_statement.pool_v1.f5_poseidon.xor12_point_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.COPY_PATTERNS_24_COUNT
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GL_LOCALS : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GL_LOCALS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GL_OFFSETS : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GL_OFFSETS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GPL_LOCALS : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GPL_LOCALS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GPL_OFFSETS : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GPL_OFFSETS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_GPL_PATS : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GPL_PATS = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GPL_PATS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.GPL_PATS AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.GPL_PATS
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_N_GL : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.N_GL = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.N_GL := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.N_GL AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.N_GL
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.N_SCRATCH
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body {N : Std.Usize} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body_app {N : Std.Usize} (x : aspis_core.field.quintic.Prepared) (out : Array aspis_core.field.quintic.Quintic N) (idx : Std.Usize) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N x out idx = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N x out idx := congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body N)) x) out) idx
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body_app1 {N : Std.Usize} (x : aspis_core.field.quintic.Prepared) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N x = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body N x := congrFun (@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body N) x

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0 {N : Std.Usize} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body_app, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_body_app1]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_app {N : Std.Usize} (out : Array aspis_core.field.quintic.Quintic N) (x : aspis_core.field.quintic.Prepared) (idx : Std.Usize) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N out x idx = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N out x idx := congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0 N)) out) x) idx
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_app1 {N : Std.Usize} (out : Array aspis_core.field.quintic.Quintic N) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N out = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 N out := congrFun (@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0 N) out

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body {N : Std.Usize} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_new, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_app, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_loop0_app1]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body_app {N : Std.Usize} (coords : Slice aspis_core.field.quintic.Quintic) (out : Array aspis_core.field.quintic.Quintic N) (len : Std.Usize) (bit : Std.Usize) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N coords out len bit = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N coords out len bit := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body N)) coords) out) len) bit
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body_app1 {N : Std.Usize} (coords : Slice aspis_core.field.quintic.Quintic) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N coords = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body N coords := congrFun (@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body N) coords

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0 {N : Std.Usize} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body_app, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_body_app1]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_app {N : Std.Usize} (coords : Slice aspis_core.field.quintic.Quintic) (out : Array aspis_core.field.quintic.Quintic N) (len : Std.Usize) (bit : Std.Usize) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N coords out len bit = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N coords out len bit := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0 N)) coords) out) len) bit
private theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_app1 {N : Std.Usize} (coords : Slice aspis_core.field.quintic.Quintic) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N coords = @AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0 N coords := congrFun (@eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0 N) coords

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_app, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand_loop0_app1]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_boxed_at_point : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_expand]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_row : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.row = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.row := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.row AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.Selectors24.row
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_slice_sum_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_slice_sum_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_slice_sum_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_slice_sum : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_slice_sum_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_build_copy_helper_f5w24_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_copy_residual_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.copy_residual_24
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_TAG_BASE : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24.TAG_BASE
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1, eq_aspis_statement_pool_v1_f5w24_copy_N_SCRATCH]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_raw, eq_aspis_statement_pool_v1_f5w24_copy_GPL_LOCALS, eq_aspis_statement_pool_v1_f5w24_copy_GPL_PATS, eq_aspis_statement_pool_v1_f5w24_copy_N_GL]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop2_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_red1, eq_aspis_statement_pool_v1_f5w24_copy_COPY_PATTERNS_24_COUNT]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop2 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24_loop2_loop2
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_evaluate_pair_with_selectors_24_loop2_loop2_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_link_weight_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.link_weight_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.link_weight_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.link_weight_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.link_weight_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_DenseDot_push, eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_statement_pool_v1_f5w24_copy_pattern_values_windowed_24_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31
  try simp only [eq_aspis_core_field_quintic_red_u64]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_poseidon24_INTERNAL_SHIFTS_24 : AspisV2ProverPin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 = AspisV2Prover.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 AspisV2Prover.aspis_statement.poseidon24.INTERNAL_SHIFTS_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1, eq_aspis_statement_poseidon24_INTERNAL_SHIFTS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_red1, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f_loop1]
  try rfl

theorem eq_aspis_statement_poseidon24_INTERNAL_24 : AspisV2ProverPin8.aspis_statement.poseidon24.INTERNAL_24 = AspisV2Prover.aspis_statement.poseidon24.INTERNAL_24 := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.INTERNAL_24 AspisV2Prover.aspis_statement.poseidon24.INTERNAL_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_core_field_quintic_m31_dot, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f, eq_aspis_statement_poseidon24_INTERNAL_24]
  try rfl

theorem eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24 : AspisV2ProverPin8.aspis_statement.poseidon24.EXTERNAL_FINAL_24 = AspisV2Prover.aspis_statement.poseidon24.EXTERNAL_FINAL_24 := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.EXTERNAL_FINAL_24 AspisV2Prover.aspis_statement.poseidon24.EXTERNAL_FINAL_24
  rfl

theorem eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24 : AspisV2ProverPin8.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 = AspisV2Prover.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.EXTERNAL_INITIAL_24 AspisV2Prover.aspis_statement.poseidon24.EXTERNAL_INITIAL_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31, eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31, eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f_loop1]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f_loop1, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]
  try rfl

theorem eq_aspis_statement_poseidon24_POSEIDON24_RATE : AspisV2ProverPin8.aspis_statement.poseidon24.POSEIDON24_RATE = AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_RATE := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.POSEIDON24_RATE AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_RATE
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_statement_poseidon24_POSEIDON24_RATE]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add_m31, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add_m31, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop1, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop2, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_pow5, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_m31_dot, eq_aspis_core_field_quintic_pack_base4, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_poseidon_internal_linear_lazy_24_f, eq_aspis_statement_poseidon24_INTERNAL_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_pack_base4, eq_aspis_core_field_quintic_sum_products4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f = AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f AspisV2Prover.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_full_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f, eq_aspis_statement_pool_v1_f5w24_poseidon_evaluate_poseidon24_quad_f_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_H1_COL_W24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.H1_COL_W24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_H2_COL_W24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.H2_COL_W24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.VALUE_AUX_BLOCK
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_pack_base4, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_occupancy_lanes_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_row, eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  try simp only [eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_preweighted
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_sum_high : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.sum_high AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.sum_high
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_statement_pool_v1_f5w24_terminal_sum_high_loop0]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared, eq_aspis_statement_pool_v1_f5w24_terminal_sum_high]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut
  try simp only [eq_aspis_core_field_quintic_ScalarDot_new]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut
  try simp only [eq_aspis_core_field_quintic_ScalarDot_new]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot.call_mut
  try simp only [eq_aspis_core_field_quintic_ScalarDot_new]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeScalarDot]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_finish_bucket : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket
  try simp only [eq_aspis_core_field_quintic_Prepared_mul, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_ScalarDot_finish, eq_aspis_core_field_quintic_pack_base4]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body
  try simp only [eq_aspis_core_field_quintic_ScalarDot_push]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest_loop]
  try rfl

theorem eq_aspis_statement_poseidon24_PAIR_EMPTY_ROOTS_24 : AspisV2ProverPin8.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 = AspisV2Prover.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 AspisV2Prover.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest, eq_aspis_statement_poseidon24_PAIR_EMPTY_ROOTS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop.body
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.bounded_append_carry
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_anchor_root : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_nullifier : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_finish_bucket, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_push_digest, eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_loop, eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_anchor_root, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_nullifier]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_core_field_quintic_Quintic_square, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_lift_m31 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.lift_m31 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.lift_m31
  try simp only [eq_aspis_core_field_quintic_Quintic_from_m31]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_statement_pool_v1_f5w24_copy_Selectors24_row, eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted, eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared, eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop0, eq_aspis_statement_pool_v1_f5w24_terminal_add_value_lanes_24_loop1, eq_aspis_statement_pool_v1_f5w24_terminal_lift_m31, eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.equality_value_24
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_statement_pool_v1_f5w24_terminal_equality_value_24_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop1_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop1 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop1_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop2_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop2 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_terminal_f5w24_loop2_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop.body
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31, eq_aspis_statement_poseidon24_PAIR_EMPTY_ROOTS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PAIR_CAPACITY_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24]
  try rfl

theorem eq_core_option_Option_Insts_CoreCmpPartialEqOption {T : Type _} : @AspisV2ProverPin8.core.option.Option.Insts.CoreCmpPartialEqOption T = @AspisV2Prover.core.option.Option.Insts.CoreCmpPartialEqOption T := by
  unfold AspisV2ProverPin8.core.option.Option.Insts.CoreCmpPartialEqOption AspisV2Prover.core.option.Option.Insts.CoreCmpPartialEqOption
  rfl
private theorem eq_core_option_Option_Insts_CoreCmpPartialEqOption_app {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) : @AspisV2ProverPin8.core.option.Option.Insts.CoreCmpPartialEqOption T cmpPartialEqInst = @AspisV2Prover.core.option.Option.Insts.CoreCmpPartialEqOption T cmpPartialEqInst := congrFun ((@eq_core_option_Option_Insts_CoreCmpPartialEqOption T)) cmpPartialEqInst

theorem eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_terminal.validate_transition_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry, eq_aspis_statement_pool_v1_f5w24_terminal_validate_transition_24_loop, eq_aspis_statement_pool_v1_f5w24_types_PAIR_CAPACITY_24, eq_core_option_Option_Insts_CoreCmpPartialEqOption_app]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_AUX_COLS_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.AUX_COLS_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.AUX_COLS_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.AUX_COLS_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.AUX_COLS_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_STATE_COLS_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.STATE_COLS_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.STATE_COLS_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.STATE_COLS_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.STATE_COLS_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_BASE_COLS_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.BASE_COLS_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.BASE_COLS_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.BASE_COLS_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.BASE_COLS_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_AUX_COLS_24, eq_aspis_statement_pool_v1_f5w24_trace_STATE_COLS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_TRACE_ROWS_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.TRACE_ROWS_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.TRACE_ROWS_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.TRACE_ROWS_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.TRACE_ROWS_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_Trace24_Insts_CoreCloneClone_clone : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone
  try simp only [eq_aspis_core_field_M31_Insts_CoreCloneClone]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_Trace24_base_column_array : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.Trace24.base_column_array = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24.base_column_array := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.Trace24.base_column_array AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24.base_column_array
  try simp only [eq_aspis_core_field_M31_Insts_CoreMarkerCopy, eq_aspis_statement_pool_v1_f5w24_trace_STATE_COLS_24]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0.body
  try simp only [eq_aspis_core_field_P]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0 = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_body {F : Type _} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body F = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body F := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body
  try simp only [eq_aspis_core_field_P, eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_loop0]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_body_app {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) (hash : F) (seed : Array Std.U8 32#usize) (counter : Std.U64) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body F aspis_coredigestDigest32Inst hash seed counter = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body F aspis_coredigestDigest32Inst hash seed counter := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_body F)) aspis_coredigestDigest32Inst) hash) seed) counter
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_body_app1 {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body F aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0.body F aspis_coredigestDigest32Inst := congrFun (@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_body F) aspis_coredigestDigest32Inst

theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0 {F : Type _} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0 F = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0 F := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_body_app, eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_body_app1]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_app {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) (hash : F) (seed : Array Std.U8 32#usize) (counter : Std.U64) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0 F aspis_coredigestDigest32Inst hash seed counter = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0 F aspis_coredigestDigest32Inst hash seed counter := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0 F)) aspis_coredigestDigest32Inst) hash) seed) counter
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_app1 {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0 F aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw_loop0 F aspis_coredigestDigest32Inst := congrFun (@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0 F) aspis_coredigestDigest32Inst

theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw {F : Type _} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw F = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw F := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_app, eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_loop0_app1]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_app {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) (hash : F) (seed : Array Std.U8 32#usize) (counter : Std.U64) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw F aspis_coredigestDigest32Inst hash seed counter = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw F aspis_coredigestDigest32Inst hash seed counter := congrFun (congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw F)) aspis_coredigestDigest32Inst) hash) seed) counter
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_app1 {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw F aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24.draw F aspis_coredigestDigest32Inst := congrFun (@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw F) aspis_coredigestDigest32Inst

theorem eq_aspis_statement_pool_v1_f5w24_trace_is_free_base_cell_24_B63_FREE : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24.B63_FREE = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24.B63_FREE := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24.B63_FREE AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24.B63_FREE
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_is_free_base_cell_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.is_free_base_cell_24
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_BASE_COLS_24, eq_aspis_statement_pool_v1_f5w24_trace_STATE_COLS_24, eq_aspis_statement_pool_v1_f5w24_trace_TRACE_ROWS_24, eq_aspis_statement_pool_v1_f5w24_trace_is_free_base_cell_24_B63_FREE]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_body {F : Type _} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body F = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body F := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_STATE_COLS_24, eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_app, eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_draw_app1, eq_aspis_statement_pool_v1_f5w24_trace_is_free_base_cell_24]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_body_app {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) (hash : F) (seed : Array Std.U8 32#usize) (col : Std.Usize) (iter : core.ops.range.Range Std.Usize) (trace : aspis_statement.pool_v1.f5w24_trace.Trace24) (counter : Std.U64) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body F aspis_coredigestDigest32Inst hash seed col iter trace counter = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body F aspis_coredigestDigest32Inst hash seed col iter trace counter := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_body F)) aspis_coredigestDigest32Inst) hash) seed) col) iter) trace) counter
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_body_app1 {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body F aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0.body F aspis_coredigestDigest32Inst := congrFun (@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_body F) aspis_coredigestDigest32Inst

theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0 {F : Type _} : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 F = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 F := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_body_app, eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_body_app1]
  try rfl
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_app {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) (iter : core.ops.range.Range Std.Usize) (trace : aspis_statement.pool_v1.f5w24_trace.Trace24) (hash : F) (seed : Array Std.U8 32#usize) (counter : Std.U64) (col : Std.Usize) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 F aspis_coredigestDigest32Inst iter trace hash seed counter col = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 F aspis_coredigestDigest32Inst iter trace hash seed counter col := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0 F)) aspis_coredigestDigest32Inst) iter) trace) hash) seed) counter) col
private theorem eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0_app1 {F : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 F) : @AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 F aspis_coredigestDigest32Inst = @AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24_loop0_loop0 F aspis_coredigestDigest32Inst := congrFun (@eq_aspis_statement_pool_v1_f5w24_trace_apply_hiding_noise_24_loop0_loop0 F) aspis_coredigestDigest32Inst

theorem eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_ELEMS : AspisV2ProverPin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS = AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_ELEMS
  rfl

theorem eq_aspis_statement_poseidon24_encode_digest24_canonical_loop_body : AspisV2ProverPin8.aspis_statement.poseidon24.encode_digest24_canonical_loop.body = AspisV2Prover.aspis_statement.poseidon24.encode_digest24_canonical_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.encode_digest24_canonical_loop.body AspisV2Prover.aspis_statement.poseidon24.encode_digest24_canonical_loop.body
  try simp only [eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_ELEMS]
  try rfl

theorem eq_aspis_statement_poseidon24_encode_digest24_canonical_loop : AspisV2ProverPin8.aspis_statement.poseidon24.encode_digest24_canonical_loop = AspisV2Prover.aspis_statement.poseidon24.encode_digest24_canonical_loop := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.encode_digest24_canonical_loop AspisV2Prover.aspis_statement.poseidon24.encode_digest24_canonical_loop
  try simp only [eq_aspis_statement_poseidon24_encode_digest24_canonical_loop_body]
  try rfl

theorem eq_aspis_statement_poseidon24_encode_digest24_canonical : AspisV2ProverPin8.aspis_statement.poseidon24.encode_digest24_canonical = AspisV2Prover.aspis_statement.poseidon24.encode_digest24_canonical := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.encode_digest24_canonical AspisV2Prover.aspis_statement.poseidon24.encode_digest24_canonical
  try simp only [eq_aspis_statement_poseidon24_encode_digest24_canonical_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body AspisV2Prover.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop.body
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24, eq_aspis_statement_poseidon24_encode_digest24_canonical]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop AspisV2Prover.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode_loop
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode AspisV2Prover.aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24.encode
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode_loop, eq_aspis_statement_poseidon24_encode_digest24_canonical]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_MAGIC_TRANSFER_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_types.MAGIC_TRANSFER_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_MAGIC_WITHDRAWAL_24 : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24 AspisV2Prover.aspis_statement.pool_v1.f5w24_types.MAGIC_WITHDRAWAL_24
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PAYMENT_STATEMENT_24_BYTES : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PairVerifiedAfterstate24_encode : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairVerifiedAfterstate24.encode
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode]
  try rfl

theorem eq_aspis_statement_poseidon24_digest24_canonical_loop_body : AspisV2ProverPin8.aspis_statement.poseidon24.digest24_canonical_loop.body = AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.digest24_canonical_loop.body AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop.body
  try simp only [eq_aspis_core_field_P, eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_ELEMS]
  try rfl

theorem eq_aspis_statement_poseidon24_digest24_canonical_loop : AspisV2ProverPin8.aspis_statement.poseidon24.digest24_canonical_loop = AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.digest24_canonical_loop AspisV2Prover.aspis_statement.poseidon24.digest24_canonical_loop
  try simp only [eq_aspis_statement_poseidon24_digest24_canonical_loop_body]
  try rfl

theorem eq_aspis_statement_poseidon24_digest24_canonical : AspisV2ProverPin8.aspis_statement.poseidon24.digest24_canonical = AspisV2Prover.aspis_statement.poseidon24.digest24_canonical := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.digest24_canonical AspisV2Prover.aspis_statement.poseidon24.digest24_canonical
  try simp only [eq_aspis_statement_poseidon24_digest24_canonical_loop]
  try rfl

theorem eq_aspis_statement_spend_VALUE_LIMIT : AspisV2ProverPin8.aspis_statement.spend.VALUE_LIMIT = AspisV2Prover.aspis_statement.spend.VALUE_LIMIT := by
  unfold AspisV2ProverPin8.aspis_statement.spend.VALUE_LIMIT AspisV2Prover.aspis_statement.spend.VALUE_LIMIT
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.validate
  try simp only [eq_aspis_core_field_P, eq_aspis_statement_poseidon24_digest24_canonical, eq_aspis_statement_spend_VALUE_LIMIT]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_encode : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_MAGIC_TRANSFER_24, eq_aspis_statement_pool_v1_f5w24_types_MAGIC_WITHDRAWAL_24, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate, eq_aspis_statement_poseidon24_encode_digest24_canonical]
  try rfl

theorem eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_BYTES : AspisV2ProverPin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES = AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES AspisV2Prover.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_TREE_STATE_24_BYTES : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES AspisV2Prover.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_TREE_DEPTH_24, eq_aspis_statement_poseidon24_POSEIDON24_DIGEST_BYTES]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes
  try simp only [eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode, eq_aspis_statement_pool_v1_f5w24_types_PAYMENT_STATEMENT_24_BYTES, eq_aspis_statement_pool_v1_f5w24_types_PairVerifiedAfterstate24_encode, eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_encode, eq_aspis_statement_pool_v1_f5w24_types_TREE_STATE_24_BYTES]
  try rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_asset_id : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.asset_id
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_deployment_domain : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_fee_amount : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.fee_amount
  rfl

theorem eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_pool : AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool = AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool AspisV2Prover.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.pool
  rfl

theorem eq_aspis_statement_pool_v1_fee_conservation_partial_bit_cell : AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.partial_bit_cell = AspisV2Prover.aspis_statement.pool_v1.fee_conservation.partial_bit_cell := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.partial_bit_cell AspisV2Prover.aspis_statement.pool_v1.fee_conservation.partial_bit_cell
  rfl

theorem eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut : AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut = AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  try simp only [eq_aspis_statement_pool_v1_fee_conservation_partial_bit_cell]
  try rfl

theorem eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeBool_call_once : AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once = AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
  try simp only [eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut]
  try rfl

theorem eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeBool : AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool = AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
  try simp only [eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeBool_call_once]
  try rfl

theorem eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnMutTupleUsizeBool : AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool = AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
  try simp only [eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut, eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeBool]
  try rfl

theorem eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell : AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell = AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell
  try simp only [eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell_closure_Insts_CoreOpsFunctionFnMutTupleUsizeBool]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_forest_path_aux_cell_is_used_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_path_base_row_v1]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_forest_path_aux_cell_is_used_loop : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_forest_path_aux_cell_is_used_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_forest_path_aux_cell_is_used : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_forest_path_aux_cell_is_used_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_occupancy_aux_cell_is_used : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.occupancy_aux_cell_is_used = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.occupancy_aux_cell_is_used := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.occupancy_aux_cell_is_used AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.occupancy_aux_cell_is_used
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_path_aux_cell_is_used_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop.body = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop.body AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_pool_v1_pair_path_base_row_v1]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_path_aux_cell_is_used_loop : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_path_aux_cell_is_used_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_path_aux_cell_is_used : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_path_aux_cell_is_used_loop, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_PRIVATE_DIRECTIONS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_value_aux_cell_is_used_loop_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body
  try simp only [eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_VALUE_AUX_ROW_START]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_value_aux_cell_is_used_loop : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_value_aux_cell_is_used_loop_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_value_aux_cell_is_used : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_value_aux_cell_is_used_loop]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_COLUMNS : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS = AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS AspisV2Prover.aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS
  rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_pool_v1_pair_aux_cell_is_relation_used_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1
  try simp only [eq_aspis_statement_pool_v1_pair_tree_hiding_occupancy_aux_cell_is_used, eq_aspis_statement_pool_v1_pair_tree_hiding_path_aux_cell_is_used, eq_aspis_statement_pool_v1_pair_tree_hiding_value_aux_cell_is_used, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_POSEIDON_ROW_END, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_COLUMNS, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_forest_aux_cell_is_used : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_aux_cell_is_used = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_aux_cell_is_used := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_aux_cell_is_used AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_aux_cell_is_used
  try simp only [eq_aspis_statement_pool_v1_fee_conservation_is_partial_bit_cell, eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1, eq_aspis_statement_pool_v1_pair_forest_hiding_forest_path_aux_cell_is_used, eq_aspis_statement_pool_v1_pair_tree_hiding_pool_v1_pair_aux_cell_is_relation_used_v1, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_forest_poseidon_row : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_poseidon_row = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_poseidon_row := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.forest_poseidon_row AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.forest_poseidon_row
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_tree_hiding_POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1 = AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1 AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1
  rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cell_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_forest_aux_cell_is_used, eq_aspis_statement_pool_v1_pair_forest_hiding_forest_poseidon_row, eq_aspis_statement_pool_v1_pair_tree_hiding_POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_BLOCK_ROWS, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_COLUMNS, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0.body
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cell_v1]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_body : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0.body
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_loop0, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_ROWS]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1_loop0
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0_body]
  try rfl

theorem eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1 : AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 = AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1
  try simp only [eq_aspis_statement_pool_v1_pair_forest_hiding_build_pool_v1_pair_forest_copy_row_schedule_v1, eq_aspis_statement_pool_v1_pair_forest_hiding_pool_v1_pair_forest_relation_free_mask_cells_v1_loop0, eq_aspis_statement_pool_v1_pair_tree_profile_POOL_V1_PAIR_TRACE_COLUMNS]
  try rfl

theorem eq_aspis_statement_poseidon2_MERKLE_NODE_COMPRESSION_V3_TWEAK : AspisV2ProverPin8.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK = AspisV2Prover.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK AspisV2Prover.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
  rfl

theorem eq_aspis_statement_poseidon24_DOMAIN_CHANGE_SALT : AspisV2ProverPin8.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT = AspisV2Prover.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT AspisV2Prover.aspis_statement.poseidon24.DOMAIN_CHANGE_SALT
  rfl

theorem eq_aspis_statement_poseidon24_DOMAIN_RECIPIENT_SALT : AspisV2ProverPin8.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT = AspisV2Prover.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT := by
  unfold AspisV2ProverPin8.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT AspisV2Prover.aspis_statement.poseidon24.DOMAIN_RECIPIENT_SALT
  rfl

theorem eq_aspis_statement_spend_DOMAIN_NOTE : AspisV2ProverPin8.aspis_statement.spend.DOMAIN_NOTE = AspisV2Prover.aspis_statement.spend.DOMAIN_NOTE := by
  unfold AspisV2ProverPin8.aspis_statement.spend.DOMAIN_NOTE AspisV2Prover.aspis_statement.spend.DOMAIN_NOTE
  rfl

theorem eq_aspis_statement_spend_DOMAIN_NULLIFIER : AspisV2ProverPin8.aspis_statement.spend.DOMAIN_NULLIFIER = AspisV2Prover.aspis_statement.spend.DOMAIN_NULLIFIER := by
  unfold AspisV2ProverPin8.aspis_statement.spend.DOMAIN_NULLIFIER AspisV2Prover.aspis_statement.spend.DOMAIN_NULLIFIER
  rfl

theorem eq_f5w24_format_BASE_COLS : AspisV2ProverPin8.f5w24_format.BASE_COLS = AspisV2Prover.f5w24_format.BASE_COLS := by
  unfold AspisV2ProverPin8.f5w24_format.BASE_COLS AspisV2Prover.f5w24_format.BASE_COLS
  rfl

theorem eq_f5w24_format_F_BYTES : AspisV2ProverPin8.f5w24_format.F_BYTES = AspisV2Prover.f5w24_format.F_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.F_BYTES AspisV2Prover.f5w24_format.F_BYTES
  rfl

theorem eq_f5w24_format_C1_POINT_BYTES : AspisV2ProverPin8.f5w24_format.C1_POINT_BYTES = AspisV2Prover.f5w24_format.C1_POINT_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.C1_POINT_BYTES AspisV2Prover.f5w24_format.C1_POINT_BYTES
  try simp only [eq_f5w24_format_BASE_COLS, eq_f5w24_format_F_BYTES]
  try rfl

theorem eq_f5w24_format_C1_LEAF_BYTES : AspisV2ProverPin8.f5w24_format.C1_LEAF_BYTES = AspisV2Prover.f5w24_format.C1_LEAF_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.C1_LEAF_BYTES AspisV2Prover.f5w24_format.C1_LEAF_BYTES
  try simp only [eq_f5w24_format_C1_POINT_BYTES]
  try rfl

theorem eq_f5w24_format_C2_POINT_BYTES : AspisV2ProverPin8.f5w24_format.C2_POINT_BYTES = AspisV2Prover.f5w24_format.C2_POINT_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.C2_POINT_BYTES AspisV2Prover.f5w24_format.C2_POINT_BYTES
  try simp only [eq_f5w24_format_F_BYTES]
  try rfl

theorem eq_f5w24_format_C2_LEAF_BYTES : AspisV2ProverPin8.f5w24_format.C2_LEAF_BYTES = AspisV2Prover.f5w24_format.C2_LEAF_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.C2_LEAF_BYTES AspisV2Prover.f5w24_format.C2_LEAF_BYTES
  try simp only [eq_f5w24_format_C2_POINT_BYTES]
  try rfl

theorem eq_f5w24_format_G_BYTES : AspisV2ProverPin8.f5w24_format.G_BYTES = AspisV2Prover.f5w24_format.G_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.G_BYTES AspisV2Prover.f5w24_format.G_BYTES
  rfl

theorem eq_f5w24_format_CERTIFICATE_BYTES : AspisV2ProverPin8.f5w24_format.CERTIFICATE_BYTES = AspisV2Prover.f5w24_format.CERTIFICATE_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.CERTIFICATE_BYTES AspisV2Prover.f5w24_format.CERTIFICATE_BYTES
  try simp only [eq_f5w24_format_G_BYTES]
  try rfl

theorem eq_f5w24_format_COLS : AspisV2ProverPin8.f5w24_format.COLS = AspisV2Prover.f5w24_format.COLS := by
  unfold AspisV2ProverPin8.f5w24_format.COLS AspisV2Prover.f5w24_format.COLS
  rfl

theorem eq_f5w24_format_FINAL_BYTES : AspisV2ProverPin8.f5w24_format.FINAL_BYTES = AspisV2Prover.f5w24_format.FINAL_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.FINAL_BYTES AspisV2Prover.f5w24_format.FINAL_BYTES
  try simp only [eq_f5w24_format_G_BYTES]
  try rfl

theorem eq_f5w24_format_FOLDED_LEAF_BYTES : AspisV2ProverPin8.f5w24_format.FOLDED_LEAF_BYTES = AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.FOLDED_LEAF_BYTES AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES
  try simp only [eq_f5w24_format_G_BYTES]
  try rfl

theorem eq_f5w24_format_FOLDED_ROOT_BYTES : AspisV2ProverPin8.f5w24_format.FOLDED_ROOT_BYTES = AspisV2Prover.f5w24_format.FOLDED_ROOT_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.FOLDED_ROOT_BYTES AspisV2Prover.f5w24_format.FOLDED_ROOT_BYTES
  rfl

theorem eq_f5w24_format_FOLD_ROUND_COEFFS : AspisV2ProverPin8.f5w24_format.FOLD_ROUND_COEFFS = AspisV2Prover.f5w24_format.FOLD_ROUND_COEFFS := by
  unfold AspisV2ProverPin8.f5w24_format.FOLD_ROUND_COEFFS AspisV2Prover.f5w24_format.FOLD_ROUND_COEFFS
  rfl

theorem eq_f5w24_format_QUERIES : AspisV2ProverPin8.f5w24_format.QUERIES = AspisV2Prover.f5w24_format.QUERIES := by
  unfold AspisV2ProverPin8.f5w24_format.QUERIES AspisV2Prover.f5w24_format.QUERIES
  rfl

theorem eq_f5w24_format_GEOMETRY_BYTES : AspisV2ProverPin8.f5w24_format.GEOMETRY_BYTES = AspisV2Prover.f5w24_format.GEOMETRY_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.GEOMETRY_BYTES AspisV2Prover.f5w24_format.GEOMETRY_BYTES
  try simp only [eq_f5w24_format_QUERIES]
  try rfl

theorem eq_f5w24_format_HEADER_BYTES : AspisV2ProverPin8.f5w24_format.HEADER_BYTES = AspisV2Prover.f5w24_format.HEADER_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.HEADER_BYTES AspisV2Prover.f5w24_format.HEADER_BYTES
  rfl

theorem eq_f5w24_format_INACTIVE_BYTES : AspisV2ProverPin8.f5w24_format.INACTIVE_BYTES = AspisV2Prover.f5w24_format.INACTIVE_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.INACTIVE_BYTES AspisV2Prover.f5w24_format.INACTIVE_BYTES
  try simp only [eq_f5w24_format_G_BYTES]
  try rfl

theorem eq_f5w24_format_MAGIC : AspisV2ProverPin8.f5w24_format.MAGIC = AspisV2Prover.f5w24_format.MAGIC := by
  unfold AspisV2ProverPin8.f5w24_format.MAGIC AspisV2Prover.f5w24_format.MAGIC
  rfl

theorem eq_f5w24_format_SLOT_NODES : AspisV2ProverPin8.f5w24_format.SLOT_NODES = AspisV2Prover.f5w24_format.SLOT_NODES := by
  unfold AspisV2ProverPin8.f5w24_format.SLOT_NODES AspisV2Prover.f5w24_format.SLOT_NODES
  rfl

theorem eq_f5w24_format_NODES_BYTES : AspisV2ProverPin8.f5w24_format.NODES_BYTES = AspisV2Prover.f5w24_format.NODES_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.NODES_BYTES AspisV2Prover.f5w24_format.NODES_BYTES
  try simp only [eq_f5w24_format_SLOT_NODES]
  try rfl

theorem eq_f5w24_format_OFF_HEADER : AspisV2ProverPin8.f5w24_format.OFF_HEADER = AspisV2Prover.f5w24_format.OFF_HEADER := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_HEADER AspisV2Prover.f5w24_format.OFF_HEADER
  rfl

theorem eq_f5w24_format_OFF_SEMANTIC : AspisV2ProverPin8.f5w24_format.OFF_SEMANTIC = AspisV2Prover.f5w24_format.OFF_SEMANTIC := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_SEMANTIC AspisV2Prover.f5w24_format.OFF_SEMANTIC
  try simp only [eq_f5w24_format_HEADER_BYTES, eq_f5w24_format_OFF_HEADER]
  try rfl

theorem eq_f5w24_format_SEM_ROUND_COEFFS : AspisV2ProverPin8.f5w24_format.SEM_ROUND_COEFFS = AspisV2Prover.f5w24_format.SEM_ROUND_COEFFS := by
  unfold AspisV2ProverPin8.f5w24_format.SEM_ROUND_COEFFS AspisV2Prover.f5w24_format.SEM_ROUND_COEFFS
  rfl

theorem eq_f5w24_format_SEMANTIC_PREFIX_BYTES : AspisV2ProverPin8.f5w24_format.SEMANTIC_PREFIX_BYTES = AspisV2Prover.f5w24_format.SEMANTIC_PREFIX_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.SEMANTIC_PREFIX_BYTES AspisV2Prover.f5w24_format.SEMANTIC_PREFIX_BYTES
  try simp only [eq_f5w24_format_COLS, eq_f5w24_format_F_BYTES, eq_f5w24_format_SEM_ROUND_COEFFS]
  try rfl

theorem eq_f5w24_format_SEMANTIC_BYTES : AspisV2ProverPin8.f5w24_format.SEMANTIC_BYTES = AspisV2Prover.f5w24_format.SEMANTIC_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.SEMANTIC_BYTES AspisV2Prover.f5w24_format.SEMANTIC_BYTES
  try simp only [eq_f5w24_format_SEMANTIC_PREFIX_BYTES]
  try rfl

theorem eq_f5w24_format_OFF_OOD : AspisV2ProverPin8.f5w24_format.OFF_OOD = AspisV2Prover.f5w24_format.OFF_OOD := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_OOD AspisV2Prover.f5w24_format.OFF_OOD
  try simp only [eq_f5w24_format_OFF_SEMANTIC, eq_f5w24_format_SEMANTIC_BYTES]
  try rfl

theorem eq_f5w24_format_OOD_POINTS : AspisV2ProverPin8.f5w24_format.OOD_POINTS = AspisV2Prover.f5w24_format.OOD_POINTS := by
  unfold AspisV2ProverPin8.f5w24_format.OOD_POINTS AspisV2Prover.f5w24_format.OOD_POINTS
  rfl

theorem eq_f5w24_format_OOD_ENDPOINTS_BYTES : AspisV2ProverPin8.f5w24_format.OOD_ENDPOINTS_BYTES = AspisV2Prover.f5w24_format.OOD_ENDPOINTS_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.OOD_ENDPOINTS_BYTES AspisV2Prover.f5w24_format.OOD_ENDPOINTS_BYTES
  try simp only [eq_f5w24_format_COLS, eq_f5w24_format_F_BYTES, eq_f5w24_format_OOD_POINTS]
  try rfl

theorem eq_f5w24_format_OFF_INACTIVE : AspisV2ProverPin8.f5w24_format.OFF_INACTIVE = AspisV2Prover.f5w24_format.OFF_INACTIVE := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_INACTIVE AspisV2Prover.f5w24_format.OFF_INACTIVE
  try simp only [eq_f5w24_format_OFF_OOD, eq_f5w24_format_OOD_ENDPOINTS_BYTES]
  try rfl

theorem eq_f5w24_format_OFF_ROUND0 : AspisV2ProverPin8.f5w24_format.OFF_ROUND0 = AspisV2Prover.f5w24_format.OFF_ROUND0 := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_ROUND0 AspisV2Prover.f5w24_format.OFF_ROUND0
  try simp only [eq_f5w24_format_INACTIVE_BYTES, eq_f5w24_format_OFF_INACTIVE]
  try rfl

theorem eq_f5w24_format_ROUND_BYTES : AspisV2ProverPin8.f5w24_format.ROUND_BYTES = AspisV2Prover.f5w24_format.ROUND_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.ROUND_BYTES AspisV2Prover.f5w24_format.ROUND_BYTES
  try simp only [eq_f5w24_format_FOLD_ROUND_COEFFS, eq_f5w24_format_G_BYTES]
  try rfl

theorem eq_f5w24_format_OFF_FOLDED_ROOT : AspisV2ProverPin8.f5w24_format.OFF_FOLDED_ROOT = AspisV2Prover.f5w24_format.OFF_FOLDED_ROOT := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_FOLDED_ROOT AspisV2Prover.f5w24_format.OFF_FOLDED_ROOT
  try simp only [eq_f5w24_format_OFF_ROUND0, eq_f5w24_format_ROUND_BYTES]
  try rfl

theorem eq_f5w24_format_OFF_ROUND1 : AspisV2ProverPin8.f5w24_format.OFF_ROUND1 = AspisV2Prover.f5w24_format.OFF_ROUND1 := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_ROUND1 AspisV2Prover.f5w24_format.OFF_ROUND1
  try simp only [eq_f5w24_format_FOLDED_ROOT_BYTES, eq_f5w24_format_OFF_FOLDED_ROOT]
  try rfl

theorem eq_f5w24_format_OFF_FINAL : AspisV2ProverPin8.f5w24_format.OFF_FINAL = AspisV2Prover.f5w24_format.OFF_FINAL := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_FINAL AspisV2Prover.f5w24_format.OFF_FINAL
  try simp only [eq_f5w24_format_OFF_ROUND1, eq_f5w24_format_ROUND_BYTES]
  try rfl

theorem eq_f5w24_format_OFF_OPENINGS : AspisV2ProverPin8.f5w24_format.OFF_OPENINGS = AspisV2Prover.f5w24_format.OFF_OPENINGS := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_OPENINGS AspisV2Prover.f5w24_format.OFF_OPENINGS
  try simp only [eq_f5w24_format_FINAL_BYTES, eq_f5w24_format_OFF_FINAL]
  try rfl

theorem eq_f5w24_format_OPENING_BYTES : AspisV2ProverPin8.f5w24_format.OPENING_BYTES = AspisV2Prover.f5w24_format.OPENING_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.OPENING_BYTES AspisV2Prover.f5w24_format.OPENING_BYTES
  try simp only [eq_f5w24_format_C1_LEAF_BYTES, eq_f5w24_format_C2_LEAF_BYTES, eq_f5w24_format_FOLDED_LEAF_BYTES]
  try rfl

theorem eq_f5w24_format_OPENINGS_BYTES : AspisV2ProverPin8.f5w24_format.OPENINGS_BYTES = AspisV2Prover.f5w24_format.OPENINGS_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.OPENINGS_BYTES AspisV2Prover.f5w24_format.OPENINGS_BYTES
  try simp only [eq_f5w24_format_OPENING_BYTES, eq_f5w24_format_QUERIES]
  try rfl

theorem eq_f5w24_format_OFF_NODES : AspisV2ProverPin8.f5w24_format.OFF_NODES = AspisV2Prover.f5w24_format.OFF_NODES := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_NODES AspisV2Prover.f5w24_format.OFF_NODES
  try simp only [eq_f5w24_format_OFF_OPENINGS, eq_f5w24_format_OPENINGS_BYTES]
  try rfl

theorem eq_f5w24_format_OFF_CERTIFICATE : AspisV2ProverPin8.f5w24_format.OFF_CERTIFICATE = AspisV2Prover.f5w24_format.OFF_CERTIFICATE := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_CERTIFICATE AspisV2Prover.f5w24_format.OFF_CERTIFICATE
  try simp only [eq_f5w24_format_NODES_BYTES, eq_f5w24_format_OFF_NODES]
  try rfl

theorem eq_f5w24_format_OFF_GEOMETRY : AspisV2ProverPin8.f5w24_format.OFF_GEOMETRY = AspisV2Prover.f5w24_format.OFF_GEOMETRY := by
  unfold AspisV2ProverPin8.f5w24_format.OFF_GEOMETRY AspisV2Prover.f5w24_format.OFF_GEOMETRY
  try simp only [eq_f5w24_format_CERTIFICATE_BYTES, eq_f5w24_format_OFF_CERTIFICATE]
  try rfl

theorem eq_f5w24_format_PROOF_BYTES : AspisV2ProverPin8.f5w24_format.PROOF_BYTES = AspisV2Prover.f5w24_format.PROOF_BYTES := by
  unfold AspisV2ProverPin8.f5w24_format.PROOF_BYTES AspisV2Prover.f5w24_format.PROOF_BYTES
  try simp only [eq_f5w24_format_GEOMETRY_BYTES, eq_f5w24_format_OFF_GEOMETRY]
  try rfl

theorem eq_f5w24_format_TREE_LEVELS : AspisV2ProverPin8.f5w24_format.TREE_LEVELS = AspisV2Prover.f5w24_format.TREE_LEVELS := by
  unfold AspisV2ProverPin8.f5w24_format.TREE_LEVELS AspisV2Prover.f5w24_format.TREE_LEVELS
  rfl

theorem eq_f5w24_format_row_shape_f5 : AspisV2ProverPin8.f5w24_format.row_shape_f5 = AspisV2Prover.f5w24_format.row_shape_f5 := by
  unfold AspisV2ProverPin8.f5w24_format.row_shape_f5 AspisV2Prover.f5w24_format.row_shape_f5
  try simp only [eq_f5w24_format_COLS, eq_f5w24_format_F_BYTES, eq_f5w24_format_SEM_ROUND_COEFFS]
  try rfl

theorem eq_f5w24_format_encode_record_f5 : AspisV2ProverPin8.f5w24_format.encode_record_f5 = AspisV2Prover.f5w24_format.encode_record_f5 := by
  unfold AspisV2ProverPin8.f5w24_format.encode_record_f5 AspisV2Prover.f5w24_format.encode_record_f5
  try simp only [eq_f5w24_format_row_shape_f5]
  try rfl

theorem eq_f5w24_format_parse_record_f5 : AspisV2ProverPin8.f5w24_format.parse_record_f5 = AspisV2Prover.f5w24_format.parse_record_f5 := by
  unfold AspisV2ProverPin8.f5w24_format.parse_record_f5 AspisV2Prover.f5w24_format.parse_record_f5
  try simp only [eq_f5w24_format_row_shape_f5]
  try rfl

theorem eq_f5w24_one_tx_ROW_CLAIMS : AspisV2ProverPin8.f5w24_one_tx.ROW_CLAIMS = AspisV2Prover.f5w24_one_tx.ROW_CLAIMS := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ROW_CLAIMS AspisV2Prover.f5w24_one_tx.ROW_CLAIMS
  rfl

theorem eq_f5w24_one_tx_ROW_ROUND : AspisV2ProverPin8.f5w24_one_tx.ROW_ROUND = AspisV2Prover.f5w24_one_tx.ROW_ROUND := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ROW_ROUND AspisV2Prover.f5w24_one_tx.ROW_ROUND
  rfl

theorem eq_f5w24_weights_field_f : AspisV2ProverPin8.f5w24_weights.field_f = AspisV2Prover.f5w24_weights.field_f := by
  unfold AspisV2ProverPin8.f5w24_weights.field_f AspisV2Prover.f5w24_weights.field_f
  rfl

theorem eq_f5w24_weights_field_g : AspisV2ProverPin8.f5w24_weights.field_g = AspisV2Prover.f5w24_weights.field_g := by
  unfold AspisV2ProverPin8.f5w24_weights.field_g AspisV2Prover.f5w24_weights.field_g
  try simp only [eq_f5w24_weights_field_f]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop0_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop0.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop0.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0.body
  try simp only [eq_f5w24_weights_field_g]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop0 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop0 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop0 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop0
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0_loop0_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0_loop0 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0_loop0]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop1_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop1 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop1_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0, eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop1]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop3_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop3.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop3.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3.body
  try simp only [eq_aspis_core_field_decic_Decic_add_f, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop3 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop3 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop3 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop3
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop3_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop0_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_double, eq_aspis_core_field_decic_Decic_mul, eq_aspis_core_field_decic_Decic_sub]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop0 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop1_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul_f, eq_aspis_core_field_decic_Decic_sub]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop1 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop1
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop1_body]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop2_body : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2.body = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul_f, eq_aspis_core_field_decic_Decic_sub]
  try rfl

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop2 : AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2 = AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop2
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop2_body]
  try rfl

theorem eq_f5w24_verify_TranscriptF5_absorb {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.absorb H = @AspisV2Prover.f5w24_verify.TranscriptF5.absorb H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.absorb AspisV2Prover.f5w24_verify.TranscriptF5.absorb
  rfl
private theorem eq_f5w24_verify_TranscriptF5_absorb_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : f5w24_verify.TranscriptF5 H) (row : Std.U8) (payload : Slice Std.U8) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.absorb H aspis_coredigestDigest32Inst self row payload = @AspisV2Prover.f5w24_verify.TranscriptF5.absorb H aspis_coredigestDigest32Inst self row payload := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_absorb H)) aspis_coredigestDigest32Inst) self) row) payload
private theorem eq_f5w24_verify_TranscriptF5_absorb_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.absorb H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.absorb H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_absorb H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_block {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.block H = @AspisV2Prover.f5w24_verify.TranscriptF5.block H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.block AspisV2Prover.f5w24_verify.TranscriptF5.block
  try simp only [eq_f5w24_verify_TranscriptF5_absorb_app, eq_f5w24_verify_TranscriptF5_absorb_app1]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_block_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : f5w24_verify.TranscriptF5 H) (row : Std.U8) (payload : Slice Std.U8) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.block H aspis_coredigestDigest32Inst self row payload = @AspisV2Prover.f5w24_verify.TranscriptF5.block H aspis_coredigestDigest32Inst self row payload := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_block H)) aspis_coredigestDigest32Inst) self) row) payload
private theorem eq_f5w24_verify_TranscriptF5_block_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.block H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.block H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_block H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_scalar_f {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_f H = @AspisV2Prover.f5w24_verify.TranscriptF5.scalar_f H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_f AspisV2Prover.f5w24_verify.TranscriptF5.scalar_f
  try simp only [eq_aspis_core_field_quintic_gamma_sample_f, eq_aspis_core_field_quintic_ordinary_sample_f, eq_f5w24_verify_TranscriptF5_block_app, eq_f5w24_verify_TranscriptF5_block_app1]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_scalar_f_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : f5w24_verify.TranscriptF5 H) (row : Std.U8) (payload : Slice Std.U8) (nonzero : Bool) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_f H aspis_coredigestDigest32Inst self row payload nonzero = @AspisV2Prover.f5w24_verify.TranscriptF5.scalar_f H aspis_coredigestDigest32Inst self row payload nonzero := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_scalar_f H)) aspis_coredigestDigest32Inst) self) row) payload) nonzero
private theorem eq_f5w24_verify_TranscriptF5_scalar_f_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_f H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.scalar_f H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_scalar_f H) aspis_coredigestDigest32Inst

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_body {H : Type _} : @AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body H = @AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body H := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body
  try simp only [eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul_m31, eq_aspis_core_field_decic_Decic_sub, eq_aspis_core_field_decic_Decic_to_le_bytes, eq_f5w24_one_tx_ROW_ROUND, eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop0, eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop1, eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop2, eq_f5w24_verify_TranscriptF5_scalar_f_app, eq_f5w24_verify_TranscriptF5_scalar_f_app1]
  try rfl
private theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.U32) (iter : core.ops.range.Range Std.Usize) (f : alloc.vec.Vec aspis_core.field.decic.Decic) (t : f5w24_verify.TranscriptF5 H) (u : alloc.vec.Vec aspis_core.field.decic.Decic) (cert : alloc.vec.Vec Std.U8) : @AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body H aspis_coredigestDigest32Inst i iter f t u cert = @AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body H aspis_coredigestDigest32Inst i iter f t u cert := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_body H)) aspis_coredigestDigest32Inst) i) iter) f) t) u) cert
private theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4 {H : Type _} : @AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4 H = @AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4 H := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4 AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4
  try simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_body_app, eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_body_app1]
  try rfl
private theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (f : alloc.vec.Vec aspis_core.field.decic.Decic) (t : f5w24_verify.TranscriptF5 H) (u : alloc.vec.Vec aspis_core.field.decic.Decic) (i : Std.U32) (cert : alloc.vec.Vec Std.U8) : @AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4 H aspis_coredigestDigest32Inst iter f t u i cert = @AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4 H aspis_coredigestDigest32Inst iter f t u i cert := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4 H)) aspis_coredigestDigest32Inst) iter) f) t) u) i) cert
private theorem eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once
  rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
  try simp only [eq_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once]
  try rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_closure_3_Insts_CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error_call : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call = AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call
  try simp only [eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31, eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_mul, eq_aspis_core_field_P, eq_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError]
  try rfl

theorem eq_fast_domain_TABLE_A : AspisV2ProverPin8.fast_domain.TABLE_A = AspisV2Prover.fast_domain.TABLE_A := by
  unfold AspisV2ProverPin8.fast_domain.TABLE_A AspisV2Prover.fast_domain.TABLE_A
  rfl

theorem eq_fast_domain_TABLE_B : AspisV2ProverPin8.fast_domain.TABLE_B = AspisV2Prover.fast_domain.TABLE_B := by
  unfold AspisV2ProverPin8.fast_domain.TABLE_B AspisV2Prover.fast_domain.TABLE_B
  rfl

theorem eq_fast_domain_table_value : AspisV2ProverPin8.fast_domain.table_value = AspisV2Prover.fast_domain.table_value := by
  unfold AspisV2ProverPin8.fast_domain.table_value AspisV2Prover.fast_domain.table_value
  try simp only [eq_aspis_core_field_CM31_new]
  try rfl

theorem eq_fast_domain_fibre_point : AspisV2ProverPin8.fast_domain.fibre_point = AspisV2Prover.fast_domain.fibre_point := by
  unfold AspisV2ProverPin8.fast_domain.fibre_point AspisV2Prover.fast_domain.fibre_point
  try simp only [eq_aspis_core_field_CM31_mul, eq_aspis_core_r0_domain_FibreIndex_get, eq_fast_domain_TABLE_A, eq_fast_domain_TABLE_B, eq_fast_domain_table_value]
  try rfl

theorem eq_fast_domain_line_node : AspisV2ProverPin8.fast_domain.line_node = AspisV2Prover.fast_domain.line_node := by
  unfold AspisV2ProverPin8.fast_domain.line_node AspisV2Prover.fast_domain.line_node
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_fast_domain_fibre_point]
  try rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_loop_body : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5_loop.body = AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5_loop.body AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_aspis_core_r0_domain_FibreIndex_new, eq_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_one_tx_checked_geometry_f5_closure_3_Insts_CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error_call, eq_fast_domain_fibre_point, eq_fast_domain_line_node]
  try rfl

theorem eq_f5w24_one_tx_checked_geometry_f5_loop : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5_loop = AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5_loop AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop
  try simp only [eq_f5w24_one_tx_checked_geometry_f5_loop_body]
  try rfl

theorem eq_f5w24_one_tx_checked_geometry_f5 : AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5 = AspisV2Prover.f5w24_one_tx.checked_geometry_f5 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.checked_geometry_f5 AspisV2Prover.f5w24_one_tx.checked_geometry_f5
  try simp only [eq_f5w24_format_GEOMETRY_BYTES, eq_f5w24_format_QUERIES, eq_f5w24_one_tx_checked_geometry_f5_loop]
  try rfl

theorem eq_f5w24_one_tx_claims_bytes_g : AspisV2ProverPin8.f5w24_one_tx.claims_bytes_g = AspisV2Prover.f5w24_one_tx.claims_bytes_g := by
  unfold AspisV2ProverPin8.f5w24_one_tx.claims_bytes_g AspisV2Prover.f5w24_one_tx.claims_bytes_g
  try simp only [eq_aspis_core_field_decic_Decic_to_le_bytes]
  try rfl

theorem eq_f5w24_one_tx_geometry_row_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_one_tx_geometry_row_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_one_tx.geometry_row.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_one_tx_geometry_row_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_one_tx_geometry_row_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_one_tx_geometry_row_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_one_tx.geometry_row.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_one_tx_geometry_row_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_one_tx_geometry_row_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_one_tx_geometry_row_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_one_tx.geometry_row.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_one_tx_geometry_row_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_one_tx_geometry_row : AspisV2ProverPin8.f5w24_one_tx.geometry_row = AspisV2Prover.f5w24_one_tx.geometry_row := by
  unfold AspisV2ProverPin8.f5w24_one_tx.geometry_row AspisV2Prover.f5w24_one_tx.geometry_row
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_try_inv, eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_aspis_core_r0_domain_FibreIndex_new, eq_f5w24_one_tx_geometry_row_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_one_tx_geometry_row_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_one_tx_geometry_row_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_fast_domain_fibre_point, eq_fast_domain_line_node]
  try rfl

theorem eq_f5w24_one_tx_compute_geometry_hints_f5_loop_body : AspisV2ProverPin8.f5w24_one_tx.compute_geometry_hints_f5_loop.body = AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5_loop.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.compute_geometry_hints_f5_loop.body AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5_loop.body
  try simp only [eq_f5w24_format_QUERIES, eq_f5w24_one_tx_geometry_row]
  try rfl

theorem eq_f5w24_one_tx_compute_geometry_hints_f5_loop : AspisV2ProverPin8.f5w24_one_tx.compute_geometry_hints_f5_loop = AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5_loop := by
  unfold AspisV2ProverPin8.f5w24_one_tx.compute_geometry_hints_f5_loop AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5_loop
  try simp only [eq_f5w24_one_tx_compute_geometry_hints_f5_loop_body]
  try rfl

theorem eq_f5w24_one_tx_compute_geometry_hints_f5 : AspisV2ProverPin8.f5w24_one_tx.compute_geometry_hints_f5 = AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.compute_geometry_hints_f5 AspisV2Prover.f5w24_one_tx.compute_geometry_hints_f5
  try simp only [eq_f5w24_format_GEOMETRY_BYTES, eq_f5w24_format_QUERIES, eq_f5w24_one_tx_compute_geometry_hints_f5_loop]
  try rfl

theorem eq_f5w24_one_tx_cubic_g : AspisV2ProverPin8.f5w24_one_tx.cubic_g = AspisV2Prover.f5w24_one_tx.cubic_g := by
  unfold AspisV2ProverPin8.f5w24_one_tx.cubic_g AspisV2Prover.f5w24_one_tx.cubic_g
  try simp only [eq_aspis_core_field_decic_Decic_mul_add]
  try rfl

theorem eq_f5w24_one_tx_ext_col_vals_f_loop0_loop0_body : AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body = AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body
  rfl

theorem eq_f5w24_one_tx_ext_col_vals_f_loop0_loop0 : AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0_loop0 = AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0_loop0 AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0_loop0
  try simp only [eq_f5w24_one_tx_ext_col_vals_f_loop0_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_lane_vals_f_loop0_body : AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop0.body = AspisV2Prover.f5w24_one_tx.lane_vals_f_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop0.body AspisV2Prover.f5w24_one_tx.lane_vals_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_f5w24_one_tx_lane_vals_f_loop0 : AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop0 = AspisV2Prover.f5w24_one_tx.lane_vals_f_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop0 AspisV2Prover.f5w24_one_tx.lane_vals_f_loop0
  try simp only [eq_f5w24_one_tx_lane_vals_f_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_lane_vals_f_loop1_loop0_body : AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1_loop0.body = AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1_loop0.body AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1_loop0.body
  try simp only [eq_aspis_core_field_quintic_fold_m31]
  try rfl

theorem eq_f5w24_one_tx_lane_vals_f_loop1_loop0 : AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1_loop0 = AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1_loop0 AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1_loop0
  try simp only [eq_f5w24_one_tx_lane_vals_f_loop1_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_lane_vals_f_loop1_body : AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1.body = AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1.body AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red_u64, eq_f5w24_one_tx_lane_vals_f_loop1_loop0]
  try rfl

theorem eq_f5w24_one_tx_lane_vals_f_loop1 : AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1 = AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.lane_vals_f_loop1 AspisV2Prover.f5w24_one_tx.lane_vals_f_loop1
  try simp only [eq_f5w24_one_tx_lane_vals_f_loop1_body]
  try rfl

theorem eq_f5w24_one_tx_lane_vals_f : AspisV2ProverPin8.f5w24_one_tx.lane_vals_f = AspisV2Prover.f5w24_one_tx.lane_vals_f := by
  unfold AspisV2ProverPin8.f5w24_one_tx.lane_vals_f AspisV2Prover.f5w24_one_tx.lane_vals_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_OPENING_BYTES, eq_f5w24_format_QUERIES, eq_f5w24_one_tx_lane_vals_f_loop0, eq_f5w24_one_tx_lane_vals_f_loop1]
  try rfl

theorem eq_f5w24_one_tx_ext_col_vals_f_loop0_body : AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0.body = AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0.body AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0.body
  try simp only [eq_f5w24_one_tx_ext_col_vals_f_loop0_loop0, eq_f5w24_one_tx_lane_vals_f]
  try rfl

theorem eq_f5w24_one_tx_ext_col_vals_f_loop0 : AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0 = AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop0 AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop0
  try simp only [eq_f5w24_one_tx_ext_col_vals_f_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_ext_col_vals_f_loop1_body : AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop1.body = AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop1.body AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop1.body
  try simp only [eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_f5w24_one_tx_ext_col_vals_f_loop1 : AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop1 = AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop1 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f_loop1 AspisV2Prover.f5w24_one_tx.ext_col_vals_f_loop1
  try simp only [eq_f5w24_one_tx_ext_col_vals_f_loop1_body]
  try rfl

theorem eq_f5w24_one_tx_ext_col_vals_f : AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f = AspisV2Prover.f5w24_one_tx.ext_col_vals_f := by
  unfold AspisV2ProverPin8.f5w24_one_tx.ext_col_vals_f AspisV2Prover.f5w24_one_tx.ext_col_vals_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_one_tx_ext_col_vals_f_loop0, eq_f5w24_one_tx_ext_col_vals_f_loop1]
  try rfl

theorem eq_weights_QUARTER : AspisV2ProverPin8.weights.QUARTER = AspisV2Prover.weights.QUARTER := by
  unfold AspisV2ProverPin8.weights.QUARTER AspisV2Prover.weights.QUARTER
  rfl

theorem eq_f5w24_one_tx_finish_relation_round_g : AspisV2ProverPin8.f5w24_one_tx.finish_relation_round_g = AspisV2Prover.f5w24_one_tx.finish_relation_round_g := by
  unfold AspisV2ProverPin8.f5w24_one_tx.finish_relation_round_g AspisV2Prover.f5w24_one_tx.finish_relation_round_g
  try simp only [eq_aspis_core_field_decic_Decic_mul_add, eq_aspis_core_field_decic_Decic_mul_m31, eq_aspis_core_field_decic_Decic_sub, eq_f5w24_weights_field_g, eq_weights_QUARTER]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop0_loop0_body : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0_loop0.body = AspisV2Prover.f5w24_one_tx.joint_base_g_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0_loop0.body AspisV2Prover.f5w24_one_tx.joint_base_g_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop0_loop0 : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0_loop0 = AspisV2Prover.f5w24_one_tx.joint_base_g_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0_loop0 AspisV2Prover.f5w24_one_tx.joint_base_g_loop0_loop0
  try simp only [eq_f5w24_one_tx_joint_base_g_loop0_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop0_body : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0.body = AspisV2Prover.f5w24_one_tx.joint_base_g_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0.body AspisV2Prover.f5w24_one_tx.joint_base_g_loop0.body
  try simp only [eq_f5w24_format_BASE_COLS, eq_f5w24_one_tx_joint_base_g_loop0_loop0, eq_f5w24_one_tx_lane_vals_f]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop0 : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0 = AspisV2Prover.f5w24_one_tx.joint_base_g_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop0 AspisV2Prover.f5w24_one_tx.joint_base_g_loop0
  try simp only [eq_f5w24_one_tx_joint_base_g_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop1_body : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop1.body = AspisV2Prover.f5w24_one_tx.joint_base_g_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop1.body AspisV2Prover.f5w24_one_tx.joint_base_g_loop1.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop1 : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop1 = AspisV2Prover.f5w24_one_tx.joint_base_g_loop1 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop1 AspisV2Prover.f5w24_one_tx.joint_base_g_loop1
  try simp only [eq_f5w24_one_tx_joint_base_g_loop1_body]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop2_body : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop2.body = AspisV2Prover.f5w24_one_tx.joint_base_g_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop2.body AspisV2Prover.f5w24_one_tx.joint_base_g_loop2.body
  try simp only [eq_aspis_core_field_decic_Decic_new, eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g_loop2 : AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop2 = AspisV2Prover.f5w24_one_tx.joint_base_g_loop2 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g_loop2 AspisV2Prover.f5w24_one_tx.joint_base_g_loop2
  try simp only [eq_f5w24_one_tx_joint_base_g_loop2_body]
  try rfl

theorem eq_f5w24_one_tx_joint_base_g : AspisV2ProverPin8.f5w24_one_tx.joint_base_g = AspisV2Prover.f5w24_one_tx.joint_base_g := by
  unfold AspisV2ProverPin8.f5w24_one_tx.joint_base_g AspisV2Prover.f5w24_one_tx.joint_base_g
  try simp only [eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_field_quintic_DenseDot_new, eq_f5w24_format_BASE_COLS, eq_f5w24_format_C1_LEAF_BYTES, eq_f5w24_format_OPENINGS_BYTES, eq_f5w24_one_tx_ext_col_vals_f, eq_f5w24_one_tx_joint_base_g_loop0, eq_f5w24_one_tx_joint_base_g_loop1, eq_f5w24_one_tx_joint_base_g_loop2, eq_f5w24_one_tx_lane_vals_f]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_FOLDED_OFF : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g.FOLDED_OFF = AspisV2Prover.f5w24_one_tx.line_sums_half_g.FOLDED_OFF := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g.FOLDED_OFF AspisV2Prover.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
  try simp only [eq_f5w24_format_C1_LEAF_BYTES, eq_f5w24_format_C2_LEAF_BYTES]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop0_loop0_body : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0.body = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0.body AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_P_U64, eq_aspis_core_field_quintic_fold_m31, eq_aspis_core_field_quintic_red1]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop0_loop0 : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0 = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0 AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0
  try simp only [eq_f5w24_one_tx_line_sums_half_g_loop0_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop0_body : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0.body = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0.body AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0.body
  try simp only [eq_f5w24_format_FOLDED_LEAF_BYTES, eq_f5w24_format_OPENING_BYTES, eq_f5w24_format_QUERIES, eq_f5w24_one_tx_line_sums_half_g_FOLDED_OFF, eq_f5w24_one_tx_line_sums_half_g_loop0_loop0, eq_f5w24_weights_field_f]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop0 : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0 = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0 AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0
  try simp only [eq_f5w24_one_tx_line_sums_half_g_loop0_body]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop1_body : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop1.body = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop1.body AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop1.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop1 : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop1 = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop1 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop1 AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop1
  try simp only [eq_f5w24_one_tx_line_sums_half_g_loop1_body]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop2_body : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop2.body = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop2.body AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop2.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop2 : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop2 = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop2 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop2 AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop2
  try simp only [eq_f5w24_one_tx_line_sums_half_g_loop2_body]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop3_body : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop3.body = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop3.body AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop3.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop3 : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop3 = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop3 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop3 AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop3
  try simp only [eq_f5w24_one_tx_line_sums_half_g_loop3_body]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop4_body : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop4.body = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop4.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop4.body AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop4.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop4 : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop4 = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop4 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop4 AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop4
  try simp only [eq_f5w24_one_tx_line_sums_half_g_loop4_body]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop5_body : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop5.body = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop5.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop5.body AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop5.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g_loop5 : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop5 = AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop5 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop5 AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop5
  try simp only [eq_f5w24_one_tx_line_sums_half_g_loop5_body]
  try rfl

theorem eq_f5w24_one_tx_line_sums_half_g : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g = AspisV2Prover.f5w24_one_tx.line_sums_half_g := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g AspisV2Prover.f5w24_one_tx.line_sums_half_g
  try simp only [eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_QUERIES, eq_f5w24_one_tx_line_sums_half_g_loop0, eq_f5w24_one_tx_line_sums_half_g_loop1, eq_f5w24_one_tx_line_sums_half_g_loop2, eq_f5w24_one_tx_line_sums_half_g_loop3, eq_f5w24_one_tx_line_sums_half_g_loop4, eq_f5w24_one_tx_line_sums_half_g_loop5]
  try rfl

theorem eq_f5w24_one_tx_line_sums_and_cubic_g : AspisV2ProverPin8.f5w24_one_tx.line_sums_and_cubic_g = AspisV2Prover.f5w24_one_tx.line_sums_and_cubic_g := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_and_cubic_g AspisV2Prover.f5w24_one_tx.line_sums_and_cubic_g
  try simp only [eq_aspis_core_field_decic_Decic_new, eq_f5w24_one_tx_cubic_g, eq_f5w24_one_tx_line_sums_half_g]
  try rfl

theorem eq_f5w24_one_tx_projected_f5_loop_body : AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop.body = AspisV2Prover.f5w24_one_tx.projected_f5_loop.body := by
  unfold AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop.body AspisV2Prover.f5w24_one_tx.projected_f5_loop.body
  try simp only [eq_aspis_core_field_M31_mul, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_weights_QUARTER]
  try rfl

theorem eq_f5w24_one_tx_projected_f5_loop : AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop = AspisV2Prover.f5w24_one_tx.projected_f5_loop := by
  unfold AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop AspisV2Prover.f5w24_one_tx.projected_f5_loop
  try simp only [eq_f5w24_one_tx_projected_f5_loop_body]
  try rfl

theorem eq_f5w24_one_tx_projected_f5 : AspisV2ProverPin8.f5w24_one_tx.projected_f5 = AspisV2Prover.f5w24_one_tx.projected_f5 := by
  unfold AspisV2ProverPin8.f5w24_one_tx.projected_f5 AspisV2Prover.f5w24_one_tx.projected_f5
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_QUERIES, eq_f5w24_one_tx_projected_f5_loop]
  try rfl

theorem eq_speed_kernels_P_M31 : AspisV2ProverPin8.speed_kernels.P_M31 = AspisV2Prover.speed_kernels.P_M31 := by
  unfold AspisV2ProverPin8.speed_kernels.P_M31 AspisV2Prover.speed_kernels.P_M31
  rfl

theorem eq_speed_kernels_m31_simd_M31x4_add_loop_body : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.add_loop.body = AspisV2Prover.speed_kernels.m31_simd.M31x4.add_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.add_loop.body AspisV2Prover.speed_kernels.m31_simd.M31x4.add_loop.body
  try simp only [eq_speed_kernels_P_M31]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_add_loop : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.add_loop = AspisV2Prover.speed_kernels.m31_simd.M31x4.add_loop := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.add_loop AspisV2Prover.speed_kernels.m31_simd.M31x4.add_loop
  try simp only [eq_speed_kernels_m31_simd_M31x4_add_loop_body]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_add : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.add = AspisV2Prover.speed_kernels.m31_simd.M31x4.add := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.add AspisV2Prover.speed_kernels.m31_simd.M31x4.add
  try simp only [eq_speed_kernels_m31_simd_M31x4_add_loop]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_mul_scalar_loop_body : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.mul_scalar_loop.body = AspisV2Prover.speed_kernels.m31_simd.M31x4.mul_scalar_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.mul_scalar_loop.body AspisV2Prover.speed_kernels.m31_simd.M31x4.mul_scalar_loop.body
  try simp only [eq_speed_kernels_P_M31]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_mul_scalar_loop : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.mul_scalar_loop = AspisV2Prover.speed_kernels.m31_simd.M31x4.mul_scalar_loop := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.mul_scalar_loop AspisV2Prover.speed_kernels.m31_simd.M31x4.mul_scalar_loop
  try simp only [eq_speed_kernels_m31_simd_M31x4_mul_scalar_loop_body]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_mul_scalar : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.mul_scalar = AspisV2Prover.speed_kernels.m31_simd.M31x4.mul_scalar := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.mul_scalar AspisV2Prover.speed_kernels.m31_simd.M31x4.mul_scalar
  try simp only [eq_speed_kernels_m31_simd_M31x4_mul_scalar_loop]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_sub_loop_body : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.sub_loop.body = AspisV2Prover.speed_kernels.m31_simd.M31x4.sub_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.sub_loop.body AspisV2Prover.speed_kernels.m31_simd.M31x4.sub_loop.body
  try simp only [eq_speed_kernels_P_M31]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_sub_loop : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.sub_loop = AspisV2Prover.speed_kernels.m31_simd.M31x4.sub_loop := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.sub_loop AspisV2Prover.speed_kernels.m31_simd.M31x4.sub_loop
  try simp only [eq_speed_kernels_m31_simd_M31x4_sub_loop_body]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_sub : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.sub = AspisV2Prover.speed_kernels.m31_simd.M31x4.sub := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.sub AspisV2Prover.speed_kernels.m31_simd.M31x4.sub
  try simp only [eq_speed_kernels_m31_simd_M31x4_sub_loop]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0.body
  try simp only [eq_speed_kernels_m31_simd_M31x4_add, eq_speed_kernels_m31_simd_M31x4_mul_scalar, eq_speed_kernels_m31_simd_M31x4_sub]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0 = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0 AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0_loop0
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0_body : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0.body
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0 = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0 AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage_loop0
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0_body]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4.stage
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage_loop0]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0.body
  try simp only [eq_speed_kernels_m31_simd_M31x4_add, eq_speed_kernels_m31_simd_M31x4_mul_scalar, eq_speed_kernels_m31_simd_M31x4_sub]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0 = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0 AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0_loop0
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0_body : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0.body
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0 = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0 AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4_loop0
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0_body]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_eval_256_m31x4 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4 = AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.eval_256_m31x4 AspisV2Prover.f5w24_prover.BlockDomainF5.eval_256_m31x4
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_stage, eq_f5w24_prover_BlockDomainF5_eval_256_m31x4_loop0]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_fill_block_loop0_body : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop0.body = AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop0.body AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop0.body
  try simp only [eq_aspis_core_field_CM31_mul, eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_fill_block_loop0 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop0 = AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop0 AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop0
  try simp only [eq_f5w24_prover_BlockDomainF5_fill_block_loop0_body]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_fill_block_loop1_loop0_body : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body = AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_fill_block_loop1_loop0 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0 = AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0 AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1_loop0
  try simp only [eq_f5w24_prover_BlockDomainF5_fill_block_loop1_loop0_body]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_fill_block_loop1_body : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1.body = AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1.body AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1.body
  try simp only [eq_f5w24_prover_BlockDomainF5_fill_block_loop1_loop0]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_fill_block_loop1 : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1 = AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block_loop1 AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block_loop1
  try simp only [eq_f5w24_prover_BlockDomainF5_fill_block_loop1_body]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_fill_block : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block = AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.fill_block AspisV2Prover.f5w24_prover.BlockDomainF5.fill_block
  try simp only [eq_aspis_core_field_CM31_new, eq_aspis_core_field_CM31_pow, eq_f5w24_prover_BlockDomainF5_fill_block_loop0, eq_f5w24_prover_BlockDomainF5_fill_block_loop1]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_3_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_3_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_3_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_4_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_4_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_4_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_5_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_5_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_5_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_6_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_6_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_6_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_7_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_7_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_7_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_8_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_8_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_8_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_9_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_BlockDomainF5_new_closure_9_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.BlockDomainF5.new.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_BlockDomainF5_new_closure_9_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_BlockDomainF5_new : AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new = AspisV2Prover.f5w24_prover.BlockDomainF5.new := by
  unfold AspisV2ProverPin8.f5w24_prover.BlockDomainF5.new AspisV2Prover.f5w24_prover.BlockDomainF5.new
  try simp only [eq_aspis_core_field_M31_Insts_CoreMarkerCopy, eq_aspis_core_field_M31_ZERO, eq_aspis_core_r0_domain_Point_Insts_CoreMarkerCopy_app, eq_aspis_core_r0_heap_filled_app, eq_aspis_core_r0_heap_filled_app1, eq_f5w24_prover_BlockDomainF5_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_3_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_4_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_5_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_6_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_7_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_8_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_prover_BlockDomainF5_new_closure_9_Insts_CoreOpsFunctionFnOnceTupleErrorError]
  try rfl

theorem eq_f5w24_prover_ColumnsRef_get : AspisV2ProverPin8.f5w24_prover.ColumnsRef.get = AspisV2Prover.f5w24_prover.ColumnsRef.get := by
  unfold AspisV2ProverPin8.f5w24_prover.ColumnsRef.get AspisV2Prover.f5w24_prover.ColumnsRef.get
  try simp only [eq_aspis_core_field_quintic_Quintic_from_m31]
  try rfl

theorem eq_f5w24_prover_FoldedF5_fold_fold_one_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0.body = AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0.body AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_f5w24_prover_FoldedF5_fold_fold_one_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0 = AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0 AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0_loop0
  try simp only [eq_f5w24_prover_FoldedF5_fold_fold_one_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_FoldedF5_fold_fold_one_loop0_body : AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0.body = AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0.body AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0.body
  try simp only [eq_f5w24_prover_FoldedF5_fold_fold_one_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_FoldedF5_fold_fold_one_loop0 : AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0 = AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one_loop0 AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one_loop0
  try simp only [eq_f5w24_prover_FoldedF5_fold_fold_one_loop0_body]
  try rfl

theorem eq_f5w24_prover_FoldedF5_fold_fold_one : AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one = AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.fold.fold_one AspisV2Prover.f5w24_prover.FoldedF5.fold.fold_one
  try simp only [eq_f5w24_format_COLS, eq_f5w24_prover_FoldedF5_fold_fold_one_loop0]
  try rfl

theorem eq_f5w24_prover_FoldedF5_fold : AspisV2ProverPin8.f5w24_prover.FoldedF5.fold = AspisV2Prover.f5w24_prover.FoldedF5.fold := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.fold AspisV2Prover.f5w24_prover.FoldedF5.fold
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_sub, eq_f5w24_prover_FoldedF5_fold_fold_one]
  try rfl

theorem eq_f5w24_prover_FoldedF5_new_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0_loop0.body = AspisV2Prover.f5w24_prover.FoldedF5.new_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0_loop0.body AspisV2Prover.f5w24_prover.FoldedF5.new_loop0_loop0.body
  try simp only [eq_f5w24_prover_ColumnsRef_get]
  try rfl

theorem eq_f5w24_prover_FoldedF5_new_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0_loop0 = AspisV2Prover.f5w24_prover.FoldedF5.new_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0_loop0 AspisV2Prover.f5w24_prover.FoldedF5.new_loop0_loop0
  try simp only [eq_f5w24_prover_FoldedF5_new_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_FoldedF5_new_loop0_body : AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0.body = AspisV2Prover.f5w24_prover.FoldedF5.new_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0.body AspisV2Prover.f5w24_prover.FoldedF5.new_loop0.body
  try simp only [eq_f5w24_prover_FoldedF5_new_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_FoldedF5_new_loop0 : AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0 = AspisV2Prover.f5w24_prover.FoldedF5.new_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.new_loop0 AspisV2Prover.f5w24_prover.FoldedF5.new_loop0
  try simp only [eq_f5w24_prover_FoldedF5_new_loop0_body]
  try rfl

theorem eq_f5w24_prover_FoldedF5_new : AspisV2ProverPin8.f5w24_prover.FoldedF5.new = AspisV2Prover.f5w24_prover.FoldedF5.new := by
  unfold AspisV2ProverPin8.f5w24_prover.FoldedF5.new AspisV2Prover.f5w24_prover.FoldedF5.new
  try simp only [eq_f5w24_format_COLS, eq_f5w24_prover_FoldedF5_new_loop0]
  try rfl

theorem eq_f5w24_prover_Host_Insts_Aspis_coreDigestDigest32_digest : AspisV2ProverPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest = AspisV2Prover.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest := by
  unfold AspisV2ProverPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest AspisV2Prover.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32.digest
  rfl

theorem eq_f5w24_prover_Host_Insts_CoreCloneClone_clone : AspisV2ProverPin8.f5w24_prover.Host.Insts.CoreCloneClone.clone = AspisV2Prover.f5w24_prover.Host.Insts.CoreCloneClone.clone := by
  unfold AspisV2ProverPin8.f5w24_prover.Host.Insts.CoreCloneClone.clone AspisV2Prover.f5w24_prover.Host.Insts.CoreCloneClone.clone
  rfl

theorem eq_f5w24_prover_Host_Insts_CoreCloneClone : AspisV2ProverPin8.f5w24_prover.Host.Insts.CoreCloneClone = AspisV2Prover.f5w24_prover.Host.Insts.CoreCloneClone := by
  unfold AspisV2ProverPin8.f5w24_prover.Host.Insts.CoreCloneClone AspisV2Prover.f5w24_prover.Host.Insts.CoreCloneClone
  try simp only [eq_f5w24_prover_Host_Insts_CoreCloneClone_clone]
  try rfl

theorem eq_f5w24_prover_Host_Insts_CoreMarkerCopy : AspisV2ProverPin8.f5w24_prover.Host.Insts.CoreMarkerCopy = AspisV2Prover.f5w24_prover.Host.Insts.CoreMarkerCopy := by
  unfold AspisV2ProverPin8.f5w24_prover.Host.Insts.CoreMarkerCopy AspisV2Prover.f5w24_prover.Host.Insts.CoreMarkerCopy
  try simp only [eq_f5w24_prover_Host_Insts_CoreCloneClone]
  try rfl

theorem eq_f5w24_prover_Host_Insts_Aspis_coreDigestDigest32 : AspisV2ProverPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 = AspisV2Prover.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 := by
  unfold AspisV2ProverPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 AspisV2Prover.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32
  try simp only [eq_aspis_core_digest_Digest32_digest_into_default_app, eq_aspis_core_digest_Digest32_digest_into_default_app1, eq_f5w24_prover_Host_Insts_Aspis_coreDigestDigest32_digest, eq_f5w24_prover_Host_Insts_CoreMarkerCopy]
  try rfl

theorem eq_f5w24_prover_KEEP_LEVEL : AspisV2ProverPin8.f5w24_prover.KEEP_LEVEL = AspisV2Prover.f5w24_prover.KEEP_LEVEL := by
  unfold AspisV2ProverPin8.f5w24_prover.KEEP_LEVEL AspisV2Prover.f5w24_prover.KEEP_LEVEL
  rfl

theorem eq_f5w24_prover_LocalSubtree_new_loop0_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0.body H = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0.body AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0.body
  rfl
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) («prefix» : Array Std.U8 2#usize) (iter : core.slice.iter.ChunksExact (Array Std.U8 32#usize)) (v : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter v = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter v := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_LocalSubtree_new_loop0_loop0_body H)) aspis_coredigestDigest32Inst) hash) «prefix») iter) v
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_LocalSubtree_new_loop0_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_LocalSubtree_new_loop0_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0 H = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0 AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0
  try simp only [eq_f5w24_prover_LocalSubtree_new_loop0_loop0_body_app, eq_f5w24_prover_LocalSubtree_new_loop0_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.slice.iter.ChunksExact (Array Std.U8 32#usize)) (hash : H) («prefix» : Array Std.U8 2#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0 H aspis_coredigestDigest32Inst iter hash «prefix» v = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0 H aspis_coredigestDigest32Inst iter hash «prefix» v := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_LocalSubtree_new_loop0_loop0 H)) aspis_coredigestDigest32Inst) iter) hash) «prefix») v
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_LocalSubtree_new_loop0_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_TREE_ARITY_LOCAL : AspisV2ProverPin8.f5w24_prover.TREE_ARITY_LOCAL = AspisV2Prover.f5w24_prover.TREE_ARITY_LOCAL := by
  unfold AspisV2ProverPin8.f5w24_prover.TREE_ARITY_LOCAL AspisV2Prover.f5w24_prover.TREE_ARITY_LOCAL
  rfl

theorem eq_speed_kernels_sha256_fast_reduce_binary_level_inplace_loop_body : AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body = AspisV2Prover.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body AspisV2Prover.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop.body
  rfl

theorem eq_speed_kernels_sha256_fast_reduce_binary_level_inplace_loop : AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop = AspisV2Prover.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop AspisV2Prover.speed_kernels.sha256_fast.reduce_binary_level_inplace_loop
  try simp only [eq_speed_kernels_sha256_fast_reduce_binary_level_inplace_loop_body]
  try rfl

theorem eq_speed_kernels_sha256_fast_reduce_binary_level_inplace : AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_binary_level_inplace = AspisV2Prover.speed_kernels.sha256_fast.reduce_binary_level_inplace := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_binary_level_inplace AspisV2Prover.speed_kernels.sha256_fast.reduce_binary_level_inplace
  try simp only [eq_speed_kernels_sha256_fast_reduce_binary_level_inplace_loop]
  try rfl

theorem eq_f5w24_prover_LocalSubtree_new_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0.body H = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0.body AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0.body
  try simp only [eq_f5w24_prover_LocalSubtree_new_loop0_loop0_app, eq_f5w24_prover_LocalSubtree_new_loop0_loop0_app1, eq_f5w24_prover_TREE_ARITY_LOCAL, eq_speed_kernels_sha256_fast_reduce_binary_level_inplace]
  try rfl
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) («prefix» : Array Std.U8 2#usize) (iter : core.ops.range.Range Std.Usize) (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0.body H aspis_coredigestDigest32Inst hash fast_sha «prefix» iter levels = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0.body H aspis_coredigestDigest32Inst hash fast_sha «prefix» iter levels := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_LocalSubtree_new_loop0_body H)) aspis_coredigestDigest32Inst) hash) fast_sha) «prefix») iter) levels
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_LocalSubtree_new_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_LocalSubtree_new_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0 H = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0 AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0
  try simp only [eq_f5w24_prover_LocalSubtree_new_loop0_body_app, eq_f5w24_prover_LocalSubtree_new_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (fast_sha : Bool) («prefix» : Array Std.U8 2#usize) (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0 H aspis_coredigestDigest32Inst iter hash fast_sha «prefix» levels = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0 H aspis_coredigestDigest32Inst iter hash fast_sha «prefix» levels := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_LocalSubtree_new_loop0 H)) aspis_coredigestDigest32Inst) iter) hash) fast_sha) «prefix») levels
private theorem eq_f5w24_prover_LocalSubtree_new_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.LocalSubtree.new_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_LocalSubtree_new_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_LocalSubtree_new {H : Type _} : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new H = @AspisV2Prover.f5w24_prover.LocalSubtree.new H := by
  unfold AspisV2ProverPin8.f5w24_prover.LocalSubtree.new AspisV2Prover.f5w24_prover.LocalSubtree.new
  try simp only [eq_f5w24_prover_KEEP_LEVEL, eq_f5w24_prover_LocalSubtree_new_loop0_app, eq_f5w24_prover_LocalSubtree_new_loop0_app1, eq_f5w24_prover_TREE_ARITY_LOCAL, eq_speed_kernels_sha256_fast_reduce_binary_level_inplace]
  try rfl
private theorem eq_f5w24_prover_LocalSubtree_new_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (subtree_id : Std.U32) (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (fast_sha : Bool) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new H aspis_coredigestDigest32Inst hash subtree_id leaves fast_sha = @AspisV2Prover.f5w24_prover.LocalSubtree.new H aspis_coredigestDigest32Inst hash subtree_id leaves fast_sha := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_LocalSubtree_new H)) aspis_coredigestDigest32Inst) hash) subtree_id) leaves) fast_sha
private theorem eq_f5w24_prover_LocalSubtree_new_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.LocalSubtree.new H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.LocalSubtree.new H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_LocalSubtree_new H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_MAX_ATTEMPTS : AspisV2ProverPin8.f5w24_prover.MAX_ATTEMPTS = AspisV2Prover.f5w24_prover.MAX_ATTEMPTS := by
  unfold AspisV2ProverPin8.f5w24_prover.MAX_ATTEMPTS AspisV2Prover.f5w24_prover.MAX_ATTEMPTS
  rfl

theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body H = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body
  rfl
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) («prefix» : Array Std.U8 2#usize) (iter : core.slice.iter.ChunksExact (Array Std.U8 32#usize)) (v : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter v = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter v := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_body H)) aspis_coredigestDigest32Inst) hash) «prefix») iter) v
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 H = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0
  try simp only [eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_body_app, eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.slice.iter.ChunksExact (Array Std.U8 32#usize)) (hash : H) («prefix» : Array Std.U8 2#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 H aspis_coredigestDigest32Inst iter hash «prefix» v = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 H aspis_coredigestDigest32Inst iter hash «prefix» v := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0 H)) aspis_coredigestDigest32Inst) iter) hash) «prefix») v
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body H = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body
  try simp only [eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_app, eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_loop0_app1, eq_f5w24_prover_TREE_ARITY_LOCAL, eq_speed_kernels_sha256_fast_reduce_binary_level_inplace]
  try rfl
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) («prefix» : Array Std.U8 2#usize) (iter : core.ops.range.Range Std.Usize) (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body H aspis_coredigestDigest32Inst hash fast_sha «prefix» iter levels = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body H aspis_coredigestDigest32Inst hash fast_sha «prefix» iter levels := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_body H)) aspis_coredigestDigest32Inst) hash) fast_sha) «prefix») iter) levels
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0 H = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0 AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0
  try simp only [eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_body_app, eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (fast_sha : Bool) («prefix» : Array Std.U8 2#usize) (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0 H aspis_coredigestDigest32Inst iter hash fast_sha «prefix» levels = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0 H aspis_coredigestDigest32Inst iter hash fast_sha «prefix» levels := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0 H)) aspis_coredigestDigest32Inst) iter) hash) fast_sha) «prefix») levels
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_SUBTREE_BITS : AspisV2ProverPin8.f5w24_prover.SUBTREE_BITS = AspisV2Prover.f5w24_prover.SUBTREE_BITS := by
  unfold AspisV2ProverPin8.f5w24_prover.SUBTREE_BITS AspisV2Prover.f5w24_prover.SUBTREE_BITS
  rfl

theorem eq_f5w24_prover_TOP_LEAVES : AspisV2ProverPin8.f5w24_prover.TOP_LEAVES = AspisV2Prover.f5w24_prover.TOP_LEAVES := by
  unfold AspisV2ProverPin8.f5w24_prover.TOP_LEAVES AspisV2Prover.f5w24_prover.TOP_LEAVES
  try simp only [eq_aspis_core_r0_FIBRE_COUNT, eq_f5w24_prover_SUBTREE_BITS]
  try rfl

theorem eq_f5w24_prover_TOP_TREE_LEVELS : AspisV2ProverPin8.f5w24_prover.TOP_TREE_LEVELS = AspisV2Prover.f5w24_prover.TOP_TREE_LEVELS := by
  unfold AspisV2ProverPin8.f5w24_prover.TOP_TREE_LEVELS AspisV2Prover.f5w24_prover.TOP_TREE_LEVELS
  rfl

theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves {H : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves H = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves H := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves
  try simp only [eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_app, eq_f5w24_prover_PrunedArityTree_from_top_leaves_loop0_app1, eq_f5w24_prover_TOP_LEAVES, eq_f5w24_prover_TOP_TREE_LEVELS, eq_f5w24_prover_TREE_ARITY_LOCAL]
  try rfl
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (fast_sha : Bool) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves H aspis_coredigestDigest32Inst hash top_leaves fast_sha = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves H aspis_coredigestDigest32Inst hash top_leaves fast_sha := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_from_top_leaves H)) aspis_coredigestDigest32Inst) hash) top_leaves) fast_sha
private theorem eq_f5w24_prover_PrunedArityTree_from_top_leaves_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.from_top_leaves H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.from_top_leaves H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_from_top_leaves H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop0_body : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0.body
  try simp only [eq_f5w24_prover_SUBTREE_BITS]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop0 : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0 = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0 AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop0
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop0_body]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_body {H : Type _} {FLeaves : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body H FLeaves = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body H FLeaves := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body
  try simp only [eq_f5w24_prover_LocalSubtree_new_app, eq_f5w24_prover_LocalSubtree_new_app1]
  try rfl
private theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_body_app {H : Type _} {FLeaves : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst : core.ops.function.Fn FLeaves Std.U32 (core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize)) verifier.Error)) (self : f5w24_prover.PrunedArityTree) (hash : H) (fast_sha : Bool) (build_subtree_leaves : FLeaves) (sub_ids : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize) (locals : alloc.vec.Vec f5w24_prover.LocalSubtree) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body H FLeaves aspis_coredigestDigest32Inst coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst self hash fast_sha build_subtree_leaves sub_ids iter locals = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body H FLeaves aspis_coredigestDigest32Inst coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst self hash fast_sha build_subtree_leaves sub_ids iter locals := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_body H FLeaves)) aspis_coredigestDigest32Inst) coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst) self) hash) fast_sha) build_subtree_leaves) sub_ids) iter) locals
private theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_body_app1 {H : Type _} {FLeaves : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body H FLeaves aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1.body H FLeaves aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_body H FLeaves) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1 {H : Type _} {FLeaves : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 H FLeaves = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 H FLeaves := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_body_app, eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_body_app1]
  try rfl
private theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_app {H : Type _} {FLeaves : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst : core.ops.function.Fn FLeaves Std.U32 (core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize)) verifier.Error)) (iter : core.ops.range.Range Std.Usize) (self : f5w24_prover.PrunedArityTree) (hash : H) (fast_sha : Bool) (build_subtree_leaves : FLeaves) (sub_ids : alloc.vec.Vec Std.U32) (locals : alloc.vec.Vec f5w24_prover.LocalSubtree) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 H FLeaves aspis_coredigestDigest32Inst coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst iter self hash fast_sha build_subtree_leaves sub_ids locals = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 H FLeaves aspis_coredigestDigest32Inst coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst iter self hash fast_sha build_subtree_leaves sub_ids locals := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1 H FLeaves)) aspis_coredigestDigest32Inst) coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst) iter) self) hash) fast_sha) build_subtree_leaves) sub_ids) locals
private theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_app1 {H : Type _} {FLeaves : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 H FLeaves aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop1 H FLeaves aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1 H FLeaves) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0.body
  rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0 = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0 AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop0
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop1_body : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1.body
  rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop1 : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1 = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1 AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0_loop1
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop1_body]
  try rfl

theorem eq_f5w24_prover_SHIFT_PER_LEVEL : AspisV2ProverPin8.f5w24_prover.SHIFT_PER_LEVEL = AspisV2Prover.f5w24_prover.SHIFT_PER_LEVEL := by
  unfold AspisV2ProverPin8.f5w24_prover.SHIFT_PER_LEVEL AspisV2Prover.f5w24_prover.SHIFT_PER_LEVEL
  rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0.body
  try simp only [eq_f5w24_prover_KEEP_LEVEL, eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop0, eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_loop1, eq_f5w24_prover_SHIFT_PER_LEVEL]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0 = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0 AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0_loop0
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_body : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0.body
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_loop0, eq_f5w24_prover_SHIFT_PER_LEVEL, eq_f5w24_prover_TREE_ARITY_LOCAL]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0 : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0 = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0 AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2_loop0
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0_body]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_body : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2.body
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_loop0]
  try rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2 : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2 = AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2 := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2 AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed_loop2
  try simp only [eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2_body]
  try rfl

theorem eq_f5w24_prover_TOTAL_TREE_LEVELS : AspisV2ProverPin8.f5w24_prover.TOTAL_TREE_LEVELS = AspisV2Prover.f5w24_prover.TOTAL_TREE_LEVELS := by
  unfold AspisV2ProverPin8.f5w24_prover.TOTAL_TREE_LEVELS AspisV2Prover.f5w24_prover.TOTAL_TREE_LEVELS
  rfl

theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed {H : Type _} {FLeaves : Type _} : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed H FLeaves = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed H FLeaves := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed
  try simp only [eq_aspis_core_r0_FIBRE_COUNT, eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop0, eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_app, eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop1_app1, eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_loop2, eq_f5w24_prover_TOTAL_TREE_LEVELS]
  try rfl
private theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_app {H : Type _} {FLeaves : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst : core.ops.function.Fn FLeaves Std.U32 (core.result.Result (alloc.vec.Vec (Array Std.U8 32#usize)) verifier.Error)) (self : f5w24_prover.PrunedArityTree) (hash : H) (indices : Slice Std.U32) (fast_sha : Bool) (build_subtree_leaves : FLeaves) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed H FLeaves aspis_coredigestDigest32Inst coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst self hash indices fast_sha build_subtree_leaves = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed H FLeaves aspis_coredigestDigest32Inst coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst self hash indices fast_sha build_subtree_leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_PrunedArityTree_multiproof_recomputed H FLeaves)) aspis_coredigestDigest32Inst) coreopsfunctionFnFLeavesTupleU32ResultVecArrayU832ErrorInst) self) hash) indices) fast_sha) build_subtree_leaves
private theorem eq_f5w24_prover_PrunedArityTree_multiproof_recomputed_app1 {H : Type _} {FLeaves : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.PrunedArityTree.multiproof_recomputed H FLeaves aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.PrunedArityTree.multiproof_recomputed H FLeaves aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_PrunedArityTree_multiproof_recomputed H FLeaves) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_PrunedArityTree_root : AspisV2ProverPin8.f5w24_prover.PrunedArityTree.root = AspisV2Prover.f5w24_prover.PrunedArityTree.root := by
  unfold AspisV2ProverPin8.f5w24_prover.PrunedArityTree.root AspisV2Prover.f5w24_prover.PrunedArityTree.root
  try simp only [eq_f5w24_prover_TOP_TREE_LEVELS]
  try rfl

theorem eq_f5w24_prover_STREAM_BLOCK : AspisV2ProverPin8.f5w24_prover.STREAM_BLOCK = AspisV2Prover.f5w24_prover.STREAM_BLOCK := by
  unfold AspisV2ProverPin8.f5w24_prover.STREAM_BLOCK AspisV2Prover.f5w24_prover.STREAM_BLOCK
  rfl

theorem eq_f5w24_prover_SUBTREE_LEAVES : AspisV2ProverPin8.f5w24_prover.SUBTREE_LEAVES = AspisV2Prover.f5w24_prover.SUBTREE_LEAVES := by
  unfold AspisV2ProverPin8.f5w24_prover.SUBTREE_LEAVES AspisV2Prover.f5w24_prover.SUBTREE_LEAVES
  try simp only [eq_f5w24_prover_SUBTREE_BITS]
  try rfl

theorem eq_f5w24_prover_SharedLoPoints_new_loop_body : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new_loop.body = AspisV2Prover.f5w24_prover.SharedLoPoints.new_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new_loop.body AspisV2Prover.f5w24_prover.SharedLoPoints.new_loop.body
  try simp only [eq_aspis_core_field_CM31_pow]
  try rfl

theorem eq_f5w24_prover_SharedLoPoints_new_loop : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new_loop = AspisV2Prover.f5w24_prover.SharedLoPoints.new_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new_loop AspisV2Prover.f5w24_prover.SharedLoPoints.new_loop
  try simp only [eq_f5w24_prover_SharedLoPoints_new_loop_body]
  try rfl

theorem eq_f5w24_prover_SharedLoPoints_new : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new = AspisV2Prover.f5w24_prover.SharedLoPoints.new := by
  unfold AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new AspisV2Prover.f5w24_prover.SharedLoPoints.new
  try simp only [eq_aspis_core_field_CM31_new, eq_f5w24_prover_SharedLoPoints_new_loop]
  try rfl

theorem eq_f5w24_prover_UNIFORM_F_LIMIT_LE_U64 : AspisV2ProverPin8.f5w24_prover.UNIFORM_F_LIMIT_LE_U64 = AspisV2Prover.f5w24_prover.UNIFORM_F_LIMIT_LE_U64 := by
  unfold AspisV2ProverPin8.f5w24_prover.UNIFORM_F_LIMIT_LE_U64 AspisV2Prover.f5w24_prover.UNIFORM_F_LIMIT_LE_U64
  rfl

theorem eq_f5w24_prover_add_padding_loop_body : AspisV2ProverPin8.f5w24_prover.add_padding_loop.body = AspisV2Prover.f5w24_prover.add_padding_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.add_padding_loop.body AspisV2Prover.f5w24_prover.add_padding_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_f5w24_prover_add_padding_loop : AspisV2ProverPin8.f5w24_prover.add_padding_loop = AspisV2Prover.f5w24_prover.add_padding_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.add_padding_loop AspisV2Prover.f5w24_prover.add_padding_loop
  try simp only [eq_f5w24_prover_add_padding_loop_body]
  try rfl

theorem eq_f5w24_prover_add_padding : AspisV2ProverPin8.f5w24_prover.add_padding = AspisV2Prover.f5w24_prover.add_padding := by
  unfold AspisV2ProverPin8.f5w24_prover.add_padding AspisV2Prover.f5w24_prover.add_padding
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_add_padding_loop]
  try rfl

theorem eq_f5w24_prover_eval_q1_at_g_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0_loop0.body = AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0_loop0.body AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_f5w24_prover_eval_q1_at_g_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0_loop0 = AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0_loop0 AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0
  try simp only [eq_f5w24_prover_eval_q1_at_g_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_eval_q1_at_g_loop0_body : AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0.body = AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0.body AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_f5w24_prover_eval_q1_at_g_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_eval_q1_at_g_loop0 : AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0 = AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop0 AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0
  try simp only [eq_f5w24_prover_eval_q1_at_g_loop0_body]
  try rfl

theorem eq_f5w24_prover_eval_q1_at_g_loop1_body : AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop1.body = AspisV2Prover.f5w24_prover.eval_q1_at_g_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop1.body AspisV2Prover.f5w24_prover.eval_q1_at_g_loop1.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul_m31]
  try rfl

theorem eq_f5w24_prover_eval_q1_at_g_loop1 : AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop1 = AspisV2Prover.f5w24_prover.eval_q1_at_g_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop1 AspisV2Prover.f5w24_prover.eval_q1_at_g_loop1
  try simp only [eq_f5w24_prover_eval_q1_at_g_loop1_body]
  try rfl

theorem eq_f5w24_prover_eval_q1_at_g : AspisV2ProverPin8.f5w24_prover.eval_q1_at_g = AspisV2Prover.f5w24_prover.eval_q1_at_g := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g AspisV2Prover.f5w24_prover.eval_q1_at_g
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_r0_Error_Insts_CoreFmtDebug, eq_aspis_core_r0_domain_FibreIndex_new, eq_f5w24_prover_eval_q1_at_g_loop0, eq_f5w24_prover_eval_q1_at_g_loop1, eq_fast_domain_line_node]
  try rfl

theorem eq_f5w24_prover_append_openings_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.append_openings_loop0_loop0.body = AspisV2Prover.f5w24_prover.append_openings_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0_loop0.body AspisV2Prover.f5w24_prover.append_openings_loop0_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_to_le_bytes, eq_f5w24_prover_eval_q1_at_g]
  try rfl

theorem eq_f5w24_prover_append_openings_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.append_openings_loop0_loop0 = AspisV2Prover.f5w24_prover.append_openings_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0_loop0 AspisV2Prover.f5w24_prover.append_openings_loop0_loop0
  try simp only [eq_f5w24_prover_append_openings_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body = AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0 = AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0 AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0
  try simp only [eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0.body = AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0.body AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0.body
  try simp only [eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0 = AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0 AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0
  try simp only [eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_eval_f_col : AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col = AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_from_m31, eq_aspis_core_r0_fold_phi_inverse_app, eq_aspis_core_r0_fold_phi_inverse_app1, eq_f5w24_prover_open_fibre_f5_eval_f_col_loop0]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0_loop0.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0_loop0.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0_loop0 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0_loop0 AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0
  try simp only [eq_f5w24_prover_open_fibre_f5_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop0_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop0.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_f5w24_prover_open_fibre_f5_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop0 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop0 AspisV2Prover.f5w24_prover.open_fibre_f5_loop0
  try simp only [eq_f5w24_prover_open_fibre_f5_loop0_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_add, eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0_loop0 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0_loop0 AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0_loop0
  try simp only [eq_f5w24_prover_open_fibre_f5_loop1_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1_loop0_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0.body
  try simp only [eq_f5w24_prover_open_fibre_f5_loop1_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1_loop0 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop0 AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop0
  try simp only [eq_f5w24_prover_open_fibre_f5_loop1_loop0_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1_loop1_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop1.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop1.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop1.body
  try simp only [eq_f5w24_format_C1_POINT_BYTES]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1_loop1 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop1 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1_loop1 AspisV2Prover.f5w24_prover.open_fibre_f5_loop1_loop1
  try simp only [eq_f5w24_prover_open_fibre_f5_loop1_loop1_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop1.body
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField, eq_aspis_core_field_M31_ZERO, eq_aspis_core_r0_fold_phi_inverse_app, eq_aspis_core_r0_fold_phi_inverse_app1, eq_f5w24_prover_open_fibre_f5_loop1_loop0, eq_f5w24_prover_open_fibre_f5_loop1_loop1]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop1 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop1 AspisV2Prover.f5w24_prover.open_fibre_f5_loop1
  try simp only [eq_f5w24_prover_open_fibre_f5_loop1_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop2_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop2.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop2.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop2.body
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes, eq_f5w24_format_C1_POINT_BYTES]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop2 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop2 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop2 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop2 AspisV2Prover.f5w24_prover.open_fibre_f5_loop2
  try simp only [eq_f5w24_prover_open_fibre_f5_loop2_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop3_body : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop3.body = AspisV2Prover.f5w24_prover.open_fibre_f5_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop3.body AspisV2Prover.f5w24_prover.open_fibre_f5_loop3.body
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes, eq_f5w24_format_C2_POINT_BYTES]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5_loop3 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop3 = AspisV2Prover.f5w24_prover.open_fibre_f5_loop3 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5_loop3 AspisV2Prover.f5w24_prover.open_fibre_f5_loop3
  try simp only [eq_f5w24_prover_open_fibre_f5_loop3_body]
  try rfl

theorem eq_f5w24_prover_open_fibre_f5 : AspisV2ProverPin8.f5w24_prover.open_fibre_f5 = AspisV2Prover.f5w24_prover.open_fibre_f5 := by
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5 AspisV2Prover.f5w24_prover.open_fibre_f5
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField, eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_aspis_core_r0_domain_fibre_point_app, eq_aspis_core_r0_domain_fibre_point_app1, eq_f5w24_prover_open_fibre_f5_eval_f_col, eq_f5w24_prover_open_fibre_f5_loop0, eq_f5w24_prover_open_fibre_f5_loop1, eq_f5w24_prover_open_fibre_f5_loop2, eq_f5w24_prover_open_fibre_f5_loop3]
  try rfl

theorem eq_f5w24_prover_salt_at {H : Type _} : @AspisV2ProverPin8.f5w24_prover.salt_at H = @AspisV2Prover.f5w24_prover.salt_at H := by
  unfold AspisV2ProverPin8.f5w24_prover.salt_at AspisV2Prover.f5w24_prover.salt_at
  rfl
private theorem eq_f5w24_prover_salt_at_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (seed : Array Std.U8 32#usize) (u : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.salt_at H aspis_coredigestDigest32Inst hash seed u = @AspisV2Prover.f5w24_prover.salt_at H aspis_coredigestDigest32Inst hash seed u := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_salt_at H)) aspis_coredigestDigest32Inst) hash) seed) u
private theorem eq_f5w24_prover_salt_at_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.salt_at H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.salt_at H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_salt_at H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_openings_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_openings_loop0.body H = @AspisV2Prover.f5w24_prover.append_openings_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0.body AspisV2Prover.f5w24_prover.append_openings_loop0.body
  try simp only [eq_aspis_core_r0_domain_FibreIndex_get, eq_aspis_core_r0_domain_FibreIndex_new, eq_f5w24_format_QUERIES, eq_f5w24_prover_append_openings_loop0_loop0, eq_f5w24_prover_open_fibre_f5, eq_f5w24_prover_salt_at_app, eq_f5w24_prover_salt_at_app1]
  try rfl
private theorem eq_f5w24_prover_append_openings_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (queries : Array Std.U32 21#usize) (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize) (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (q1 : Slice aspis_core.field.decic.Decic) (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize) (folded_salt_seed : Array Std.U8 32#usize) («prefix» : alloc.vec.Vec Std.U8) (qi : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.append_openings_loop0.body H aspis_coredigestDigest32Inst hash queries base_coeffs h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed «prefix» qi = @AspisV2Prover.f5w24_prover.append_openings_loop0.body H aspis_coredigestDigest32Inst hash queries base_coeffs h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed «prefix» qi := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_openings_loop0_body H)) aspis_coredigestDigest32Inst) hash) queries) base_coeffs) h1_coeffs) h2_coeffs) d_coeffs) q1) c1_salt_seed) c2_salt_seed) folded_salt_seed) «prefix») qi
private theorem eq_f5w24_prover_append_openings_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_openings_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_openings_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_openings_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_openings_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_openings_loop0 H = @AspisV2Prover.f5w24_prover.append_openings_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0 AspisV2Prover.f5w24_prover.append_openings_loop0
  try simp only [eq_f5w24_prover_append_openings_loop0_body_app, eq_f5w24_prover_append_openings_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_append_openings_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) («prefix» : alloc.vec.Vec Std.U8) (queries : Array Std.U32 21#usize) (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize) (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (q1 : Slice aspis_core.field.decic.Decic) (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize) (folded_salt_seed : Array Std.U8 32#usize) (qi : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.append_openings_loop0 H aspis_coredigestDigest32Inst hash «prefix» queries base_coeffs h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed qi = @AspisV2Prover.f5w24_prover.append_openings_loop0 H aspis_coredigestDigest32Inst hash «prefix» queries base_coeffs h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed qi := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_openings_loop0 H)) aspis_coredigestDigest32Inst) hash) «prefix») queries) base_coeffs) h1_coeffs) h2_coeffs) d_coeffs) q1) c1_salt_seed) c2_salt_seed) folded_salt_seed) qi
private theorem eq_f5w24_prover_append_openings_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_openings_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_openings_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_openings_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_openings {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_openings H = @AspisV2Prover.f5w24_prover.append_openings H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_openings AspisV2Prover.f5w24_prover.append_openings
  try simp only [eq_f5w24_format_QUERIES, eq_f5w24_prover_append_openings_loop0_app, eq_f5w24_prover_append_openings_loop0_app1]
  try rfl
private theorem eq_f5w24_prover_append_openings_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) («prefix» : alloc.vec.Vec Std.U8) (queries : Array Std.U32 21#usize) (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize) (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (q1 : Slice aspis_core.field.decic.Decic) (c1_salt_seed : Array Std.U8 32#usize) (c2_salt_seed : Array Std.U8 32#usize) (folded_salt_seed : Array Std.U8 32#usize) : @AspisV2ProverPin8.f5w24_prover.append_openings H aspis_coredigestDigest32Inst hash «prefix» queries base_coeffs h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed = @AspisV2Prover.f5w24_prover.append_openings H aspis_coredigestDigest32Inst hash «prefix» queries base_coeffs h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_openings H)) aspis_coredigestDigest32Inst) hash) «prefix») queries) base_coeffs) h1_coeffs) h2_coeffs) d_coeffs) q1) c1_salt_seed) c2_salt_seed) folded_salt_seed
private theorem eq_f5w24_prover_append_openings_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_openings H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_openings H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_openings H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_append_slot : AspisV2ProverPin8.f5w24_prover.append_paths.append_slot = AspisV2Prover.f5w24_prover.append_paths.append_slot := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.append_slot AspisV2Prover.f5w24_prover.append_paths.append_slot
  rfl

theorem eq_f5w24_prover_encode_c1_block_into_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop0.body = AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop0.body AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop0.body
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4]
  try rfl

theorem eq_f5w24_prover_encode_c1_block_into_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop0 = AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop0 AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop0
  try simp only [eq_f5w24_prover_encode_c1_block_into_loop0_loop0_body]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_store_le_16 : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.store_le_16 = AspisV2Prover.speed_kernels.m31_simd.M31x4.store_le_16 := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.store_le_16 AspisV2Prover.speed_kernels.m31_simd.M31x4.store_le_16
  rfl

theorem eq_speed_kernels_phi_inverse_m31x4 : AspisV2ProverPin8.speed_kernels.phi_inverse_m31x4 = AspisV2Prover.speed_kernels.phi_inverse_m31x4 := by
  unfold AspisV2ProverPin8.speed_kernels.phi_inverse_m31x4 AspisV2Prover.speed_kernels.phi_inverse_m31x4
  try simp only [eq_aspis_core_field_M31_mul, eq_speed_kernels_m31_simd_M31x4_add, eq_speed_kernels_m31_simd_M31x4_mul_scalar, eq_speed_kernels_m31_simd_M31x4_sub]
  try rfl

theorem eq_f5w24_prover_encode_c1_block_into_loop0_loop1_body : AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop1.body = AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop1.body AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop1.body
  try simp only [eq_f5w24_format_C1_LEAF_BYTES, eq_f5w24_format_C1_POINT_BYTES, eq_speed_kernels_m31_simd_M31x4_store_le_16, eq_speed_kernels_phi_inverse_m31x4]
  try rfl

theorem eq_f5w24_prover_encode_c1_block_into_loop0_loop1 : AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop1 = AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0_loop1 AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0_loop1
  try simp only [eq_f5w24_prover_encode_c1_block_into_loop0_loop1_body]
  try rfl

theorem eq_f5w24_prover_encode_c1_block_into_loop0_body : AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0.body = AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0.body AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0.body
  try simp only [eq_f5w24_prover_encode_c1_block_into_loop0_loop0, eq_f5w24_prover_encode_c1_block_into_loop0_loop1]
  try rfl

theorem eq_f5w24_prover_encode_c1_block_into_loop0 : AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0 = AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop0 AspisV2Prover.f5w24_prover.encode_c1_block_into_loop0
  try simp only [eq_f5w24_prover_encode_c1_block_into_loop0_body]
  try rfl

theorem eq_f5w24_prover_encode_c1_block_into_loop1_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1.body H = @AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1.body AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1.body
  try simp only [eq_aspis_core_r0_merkle_C1_TAG, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app1, eq_f5w24_format_C1_LEAF_BYTES, eq_f5w24_prover_salt_at_app, eq_f5w24_prover_salt_at_app1]
  try rfl
private theorem eq_f5w24_prover_encode_c1_block_into_loop1_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (start : Std.Usize) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (out_leaves : Slice (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1.body H aspis_coredigestDigest32Inst hash start salt_seed leaf_bufs iter out_leaves = @AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1.body H aspis_coredigestDigest32Inst hash start salt_seed leaf_bufs iter out_leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_encode_c1_block_into_loop1_body H)) aspis_coredigestDigest32Inst) hash) start) salt_seed) leaf_bufs) iter) out_leaves
private theorem eq_f5w24_prover_encode_c1_block_into_loop1_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_encode_c1_block_into_loop1_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_encode_c1_block_into_loop1 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1 H = @AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1 H := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1 AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1
  try simp only [eq_f5w24_prover_encode_c1_block_into_loop1_body_app, eq_f5w24_prover_encode_c1_block_into_loop1_body_app1]
  try rfl
private theorem eq_f5w24_prover_encode_c1_block_into_loop1_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (start : Std.Usize) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : Slice Std.U8) (out_leaves : Slice (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1 H aspis_coredigestDigest32Inst iter hash start salt_seed leaf_bufs out_leaves = @AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1 H aspis_coredigestDigest32Inst iter hash start salt_seed leaf_bufs out_leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_encode_c1_block_into_loop1 H)) aspis_coredigestDigest32Inst) iter) hash) start) salt_seed) leaf_bufs) out_leaves
private theorem eq_f5w24_prover_encode_c1_block_into_loop1_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into_loop1 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.encode_c1_block_into_loop1 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_encode_c1_block_into_loop1 H) aspis_coredigestDigest32Inst

theorem eq_speed_kernels_C1_LEAF_BYTES_K : AspisV2ProverPin8.speed_kernels.C1_LEAF_BYTES_K = AspisV2Prover.speed_kernels.C1_LEAF_BYTES_K := by
  unfold AspisV2ProverPin8.speed_kernels.C1_LEAF_BYTES_K AspisV2Prover.speed_kernels.C1_LEAF_BYTES_K
  rfl

theorem eq_speed_kernels_sha256_fast_salt_into : AspisV2ProverPin8.speed_kernels.sha256_fast.salt_into = AspisV2Prover.speed_kernels.sha256_fast.salt_into := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.salt_into AspisV2Prover.speed_kernels.sha256_fast.salt_into
  rfl

theorem eq_speed_kernels_sha256_fast_hash_c1_leaves_batch_loop_body : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body = AspisV2Prover.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body AspisV2Prover.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop.body
  try simp only [eq_speed_kernels_C1_LEAF_BYTES_K, eq_speed_kernels_sha256_fast_salt_into]
  try rfl

theorem eq_speed_kernels_sha256_fast_hash_c1_leaves_batch_loop : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop = AspisV2Prover.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop AspisV2Prover.speed_kernels.sha256_fast.hash_c1_leaves_batch_loop
  try simp only [eq_speed_kernels_sha256_fast_hash_c1_leaves_batch_loop_body]
  try rfl

theorem eq_speed_kernels_sha256_fast_hash_c1_leaves_batch : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c1_leaves_batch = AspisV2Prover.speed_kernels.sha256_fast.hash_c1_leaves_batch := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c1_leaves_batch AspisV2Prover.speed_kernels.sha256_fast.hash_c1_leaves_batch
  try simp only [eq_speed_kernels_sha256_fast_hash_c1_leaves_batch_loop]
  try rfl

theorem eq_f5w24_prover_encode_c1_block_into {H : Type _} : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into H = @AspisV2Prover.f5w24_prover.encode_c1_block_into H := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c1_block_into AspisV2Prover.f5w24_prover.encode_c1_block_into
  try simp only [eq_aspis_core_r0_merkle_C1_TAG, eq_f5w24_prover_BlockDomainF5_fill_block, eq_f5w24_prover_encode_c1_block_into_loop0, eq_f5w24_prover_encode_c1_block_into_loop1_app, eq_f5w24_prover_encode_c1_block_into_loop1_app1, eq_speed_kernels_sha256_fast_hash_c1_leaves_batch]
  try rfl
private theorem eq_f5w24_prover_encode_c1_block_into_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared : f5w24_prover.SharedLoPoints) (dom : f5w24_prover.BlockDomainF5) (start : Std.Usize) (c1_packed : Array (Array (Array speed_kernels.m31_simd.M31x4 256#usize) 4#usize) 8#usize) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : Slice Std.U8) (ch : Array (alloc.vec.Vec speed_kernels.m31_simd.M31x4) 4#usize) (scratch : Slice speed_kernels.m31_simd.M31x4) (out_leaves : Slice (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into H aspis_coredigestDigest32Inst hash fast_sha shared dom start c1_packed salt_seed leaf_bufs ch scratch out_leaves = @AspisV2Prover.f5w24_prover.encode_c1_block_into H aspis_coredigestDigest32Inst hash fast_sha shared dom start c1_packed salt_seed leaf_bufs ch scratch out_leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_encode_c1_block_into H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared) dom) start) c1_packed) salt_seed) leaf_bufs) ch) scratch) out_leaves
private theorem eq_f5w24_prover_encode_c1_block_into_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.encode_c1_block_into H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.encode_c1_block_into H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_encode_c1_block_into H) aspis_coredigestDigest32Inst

theorem eq_speed_kernels_m31_simd_M31x4_from_array : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.from_array = AspisV2Prover.speed_kernels.m31_simd.M31x4.from_array := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.from_array AspisV2Prover.speed_kernels.m31_simd.M31x4.from_array
  rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_c1_channel_coeffs : AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs = AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c1_channel_coeffs AspisV2Prover.f5w24_prover.pack_c1_channel_coeffs
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4, eq_f5w24_prover_pack_c1_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4, eq_f5w24_prover_pack_c1_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c1_leaves.closure.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once
  try simp only [eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c1_leaves.closure.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app, eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1, eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
  try simp only [eq_f5w24_prover_subtree_c1_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c1_leaves.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once
  try simp only [eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c1_leaves.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app, eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1, eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone_clone : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone.clone = AspisV2Prover.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone.clone := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone.clone AspisV2Prover.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone.clone
  rfl

theorem eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone = AspisV2Prover.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone AspisV2Prover.speed_kernels.m31_simd.M31x4.Insts.CoreCloneClone
  try simp only [eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone_clone]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_zero : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.zero = AspisV2Prover.speed_kernels.m31_simd.M31x4.zero := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.zero AspisV2Prover.speed_kernels.m31_simd.M31x4.zero
  rfl

theorem eq_f5w24_prover_subtree_c1_leaves {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves H = @AspisV2Prover.f5w24_prover.subtree_c1_leaves H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves AspisV2Prover.f5w24_prover.subtree_c1_leaves
  try simp only [eq_f5w24_format_C1_LEAF_BYTES, eq_f5w24_prover_BlockDomainF5_new, eq_f5w24_prover_SUBTREE_BITS, eq_f5w24_prover_SUBTREE_LEAVES, eq_f5w24_prover_encode_c1_block_into_app, eq_f5w24_prover_encode_c1_block_into_app1, eq_f5w24_prover_subtree_c1_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app, eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone, eq_speed_kernels_m31_simd_M31x4_zero]
  try rfl
private theorem eq_f5w24_prover_subtree_c1_leaves_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared256 : f5w24_prover.SharedLoPoints) (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize) (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (salt_seed : Array Std.U8 32#usize) (sid : Std.U32) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves H aspis_coredigestDigest32Inst hash fast_sha shared256 base_coeffs d_coeffs salt_seed sid = @AspisV2Prover.f5w24_prover.subtree_c1_leaves H aspis_coredigestDigest32Inst hash fast_sha shared256 base_coeffs d_coeffs salt_seed sid := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c1_leaves H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared256) base_coeffs) d_coeffs) salt_seed) sid
private theorem eq_f5w24_prover_subtree_c1_leaves_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c1_leaves H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c1_leaves H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c1_leaves H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call
  try simp only [eq_f5w24_prover_subtree_c1_leaves_app, eq_f5w24_prover_subtree_c1_leaves_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.append_paths.closure H) (tupled_args : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut
  try simp only [eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app, eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (state : f5w24_prover.append_paths.closure H) (args : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst state args = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst state args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut H)) aspis_coredigestDigest32Inst) state) args
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once
  try simp only [eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app, eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.append_paths.closure H) (i : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app, eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app, eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1, eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_app]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_app, eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app, eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_encode_c2_block_into_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop0.body = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop0.body AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop0.body
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop0 = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop0 AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop0
  try simp only [eq_f5w24_prover_encode_c2_block_into_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop0_loop1_body : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop1.body = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop1.body AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop1.body
  try simp only [eq_f5w24_format_C2_LEAF_BYTES, eq_f5w24_format_C2_POINT_BYTES, eq_speed_kernels_m31_simd_M31x4_store_le_16, eq_speed_kernels_phi_inverse_m31x4]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop0_loop1 : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop1 = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop1 AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop1
  try simp only [eq_f5w24_prover_encode_c2_block_into_loop0_loop1_body]
  try rfl

theorem eq_speed_kernels_m31_simd_M31x4_store_le_8 : AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.store_le_8 = AspisV2Prover.speed_kernels.m31_simd.M31x4.store_le_8 := by
  unfold AspisV2ProverPin8.speed_kernels.m31_simd.M31x4.store_le_8 AspisV2Prover.speed_kernels.m31_simd.M31x4.store_le_8
  rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop0_loop2_body : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop2.body = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop2.body AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop2.body
  try simp only [eq_f5w24_format_C2_LEAF_BYTES, eq_f5w24_format_C2_POINT_BYTES, eq_speed_kernels_m31_simd_M31x4_store_le_8, eq_speed_kernels_phi_inverse_m31x4]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop0_loop2 : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop2 = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop2 := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0_loop2 AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0_loop2
  try simp only [eq_f5w24_prover_encode_c2_block_into_loop0_loop2_body]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop0_body : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0.body = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0.body AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0.body
  try simp only [eq_f5w24_prover_encode_c2_block_into_loop0_loop0, eq_f5w24_prover_encode_c2_block_into_loop0_loop1, eq_f5w24_prover_encode_c2_block_into_loop0_loop2]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop0 : AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0 = AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop0 AspisV2Prover.f5w24_prover.encode_c2_block_into_loop0
  try simp only [eq_f5w24_prover_encode_c2_block_into_loop0_body]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into_loop1_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1.body H = @AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1.body AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1.body
  try simp only [eq_aspis_core_r0_merkle_C2_TAG, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app1, eq_f5w24_format_C2_LEAF_BYTES, eq_f5w24_prover_salt_at_app, eq_f5w24_prover_salt_at_app1]
  try rfl
private theorem eq_f5w24_prover_encode_c2_block_into_loop1_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (start : Std.Usize) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (out_leaves : Slice (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1.body H aspis_coredigestDigest32Inst hash start salt_seed leaf_bufs iter out_leaves = @AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1.body H aspis_coredigestDigest32Inst hash start salt_seed leaf_bufs iter out_leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_encode_c2_block_into_loop1_body H)) aspis_coredigestDigest32Inst) hash) start) salt_seed) leaf_bufs) iter) out_leaves
private theorem eq_f5w24_prover_encode_c2_block_into_loop1_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_encode_c2_block_into_loop1_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_encode_c2_block_into_loop1 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1 H = @AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1 H := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1 AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1
  try simp only [eq_f5w24_prover_encode_c2_block_into_loop1_body_app, eq_f5w24_prover_encode_c2_block_into_loop1_body_app1]
  try rfl
private theorem eq_f5w24_prover_encode_c2_block_into_loop1_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (start : Std.Usize) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : Slice Std.U8) (out_leaves : Slice (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1 H aspis_coredigestDigest32Inst iter hash start salt_seed leaf_bufs out_leaves = @AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1 H aspis_coredigestDigest32Inst iter hash start salt_seed leaf_bufs out_leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_encode_c2_block_into_loop1 H)) aspis_coredigestDigest32Inst) iter) hash) start) salt_seed) leaf_bufs) out_leaves
private theorem eq_f5w24_prover_encode_c2_block_into_loop1_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into_loop1 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.encode_c2_block_into_loop1 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_encode_c2_block_into_loop1 H) aspis_coredigestDigest32Inst

theorem eq_speed_kernels_C2_LEAF_BYTES_K : AspisV2ProverPin8.speed_kernels.C2_LEAF_BYTES_K = AspisV2Prover.speed_kernels.C2_LEAF_BYTES_K := by
  unfold AspisV2ProverPin8.speed_kernels.C2_LEAF_BYTES_K AspisV2Prover.speed_kernels.C2_LEAF_BYTES_K
  rfl

theorem eq_speed_kernels_sha256_fast_hash_c2_leaves_batch_loop_body : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body = AspisV2Prover.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body AspisV2Prover.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop.body
  try simp only [eq_speed_kernels_C2_LEAF_BYTES_K, eq_speed_kernels_sha256_fast_salt_into]
  try rfl

theorem eq_speed_kernels_sha256_fast_hash_c2_leaves_batch_loop : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop = AspisV2Prover.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop AspisV2Prover.speed_kernels.sha256_fast.hash_c2_leaves_batch_loop
  try simp only [eq_speed_kernels_sha256_fast_hash_c2_leaves_batch_loop_body]
  try rfl

theorem eq_speed_kernels_sha256_fast_hash_c2_leaves_batch : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c2_leaves_batch = AspisV2Prover.speed_kernels.sha256_fast.hash_c2_leaves_batch := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_c2_leaves_batch AspisV2Prover.speed_kernels.sha256_fast.hash_c2_leaves_batch
  try simp only [eq_speed_kernels_sha256_fast_hash_c2_leaves_batch_loop]
  try rfl

theorem eq_f5w24_prover_encode_c2_block_into {H : Type _} : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into H = @AspisV2Prover.f5w24_prover.encode_c2_block_into H := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_c2_block_into AspisV2Prover.f5w24_prover.encode_c2_block_into
  try simp only [eq_aspis_core_r0_merkle_C2_TAG, eq_f5w24_prover_BlockDomainF5_fill_block, eq_f5w24_prover_encode_c2_block_into_loop0, eq_f5w24_prover_encode_c2_block_into_loop1_app, eq_f5w24_prover_encode_c2_block_into_loop1_app1, eq_speed_kernels_sha256_fast_hash_c2_leaves_batch]
  try rfl
private theorem eq_f5w24_prover_encode_c2_block_into_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared : f5w24_prover.SharedLoPoints) (dom : f5w24_prover.BlockDomainF5) (start : Std.Usize) (c2_packed : Array (Array (Array speed_kernels.m31_simd.M31x4 256#usize) 4#usize) 3#usize) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : Slice Std.U8) (ch : Array (alloc.vec.Vec speed_kernels.m31_simd.M31x4) 4#usize) (scratch : Slice speed_kernels.m31_simd.M31x4) (out_leaves : Slice (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into H aspis_coredigestDigest32Inst hash fast_sha shared dom start c2_packed salt_seed leaf_bufs ch scratch out_leaves = @AspisV2Prover.f5w24_prover.encode_c2_block_into H aspis_coredigestDigest32Inst hash fast_sha shared dom start c2_packed salt_seed leaf_bufs ch scratch out_leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_encode_c2_block_into H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared) dom) start) c2_packed) salt_seed) leaf_bufs) ch) scratch) out_leaves
private theorem eq_f5w24_prover_encode_c2_block_into_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.encode_c2_block_into H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.encode_c2_block_into H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_encode_c2_block_into H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_c2_channel_coeffs : AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs = AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_c2_channel_coeffs AspisV2Prover.f5w24_prover.pack_c2_channel_coeffs
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4, eq_f5w24_prover_pack_c2_channel_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4, eq_f5w24_prover_pack_c2_channel_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c2_leaves.closure.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once
  try simp only [eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c2_leaves.closure.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app, eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1, eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
  try simp only [eq_f5w24_prover_subtree_c2_leaves_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c2_leaves.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once
  try simp only [eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.subtree_c2_leaves.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app, eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1, eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_c2_leaves {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves H = @AspisV2Prover.f5w24_prover.subtree_c2_leaves H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves AspisV2Prover.f5w24_prover.subtree_c2_leaves
  try simp only [eq_f5w24_format_C2_LEAF_BYTES, eq_f5w24_prover_BlockDomainF5_new, eq_f5w24_prover_SUBTREE_BITS, eq_f5w24_prover_SUBTREE_LEAVES, eq_f5w24_prover_encode_c2_block_into_app, eq_f5w24_prover_encode_c2_block_into_app1, eq_f5w24_prover_subtree_c2_leaves_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app, eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone, eq_speed_kernels_m31_simd_M31x4_zero]
  try rfl
private theorem eq_f5w24_prover_subtree_c2_leaves_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared256 : f5w24_prover.SharedLoPoints) (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (salt_seed : Array Std.U8 32#usize) (sid : Std.U32) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves H aspis_coredigestDigest32Inst hash fast_sha shared256 h1_coeffs h2_coeffs salt_seed sid = @AspisV2Prover.f5w24_prover.subtree_c2_leaves H aspis_coredigestDigest32Inst hash fast_sha shared256 h1_coeffs h2_coeffs salt_seed sid := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_c2_leaves H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared256) h1_coeffs) h2_coeffs) salt_seed) sid
private theorem eq_f5w24_prover_subtree_c2_leaves_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_c2_leaves H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_c2_leaves H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_c2_leaves H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call
  try simp only [eq_f5w24_prover_subtree_c2_leaves_app, eq_f5w24_prover_subtree_c2_leaves_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.append_paths.closure_1 H) (tupled_args : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut
  try simp only [eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app, eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (state : f5w24_prover.append_paths.closure_1 H) (args : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst state args = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst state args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut H)) aspis_coredigestDigest32Inst) state) args
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once
  try simp only [eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app, eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.append_paths.closure_1 H) (i : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app, eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app, eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1, eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_app]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_app, eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app, eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_1.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_1_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4.call_mut
  try simp only [eq_speed_kernels_m31_simd_M31x4_from_array]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4.call_once
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4_call_once]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4 : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4 AspisV2Prover.f5w24_prover.pack_q1_g_coeffs.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31x4
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4_call_mut, eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_pack_q1_g_coeffs : AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs = AspisV2Prover.f5w24_prover.pack_q1_g_coeffs := by
  unfold AspisV2ProverPin8.f5w24_prover.pack_q1_g_coeffs AspisV2Prover.f5w24_prover.pack_q1_g_coeffs
  try simp only [eq_f5w24_prover_pack_q1_g_coeffs_closure_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4, eq_f5w24_prover_pack_q1_g_coeffs_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4, eq_f5w24_prover_pack_q1_g_coeffs_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeM31x4]
  try rfl

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0.body H = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0.body AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0.body
  try simp only [eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app1, eq_f5w24_prover_salt_at_app, eq_f5w24_prover_salt_at_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (salt_seed : Array Std.U8 32#usize) (leaf_base : Std.Usize) (zero_buf : Array Std.U8 160#usize) (iter : core.ops.range.Range Std.Usize) (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0.body H aspis_coredigestDigest32Inst hash salt_seed leaf_base zero_buf iter leaves = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0.body H aspis_coredigestDigest32Inst hash salt_seed leaf_base zero_buf iter leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_folded_leaves_g_loop0_body H)) aspis_coredigestDigest32Inst) hash) salt_seed) leaf_base) zero_buf) iter) leaves
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_folded_leaves_g_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0 H = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0 AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0
  try simp only [eq_f5w24_prover_subtree_folded_leaves_g_loop0_body_app, eq_f5w24_prover_subtree_folded_leaves_g_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (salt_seed : Array Std.U8 32#usize) (leaf_base : Std.Usize) (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (zero_buf : Array Std.U8 160#usize) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0 H aspis_coredigestDigest32Inst iter hash salt_seed leaf_base leaves zero_buf = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0 H aspis_coredigestDigest32Inst iter hash salt_seed leaf_base leaves zero_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_folded_leaves_g_loop0 H)) aspis_coredigestDigest32Inst) iter) hash) salt_seed) leaf_base) leaves) zero_buf
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_folded_leaves_g_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop1_loop0_body : AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body = AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1_loop0.body
  try simp only [eq_speed_kernels_m31_simd_M31x4_store_le_16, eq_speed_kernels_m31_simd_M31x4_store_le_8]
  try rfl

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop1_loop0 : AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1_loop0 = AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1_loop0 AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1_loop0
  try simp only [eq_f5w24_prover_subtree_folded_leaves_g_loop1_loop0_body]
  try rfl

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop1_body : AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1.body = AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1.body AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1.body
  try simp only [eq_f5w24_prover_subtree_folded_leaves_g_loop1_loop0]
  try rfl

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop1 : AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1 = AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop1 AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop1
  try simp only [eq_f5w24_prover_subtree_folded_leaves_g_loop1_body]
  try rfl

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop2_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2.body H = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2.body AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2.body
  try simp only [eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app1, eq_f5w24_prover_salt_at_app, eq_f5w24_prover_salt_at_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop2_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (hash : H) (salt_seed : Array Std.U8 32#usize) (leaf_base : Std.Usize) (leaf_bufs : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize) (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2.body H aspis_coredigestDigest32Inst i hash salt_seed leaf_base leaf_bufs iter leaves = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2.body H aspis_coredigestDigest32Inst i hash salt_seed leaf_base leaf_bufs iter leaves := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_folded_leaves_g_loop2_body H)) aspis_coredigestDigest32Inst) i) hash) salt_seed) leaf_base) leaf_bufs) iter) leaves
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop2_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_folded_leaves_g_loop2_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_subtree_folded_leaves_g_loop2 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2 H = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2 H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2 AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2
  try simp only [eq_f5w24_prover_subtree_folded_leaves_g_loop2_body_app, eq_f5w24_prover_subtree_folded_leaves_g_loop2_body_app1]
  try rfl
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop2_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (hash : H) (salt_seed : Array Std.U8 32#usize) (leaf_base : Std.Usize) (leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (leaf_bufs : alloc.vec.Vec Std.U8) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2 H aspis_coredigestDigest32Inst i iter hash salt_seed leaf_base leaves leaf_bufs = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2 H aspis_coredigestDigest32Inst i iter hash salt_seed leaf_base leaves leaf_bufs := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_folded_leaves_g_loop2 H)) aspis_coredigestDigest32Inst) i) iter) hash) salt_seed) leaf_base) leaves) leaf_bufs
private theorem eq_f5w24_prover_subtree_folded_leaves_g_loop2_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g_loop2 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g_loop2 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_folded_leaves_g_loop2 H) aspis_coredigestDigest32Inst

theorem eq_speed_kernels_sha256_fast_hash_folded_active_g_batch : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_active_g_batch = AspisV2Prover.speed_kernels.sha256_fast.hash_folded_active_g_batch := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_active_g_batch AspisV2Prover.speed_kernels.sha256_fast.hash_folded_active_g_batch
  try simp only [eq_speed_kernels_sha256_fast_hash_c2_leaves_batch]
  try rfl

theorem eq_speed_kernels_FOLDED_G_LEAF_BYTES_K : AspisV2ProverPin8.speed_kernels.FOLDED_G_LEAF_BYTES_K = AspisV2Prover.speed_kernels.FOLDED_G_LEAF_BYTES_K := by
  unfold AspisV2ProverPin8.speed_kernels.FOLDED_G_LEAF_BYTES_K AspisV2Prover.speed_kernels.FOLDED_G_LEAF_BYTES_K
  rfl

theorem eq_speed_kernels_sha256_fast_hash_folded_inactive_g_batch_loop_body : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body = AspisV2Prover.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body AspisV2Prover.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop.body
  try simp only [eq_speed_kernels_FOLDED_G_LEAF_BYTES_K, eq_speed_kernels_sha256_fast_salt_into]
  try rfl

theorem eq_speed_kernels_sha256_fast_hash_folded_inactive_g_batch_loop : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop = AspisV2Prover.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop AspisV2Prover.speed_kernels.sha256_fast.hash_folded_inactive_g_batch_loop
  try simp only [eq_speed_kernels_sha256_fast_hash_folded_inactive_g_batch_loop_body]
  try rfl

theorem eq_speed_kernels_sha256_fast_hash_folded_inactive_g_batch : AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_inactive_g_batch = AspisV2Prover.speed_kernels.sha256_fast.hash_folded_inactive_g_batch := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.hash_folded_inactive_g_batch AspisV2Prover.speed_kernels.sha256_fast.hash_folded_inactive_g_batch
  try simp only [eq_speed_kernels_sha256_fast_hash_folded_inactive_g_batch_loop]
  try rfl

theorem eq_f5w24_prover_subtree_folded_leaves_g {H : Type _} : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g H = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g H := by
  unfold AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g AspisV2Prover.f5w24_prover.subtree_folded_leaves_g
  try simp only [eq_aspis_core_r0_FIBRE_COUNT, eq_f5w24_format_FOLDED_LEAF_BYTES, eq_f5w24_prover_BlockDomainF5_eval_256_m31x4, eq_f5w24_prover_BlockDomainF5_fill_block, eq_f5w24_prover_BlockDomainF5_new, eq_f5w24_prover_SUBTREE_BITS, eq_f5w24_prover_SUBTREE_LEAVES, eq_f5w24_prover_pack_q1_g_coeffs, eq_f5w24_prover_subtree_folded_leaves_g_loop0_app, eq_f5w24_prover_subtree_folded_leaves_g_loop0_app1, eq_f5w24_prover_subtree_folded_leaves_g_loop1, eq_f5w24_prover_subtree_folded_leaves_g_loop2_app, eq_f5w24_prover_subtree_folded_leaves_g_loop2_app1, eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone, eq_speed_kernels_m31_simd_M31x4_zero, eq_speed_kernels_sha256_fast_hash_folded_active_g_batch, eq_speed_kernels_sha256_fast_hash_folded_inactive_g_batch]
  try rfl
private theorem eq_f5w24_prover_subtree_folded_leaves_g_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared1024 : f5w24_prover.SharedLoPoints) (q1 : Slice aspis_core.field.decic.Decic) (salt_seed : Array Std.U8 32#usize) (sid : Std.U32) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g H aspis_coredigestDigest32Inst hash fast_sha shared1024 q1 salt_seed sid = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g H aspis_coredigestDigest32Inst hash fast_sha shared1024 q1 salt_seed sid := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_subtree_folded_leaves_g H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared1024) q1) salt_seed) sid
private theorem eq_f5w24_prover_subtree_folded_leaves_g_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.subtree_folded_leaves_g H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.subtree_folded_leaves_g H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_subtree_folded_leaves_g H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call
  try simp only [eq_f5w24_prover_subtree_folded_leaves_g_app, eq_f5w24_prover_subtree_folded_leaves_g_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.append_paths.closure_2 H) (tupled_args : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error.call H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut
  try simp only [eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app, eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (state : f5w24_prover.append_paths.closure_2 H) (args : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst state args = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst state args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut H)) aspis_coredigestDigest32Inst) state) args
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once
  try simp only [eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app, eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.append_paths.closure_2 H) (i : Std.U32) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app, eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app, eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_call_mut_app1, eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnOnceTupleU32ResultVecArrayU832Error_app]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error {H : Type _} : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H := by
  unfold AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error
  try simp only [eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnMutTupleU32ResultVecArrayU832Error_app, eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app, eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_call_app1]
  try rfl
private theorem eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.append_paths.closure_2.Insts.CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_append_paths_closure_2_Insts_CoreOpsFunctionFnTupleU32ResultVecArrayU832Error H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_boundary_sum_28_f_loop_body : AspisV2ProverPin8.f5w24_prover.boundary_sum_28_f_loop.body = AspisV2Prover.f5w24_prover.boundary_sum_28_f_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.boundary_sum_28_f_loop.body AspisV2Prover.f5w24_prover.boundary_sum_28_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_f5w24_prover_boundary_sum_28_f_loop : AspisV2ProverPin8.f5w24_prover.boundary_sum_28_f_loop = AspisV2Prover.f5w24_prover.boundary_sum_28_f_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.boundary_sum_28_f_loop AspisV2Prover.f5w24_prover.boundary_sum_28_f_loop
  try simp only [eq_f5w24_prover_boundary_sum_28_f_loop_body]
  try rfl

theorem eq_f5w24_prover_boundary_sum_28_f : AspisV2ProverPin8.f5w24_prover.boundary_sum_28_f = AspisV2Prover.f5w24_prover.boundary_sum_28_f := by
  unfold AspisV2ProverPin8.f5w24_prover.boundary_sum_28_f AspisV2Prover.f5w24_prover.boundary_sum_28_f
  try simp only [eq_f5w24_prover_boundary_sum_28_f_loop]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop0_body : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop0.body = AspisV2Prover.f5w24_prover.carried_claims_f5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop0.body AspisV2Prover.f5w24_prover.carried_claims_f5_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop0 : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop0 = AspisV2Prover.f5w24_prover.carried_claims_f5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop0 AspisV2Prover.f5w24_prover.carried_claims_f5_loop0
  try simp only [eq_f5w24_prover_carried_claims_f5_loop0_body]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop1_body : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop1.body = AspisV2Prover.f5w24_prover.carried_claims_f5_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop1.body AspisV2Prover.f5w24_prover.carried_claims_f5_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_aspis_core_field_quintic_Quintic_ONE]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop1 : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop1 = AspisV2Prover.f5w24_prover.carried_claims_f5_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop1 AspisV2Prover.f5w24_prover.carried_claims_f5_loop1
  try simp only [eq_f5w24_prover_carried_claims_f5_loop1_body]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop2_loop0_body : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2_loop0.body = AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2_loop0.body AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop2_loop0 : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2_loop0 = AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2_loop0 AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0
  try simp only [eq_f5w24_prover_carried_claims_f5_loop2_loop0_body]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop2_body : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2.body = AspisV2Prover.f5w24_prover.carried_claims_f5_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2.body AspisV2Prover.f5w24_prover.carried_claims_f5_loop2.body
  try simp only [eq_f5w24_prover_carried_claims_f5_loop2_loop0]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop2 : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2 = AspisV2Prover.f5w24_prover.carried_claims_f5_loop2 := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop2 AspisV2Prover.f5w24_prover.carried_claims_f5_loop2
  try simp only [eq_f5w24_prover_carried_claims_f5_loop2_body]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop3_loop0_body : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3_loop0.body = AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3_loop0.body AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_f5w24_prover_ColumnsRef_get]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop3_loop0 : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3_loop0 = AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3_loop0 AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0
  try simp only [eq_f5w24_prover_carried_claims_f5_loop3_loop0_body]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop3_body : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3.body = AspisV2Prover.f5w24_prover.carried_claims_f5_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3.body AspisV2Prover.f5w24_prover.carried_claims_f5_loop3.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_carried_claims_f5_loop3_loop0]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5_loop3 : AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3 = AspisV2Prover.f5w24_prover.carried_claims_f5_loop3 := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3 AspisV2Prover.f5w24_prover.carried_claims_f5_loop3
  try simp only [eq_f5w24_prover_carried_claims_f5_loop3_body]
  try rfl

theorem eq_f5w24_prover_carried_claims_f5 : AspisV2ProverPin8.f5w24_prover.carried_claims_f5 = AspisV2Prover.f5w24_prover.carried_claims_f5 := by
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5 AspisV2Prover.f5w24_prover.carried_claims_f5
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_COLS, eq_f5w24_prover_carried_claims_f5_loop0, eq_f5w24_prover_carried_claims_f5_loop1, eq_f5w24_prover_carried_claims_f5_loop2, eq_f5w24_prover_carried_claims_f5_loop3]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop0_loop0.body = AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop0_loop0.body AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop0_loop0 = AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop0_loop0 AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0
  try simp only [eq_f5w24_prover_claim_payload_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop0_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop0.body = AspisV2Prover.f5w24_prover.claim_payload_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop0.body AspisV2Prover.f5w24_prover.claim_payload_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_f5w24_prover_claim_payload_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop0 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop0 = AspisV2Prover.f5w24_prover.claim_payload_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop0 AspisV2Prover.f5w24_prover.claim_payload_loop0
  try simp only [eq_f5w24_prover_claim_payload_loop0_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0_loop0.body = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0_loop0.body AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0_loop0 = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0_loop0 AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0_loop0
  try simp only [eq_f5w24_prover_claim_payload_loop1_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop0_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0.body = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0.body AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0.body
  try simp only [eq_f5w24_prover_claim_payload_loop1_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop0 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0 = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0 AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0
  try simp only [eq_f5w24_prover_claim_payload_loop1_loop0_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop1_loop0_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1_loop0.body = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1_loop0.body AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop1_loop0 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1_loop0 = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1_loop0 AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1_loop0
  try simp only [eq_f5w24_prover_claim_payload_loop1_loop1_loop0_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop1_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1.body = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1.body AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1.body
  try simp only [eq_f5w24_prover_claim_payload_loop1_loop1_loop0]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_loop1 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1 = AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop1 AspisV2Prover.f5w24_prover.claim_payload_loop1_loop1
  try simp only [eq_f5w24_prover_claim_payload_loop1_loop1_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1.body = AspisV2Prover.f5w24_prover.claim_payload_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1.body AspisV2Prover.f5w24_prover.claim_payload_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_claim_payload_loop1_loop0, eq_f5w24_prover_claim_payload_loop1_loop1]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop1 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop1 = AspisV2Prover.f5w24_prover.claim_payload_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1 AspisV2Prover.f5w24_prover.claim_payload_loop1
  try simp only [eq_f5w24_prover_claim_payload_loop1_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop2_loop0_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop2_loop0.body = AspisV2Prover.f5w24_prover.claim_payload_loop2_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop2_loop0.body AspisV2Prover.f5w24_prover.claim_payload_loop2_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop2_loop0 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop2_loop0 = AspisV2Prover.f5w24_prover.claim_payload_loop2_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop2_loop0 AspisV2Prover.f5w24_prover.claim_payload_loop2_loop0
  try simp only [eq_f5w24_prover_claim_payload_loop2_loop0_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop2_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop2.body = AspisV2Prover.f5w24_prover.claim_payload_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop2.body AspisV2Prover.f5w24_prover.claim_payload_loop2.body
  try simp only [eq_f5w24_format_COLS, eq_f5w24_prover_claim_payload_loop2_loop0]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop2 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop2 = AspisV2Prover.f5w24_prover.claim_payload_loop2 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop2 AspisV2Prover.f5w24_prover.claim_payload_loop2
  try simp only [eq_f5w24_prover_claim_payload_loop2_body]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop3_body : AspisV2ProverPin8.f5w24_prover.claim_payload_loop3.body = AspisV2Prover.f5w24_prover.claim_payload_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop3.body AspisV2Prover.f5w24_prover.claim_payload_loop3.body
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes]
  try rfl

theorem eq_f5w24_prover_claim_payload_loop3 : AspisV2ProverPin8.f5w24_prover.claim_payload_loop3 = AspisV2Prover.f5w24_prover.claim_payload_loop3 := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop3 AspisV2Prover.f5w24_prover.claim_payload_loop3
  try simp only [eq_f5w24_prover_claim_payload_loop3_body]
  try rfl

theorem eq_f5w24_prover_claim_payload : AspisV2ProverPin8.f5w24_prover.claim_payload = AspisV2Prover.f5w24_prover.claim_payload := by
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload AspisV2Prover.f5w24_prover.claim_payload
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_COLS, eq_f5w24_format_F_BYTES, eq_f5w24_prover_claim_payload_loop0, eq_f5w24_prover_claim_payload_loop1, eq_f5w24_prover_claim_payload_loop2, eq_f5w24_prover_claim_payload_loop3]
  try rfl

theorem eq_f5w24_prover_combine_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.combine_loop0_loop0.body = AspisV2Prover.f5w24_prover.combine_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.combine_loop0_loop0.body AspisV2Prover.f5w24_prover.combine_loop0_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul_m31]
  try rfl

theorem eq_f5w24_prover_combine_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.combine_loop0_loop0 = AspisV2Prover.f5w24_prover.combine_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.combine_loop0_loop0 AspisV2Prover.f5w24_prover.combine_loop0_loop0
  try simp only [eq_f5w24_prover_combine_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_combine_loop0_body : AspisV2ProverPin8.f5w24_prover.combine_loop0.body = AspisV2Prover.f5w24_prover.combine_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.combine_loop0.body AspisV2Prover.f5w24_prover.combine_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_from_m31, eq_aspis_core_field_decic_Decic_mul_f, eq_f5w24_prover_combine_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_combine_loop0 : AspisV2ProverPin8.f5w24_prover.combine_loop0 = AspisV2Prover.f5w24_prover.combine_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.combine_loop0 AspisV2Prover.f5w24_prover.combine_loop0
  try simp only [eq_f5w24_prover_combine_loop0_body]
  try rfl

theorem eq_f5w24_prover_combine : AspisV2ProverPin8.f5w24_prover.combine = AspisV2Prover.f5w24_prover.combine := by
  unfold AspisV2ProverPin8.f5w24_prover.combine AspisV2Prover.f5w24_prover.combine
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone, eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_prover_combine_loop0]
  try rfl

theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
  try simp only [eq_f5w24_prover_pack_c1_channel_coeffs]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c1_f5.closure.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c1_f5.closure.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app, eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1, eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c1_f5.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c1_f5.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app, eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1, eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c1_f5.closure_1 H) (tupled_args : aspis_core.r0.Error) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app, eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_reduce_subtree_root_loop0_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0.body H = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0.body AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0.body
  try simp only [eq_f5w24_prover_TREE_ARITY_LOCAL]
  try rfl
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) («prefix» : Array Std.U8 2#usize) (iter : core.ops.range.Range Std.Usize) (buf : Slice (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter buf = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter buf := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_reduce_subtree_root_loop0_loop0_body H)) aspis_coredigestDigest32Inst) hash) «prefix») iter) buf
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_reduce_subtree_root_loop0_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_reduce_subtree_root_loop0_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0 H = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0 AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0
  try simp only [eq_f5w24_prover_reduce_subtree_root_loop0_loop0_body_app, eq_f5w24_prover_reduce_subtree_root_loop0_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (buf : Slice (Array Std.U8 32#usize)) («prefix» : Array Std.U8 2#usize) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0 H aspis_coredigestDigest32Inst iter hash buf «prefix» = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0 H aspis_coredigestDigest32Inst iter hash buf «prefix» := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_reduce_subtree_root_loop0_loop0 H)) aspis_coredigestDigest32Inst) iter) hash) buf) «prefix»
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_reduce_subtree_root_loop0_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_reduce_subtree_root_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0.body H = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0.body AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0.body
  try simp only [eq_f5w24_prover_TREE_ARITY_LOCAL, eq_f5w24_prover_reduce_subtree_root_loop0_loop0_app, eq_f5w24_prover_reduce_subtree_root_loop0_loop0_app1]
  try rfl
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) («prefix» : Array Std.U8 2#usize) (iter : core.ops.range.Range Std.Usize) (buf : Slice (Array Std.U8 32#usize)) (len : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter buf len = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0.body H aspis_coredigestDigest32Inst hash «prefix» iter buf len := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_reduce_subtree_root_loop0_body H)) aspis_coredigestDigest32Inst) hash) «prefix») iter) buf) len
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_reduce_subtree_root_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_reduce_subtree_root_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0 H = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0 AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0
  try simp only [eq_f5w24_prover_reduce_subtree_root_loop0_body_app, eq_f5w24_prover_reduce_subtree_root_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (buf : Slice (Array Std.U8 32#usize)) («prefix» : Array Std.U8 2#usize) (len : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0 H aspis_coredigestDigest32Inst iter hash buf «prefix» len = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0 H aspis_coredigestDigest32Inst iter hash buf «prefix» len := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_reduce_subtree_root_loop0 H)) aspis_coredigestDigest32Inst) iter) hash) buf) «prefix») len
private theorem eq_f5w24_prover_reduce_subtree_root_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.reduce_subtree_root_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_reduce_subtree_root_loop0 H) aspis_coredigestDigest32Inst

theorem eq_speed_kernels_sha256_fast_reduce_4ary_level_inplace_loop_body : AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop.body = AspisV2Prover.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop.body AspisV2Prover.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop.body
  rfl

theorem eq_speed_kernels_sha256_fast_reduce_4ary_level_inplace_loop : AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop = AspisV2Prover.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop AspisV2Prover.speed_kernels.sha256_fast.reduce_4ary_level_inplace_loop
  try simp only [eq_speed_kernels_sha256_fast_reduce_4ary_level_inplace_loop_body]
  try rfl

theorem eq_speed_kernels_sha256_fast_reduce_4ary_level_inplace : AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_4ary_level_inplace = AspisV2Prover.speed_kernels.sha256_fast.reduce_4ary_level_inplace := by
  unfold AspisV2ProverPin8.speed_kernels.sha256_fast.reduce_4ary_level_inplace AspisV2Prover.speed_kernels.sha256_fast.reduce_4ary_level_inplace
  try simp only [eq_speed_kernels_sha256_fast_reduce_4ary_level_inplace_loop]
  try rfl

theorem eq_speed_kernels_reduce_subtree_root_fast_loop_body : AspisV2ProverPin8.speed_kernels.reduce_subtree_root_fast_loop.body = AspisV2Prover.speed_kernels.reduce_subtree_root_fast_loop.body := by
  unfold AspisV2ProverPin8.speed_kernels.reduce_subtree_root_fast_loop.body AspisV2Prover.speed_kernels.reduce_subtree_root_fast_loop.body
  try simp only [eq_speed_kernels_sha256_fast_reduce_4ary_level_inplace, eq_speed_kernels_sha256_fast_reduce_binary_level_inplace]
  try rfl

theorem eq_speed_kernels_reduce_subtree_root_fast_loop : AspisV2ProverPin8.speed_kernels.reduce_subtree_root_fast_loop = AspisV2Prover.speed_kernels.reduce_subtree_root_fast_loop := by
  unfold AspisV2ProverPin8.speed_kernels.reduce_subtree_root_fast_loop AspisV2Prover.speed_kernels.reduce_subtree_root_fast_loop
  try simp only [eq_speed_kernels_reduce_subtree_root_fast_loop_body]
  try rfl

theorem eq_speed_kernels_reduce_subtree_root_fast : AspisV2ProverPin8.speed_kernels.reduce_subtree_root_fast = AspisV2Prover.speed_kernels.reduce_subtree_root_fast := by
  unfold AspisV2ProverPin8.speed_kernels.reduce_subtree_root_fast AspisV2Prover.speed_kernels.reduce_subtree_root_fast
  try simp only [eq_speed_kernels_reduce_subtree_root_fast_loop]
  try rfl

theorem eq_f5w24_prover_reduce_subtree_root {H : Type _} : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root H = @AspisV2Prover.f5w24_prover.reduce_subtree_root H := by
  unfold AspisV2ProverPin8.f5w24_prover.reduce_subtree_root AspisV2Prover.f5w24_prover.reduce_subtree_root
  try simp only [eq_f5w24_prover_KEEP_LEVEL, eq_f5w24_prover_SUBTREE_LEAVES, eq_f5w24_prover_TREE_ARITY_LOCAL, eq_f5w24_prover_reduce_subtree_root_loop0_app, eq_f5w24_prover_reduce_subtree_root_loop0_app1, eq_speed_kernels_reduce_subtree_root_fast]
  try rfl
private theorem eq_f5w24_prover_reduce_subtree_root_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (buf : Slice (Array Std.U8 32#usize)) (fast_sha : Bool) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root H aspis_coredigestDigest32Inst hash buf fast_sha = @AspisV2Prover.f5w24_prover.reduce_subtree_root H aspis_coredigestDigest32Inst hash buf fast_sha := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_reduce_subtree_root H)) aspis_coredigestDigest32Inst) hash) buf) fast_sha
private theorem eq_f5w24_prover_reduce_subtree_root_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.reduce_subtree_root H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.reduce_subtree_root H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_reduce_subtree_root H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_loop0_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0.body H = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0.body AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0.body
  try simp only [eq_f5w24_prover_SUBTREE_BITS, eq_f5w24_prover_reduce_subtree_root_app, eq_f5w24_prover_reduce_subtree_root_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_loop0_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (hash : H) (fast_sha : Bool) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (start : Std.Usize) (iter : core.ops.range.Range Std.Usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha block_leaves start iter top_leaves sub_buf = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha block_leaves start iter top_leaves sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_loop0_loop0_body H)) aspis_coredigestDigest32Inst) i) hash) fast_sha) block_leaves) start) iter) top_leaves) sub_buf
private theorem eq_f5w24_prover_commit_c1_f5_loop0_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_loop0_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_loop0_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0 H = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0 AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0
  try simp only [eq_f5w24_prover_commit_c1_f5_loop0_loop0_body_app, eq_f5w24_prover_commit_c1_f5_loop0_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_loop0_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (hash : H) (fast_sha : Bool) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) (start : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha top_leaves block_leaves sub_buf start = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha top_leaves block_leaves sub_buf start := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_loop0_loop0 H)) aspis_coredigestDigest32Inst) i) iter) hash) fast_sha) top_leaves) block_leaves) sub_buf) start
private theorem eq_f5w24_prover_commit_c1_f5_loop0_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_loop0_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0.body H = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0.body AspisV2Prover.f5w24_prover.commit_c1_f5_loop0.body
  try simp only [eq_f5w24_prover_commit_c1_f5_loop0_loop0_app, eq_f5w24_prover_commit_c1_f5_loop0_loop0_app1, eq_f5w24_prover_encode_c1_block_into_app, eq_f5w24_prover_encode_c1_block_into_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (hash : H) (fast_sha : Bool) (n : Std.Usize) (v : alloc.vec.Vec aspis_core.field.CM31) (salt_seed : Array Std.U8 32#usize) (c1_ref : Array (Array (Array speed_kernels.m31_simd.M31x4 256#usize) 4#usize) 8#usize) (n1 : Std.Usize) (subtrees_per_block : Std.Usize) (iter : core.ops.range.Range Std.Usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (dom : f5w24_prover.BlockDomainF5) (leaf_bufs : alloc.vec.Vec Std.U8) (ch : Array (alloc.vec.Vec speed_kernels.m31_simd.M31x4) 4#usize) (scratch : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha n v salt_seed c1_ref n1 subtrees_per_block iter top_leaves dom leaf_bufs ch scratch block_leaves sub_buf = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha n v salt_seed c1_ref n1 subtrees_per_block iter top_leaves dom leaf_bufs ch scratch block_leaves sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_loop0_body H)) aspis_coredigestDigest32Inst) i) hash) fast_sha) n) v) salt_seed) c1_ref) n1) subtrees_per_block) iter) top_leaves) dom) leaf_bufs) ch) scratch) block_leaves) sub_buf
private theorem eq_f5w24_prover_commit_c1_f5_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0 H = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0 AspisV2Prover.f5w24_prover.commit_c1_f5_loop0
  try simp only [eq_f5w24_prover_commit_c1_f5_loop0_body_app, eq_f5w24_prover_commit_c1_f5_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (hash : H) (fast_sha : Bool) (n : Std.Usize) (v : alloc.vec.Vec aspis_core.field.CM31) (salt_seed : Array Std.U8 32#usize) (c1_ref : Array (Array (Array speed_kernels.m31_simd.M31x4 256#usize) 4#usize) 8#usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (n1 : Std.Usize) (subtrees_per_block : Std.Usize) (dom : f5w24_prover.BlockDomainF5) (leaf_bufs : alloc.vec.Vec Std.U8) (ch : Array (alloc.vec.Vec speed_kernels.m31_simd.M31x4) 4#usize) (scratch : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha n v salt_seed c1_ref top_leaves n1 subtrees_per_block dom leaf_bufs ch scratch block_leaves sub_buf = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha n v salt_seed c1_ref top_leaves n1 subtrees_per_block dom leaf_bufs ch scratch block_leaves sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5_loop0 H)) aspis_coredigestDigest32Inst) i) iter) hash) fast_sha) n) v) salt_seed) c1_ref) top_leaves) n1) subtrees_per_block) dom) leaf_bufs) ch) scratch) block_leaves) sub_buf
private theorem eq_f5w24_prover_commit_c1_f5_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c1_f5 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5 H = @AspisV2Prover.f5w24_prover.commit_c1_f5 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c1_f5 AspisV2Prover.f5w24_prover.commit_c1_f5
  try simp only [eq_aspis_core_r0_FIBRE_COUNT, eq_aspis_core_r0_heap_filled_app, eq_aspis_core_r0_heap_filled_app1, eq_f5w24_format_C1_LEAF_BYTES, eq_f5w24_prover_BlockDomainF5_new, eq_f5w24_prover_PrunedArityTree_from_top_leaves_app, eq_f5w24_prover_PrunedArityTree_from_top_leaves_app1, eq_f5w24_prover_SUBTREE_LEAVES, eq_f5w24_prover_TOP_LEAVES, eq_f5w24_prover_commit_c1_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app, eq_f5w24_prover_commit_c1_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_app, eq_f5w24_prover_commit_c1_f5_loop0_app, eq_f5w24_prover_commit_c1_f5_loop0_app1, eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone, eq_speed_kernels_m31_simd_M31x4_zero]
  try rfl
private theorem eq_f5w24_prover_commit_c1_f5_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared : f5w24_prover.SharedLoPoints) (base_coeffs : Array (Array aspis_core.field.M31 1024#usize) 27#usize) (d_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (salt_seed : Array Std.U8 32#usize) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5 H aspis_coredigestDigest32Inst hash fast_sha shared base_coeffs d_coeffs salt_seed = @AspisV2Prover.f5w24_prover.commit_c1_f5 H aspis_coredigestDigest32Inst hash fast_sha shared base_coeffs d_coeffs salt_seed := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c1_f5 H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared) base_coeffs) d_coeffs) salt_seed
private theorem eq_f5w24_prover_commit_c1_f5_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c1_f5 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c1_f5 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c1_f5 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut
  try simp only [eq_f5w24_prover_pack_c2_channel_coeffs]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c2_f5.closure.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c2_f5.closure.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app, eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app, eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_call_mut_app1, eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM31x4256_app]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c2_f5.closure H) (tupled_args : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564.call_mut H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c2_f5.closure H) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst c i := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H)) aspis_coredigestDigest32Inst) c) i
private theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app, eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app, eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_call_mut_app1, eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayArrayM31x42564_app]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564 H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_c2_f5.closure_1 H) (tupled_args : aspis_core.r0.Error) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app, eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_loop0_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0.body H = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0.body AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0.body
  try simp only [eq_f5w24_prover_SUBTREE_BITS, eq_f5w24_prover_reduce_subtree_root_app, eq_f5w24_prover_reduce_subtree_root_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_loop0_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (hash : H) (fast_sha : Bool) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (start : Std.Usize) (iter : core.ops.range.Range Std.Usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha block_leaves start iter top_leaves sub_buf = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha block_leaves start iter top_leaves sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_loop0_loop0_body H)) aspis_coredigestDigest32Inst) i) hash) fast_sha) block_leaves) start) iter) top_leaves) sub_buf
private theorem eq_f5w24_prover_commit_c2_f5_loop0_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_loop0_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_loop0_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0 H = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0 AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0
  try simp only [eq_f5w24_prover_commit_c2_f5_loop0_loop0_body_app, eq_f5w24_prover_commit_c2_f5_loop0_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_loop0_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (hash : H) (fast_sha : Bool) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) (start : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha top_leaves block_leaves sub_buf start = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha top_leaves block_leaves sub_buf start := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_loop0_loop0 H)) aspis_coredigestDigest32Inst) i) iter) hash) fast_sha) top_leaves) block_leaves) sub_buf) start
private theorem eq_f5w24_prover_commit_c2_f5_loop0_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_loop0_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0.body H = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0.body AspisV2Prover.f5w24_prover.commit_c2_f5_loop0.body
  try simp only [eq_f5w24_prover_commit_c2_f5_loop0_loop0_app, eq_f5w24_prover_commit_c2_f5_loop0_loop0_app1, eq_f5w24_prover_encode_c2_block_into_app, eq_f5w24_prover_encode_c2_block_into_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (hash : H) (fast_sha : Bool) (n : Std.Usize) (v : alloc.vec.Vec aspis_core.field.CM31) (salt_seed : Array Std.U8 32#usize) (c2_ref : Array (Array (Array speed_kernels.m31_simd.M31x4 256#usize) 4#usize) 3#usize) (n1 : Std.Usize) (subtrees_per_block : Std.Usize) (iter : core.ops.range.Range Std.Usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (dom : f5w24_prover.BlockDomainF5) (leaf_bufs : alloc.vec.Vec Std.U8) (ch : Array (alloc.vec.Vec speed_kernels.m31_simd.M31x4) 4#usize) (scratch : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha n v salt_seed c2_ref n1 subtrees_per_block iter top_leaves dom leaf_bufs ch scratch block_leaves sub_buf = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0.body H aspis_coredigestDigest32Inst i hash fast_sha n v salt_seed c2_ref n1 subtrees_per_block iter top_leaves dom leaf_bufs ch scratch block_leaves sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_loop0_body H)) aspis_coredigestDigest32Inst) i) hash) fast_sha) n) v) salt_seed) c2_ref) n1) subtrees_per_block) iter) top_leaves) dom) leaf_bufs) ch) scratch) block_leaves) sub_buf
private theorem eq_f5w24_prover_commit_c2_f5_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0 H = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0 AspisV2Prover.f5w24_prover.commit_c2_f5_loop0
  try simp only [eq_f5w24_prover_commit_c2_f5_loop0_body_app, eq_f5w24_prover_commit_c2_f5_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (hash : H) (fast_sha : Bool) (n : Std.Usize) (v : alloc.vec.Vec aspis_core.field.CM31) (salt_seed : Array Std.U8 32#usize) (c2_ref : Array (Array (Array speed_kernels.m31_simd.M31x4 256#usize) 4#usize) 3#usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (n1 : Std.Usize) (subtrees_per_block : Std.Usize) (dom : f5w24_prover.BlockDomainF5) (leaf_bufs : alloc.vec.Vec Std.U8) (ch : Array (alloc.vec.Vec speed_kernels.m31_simd.M31x4) 4#usize) (scratch : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (block_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha n v salt_seed c2_ref top_leaves n1 subtrees_per_block dom leaf_bufs ch scratch block_leaves sub_buf = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0 H aspis_coredigestDigest32Inst i iter hash fast_sha n v salt_seed c2_ref top_leaves n1 subtrees_per_block dom leaf_bufs ch scratch block_leaves sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5_loop0 H)) aspis_coredigestDigest32Inst) i) iter) hash) fast_sha) n) v) salt_seed) c2_ref) top_leaves) n1) subtrees_per_block) dom) leaf_bufs) ch) scratch) block_leaves) sub_buf
private theorem eq_f5w24_prover_commit_c2_f5_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_c2_f5 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5 H = @AspisV2Prover.f5w24_prover.commit_c2_f5 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_c2_f5 AspisV2Prover.f5w24_prover.commit_c2_f5
  try simp only [eq_aspis_core_r0_FIBRE_COUNT, eq_aspis_core_r0_heap_filled_app, eq_aspis_core_r0_heap_filled_app1, eq_f5w24_format_C2_LEAF_BYTES, eq_f5w24_prover_BlockDomainF5_new, eq_f5w24_prover_PrunedArityTree_from_top_leaves_app, eq_f5w24_prover_PrunedArityTree_from_top_leaves_app1, eq_f5w24_prover_SUBTREE_LEAVES, eq_f5w24_prover_TOP_LEAVES, eq_f5w24_prover_commit_c2_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayArrayM31x42564_app, eq_f5w24_prover_commit_c2_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError_app, eq_f5w24_prover_commit_c2_f5_loop0_app, eq_f5w24_prover_commit_c2_f5_loop0_app1, eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone, eq_speed_kernels_m31_simd_M31x4_zero]
  try rfl
private theorem eq_f5w24_prover_commit_c2_f5_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared : f5w24_prover.SharedLoPoints) (h1_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (h2_coeffs : Array aspis_core.field.quintic.Quintic 1024#usize) (salt_seed : Array Std.U8 32#usize) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5 H aspis_coredigestDigest32Inst hash fast_sha shared h1_coeffs h2_coeffs salt_seed = @AspisV2Prover.f5w24_prover.commit_c2_f5 H aspis_coredigestDigest32Inst hash fast_sha shared h1_coeffs h2_coeffs salt_seed := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_c2_f5 H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared) h1_coeffs) h2_coeffs) salt_seed
private theorem eq_f5w24_prover_commit_c2_f5_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_c2_f5 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_c2_f5 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_c2_f5 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H = @AspisV2Prover.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl
private theorem eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_folded_g.closure H) (tupled_args : aspis_core.r0.Error) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError H = @AspisV2Prover.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app, eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0_loop0.body = AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0_loop0.body AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0_loop0.body
  try simp only [eq_speed_kernels_m31_simd_M31x4_store_le_16, eq_speed_kernels_m31_simd_M31x4_store_le_8]
  try rfl

theorem eq_f5w24_prover_commit_folded_g_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0_loop0 = AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0_loop0 AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0_loop0
  try simp only [eq_f5w24_prover_commit_folded_g_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_commit_folded_g_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0.body = AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0.body AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0.body
  try simp only [eq_f5w24_prover_commit_folded_g_loop0_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_commit_folded_g_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0 = AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop0 AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop0
  try simp only [eq_f5w24_prover_commit_folded_g_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_commit_folded_g_loop0_loop1_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1.body H = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1.body AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1.body
  try simp only [eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app1, eq_f5w24_prover_salt_at_app, eq_f5w24_prover_salt_at_app1]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop1_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (hash : H) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : alloc.vec.Vec Std.U8) (leaf_base : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1.body H aspis_coredigestDigest32Inst i hash salt_seed leaf_bufs leaf_base iter sub_buf = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1.body H aspis_coredigestDigest32Inst i hash salt_seed leaf_bufs leaf_base iter sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g_loop0_loop1_body H)) aspis_coredigestDigest32Inst) i) hash) salt_seed) leaf_bufs) leaf_base) iter) sub_buf
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop1_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g_loop0_loop1_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_loop0_loop1 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1 H = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1 AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1
  try simp only [eq_f5w24_prover_commit_folded_g_loop0_loop1_body_app, eq_f5w24_prover_commit_folded_g_loop0_loop1_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop1_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (hash : H) (salt_seed : Array Std.U8 32#usize) (leaf_bufs : alloc.vec.Vec Std.U8) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) (leaf_base : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1 H aspis_coredigestDigest32Inst i iter hash salt_seed leaf_bufs sub_buf leaf_base = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1 H aspis_coredigestDigest32Inst i iter hash salt_seed leaf_bufs sub_buf leaf_base := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g_loop0_loop1 H)) aspis_coredigestDigest32Inst) i) iter) hash) salt_seed) leaf_bufs) sub_buf) leaf_base
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop1_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop1 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop1 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g_loop0_loop1 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_loop0_loop2_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2.body H = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2.body AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2.body
  try simp only [eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app, eq_aspis_core_state_only_private_merkle_private_leaf_hash_with_digest_app1, eq_f5w24_prover_salt_at_app, eq_f5w24_prover_salt_at_app1]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop2_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (salt_seed : Array Std.U8 32#usize) (zero_buf : Array Std.U8 160#usize) (leaf_base : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2.body H aspis_coredigestDigest32Inst hash salt_seed zero_buf leaf_base iter sub_buf = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2.body H aspis_coredigestDigest32Inst hash salt_seed zero_buf leaf_base iter sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g_loop0_loop2_body H)) aspis_coredigestDigest32Inst) hash) salt_seed) zero_buf) leaf_base) iter) sub_buf
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop2_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g_loop0_loop2_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_loop0_loop2 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2 H = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2 AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2
  try simp only [eq_f5w24_prover_commit_folded_g_loop0_loop2_body_app, eq_f5w24_prover_commit_folded_g_loop0_loop2_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop2_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.Usize) (hash : H) (salt_seed : Array Std.U8 32#usize) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) (zero_buf : Array Std.U8 160#usize) (leaf_base : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2 H aspis_coredigestDigest32Inst iter hash salt_seed sub_buf zero_buf leaf_base = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2 H aspis_coredigestDigest32Inst iter hash salt_seed sub_buf zero_buf leaf_base := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g_loop0_loop2 H)) aspis_coredigestDigest32Inst) iter) hash) salt_seed) sub_buf) zero_buf) leaf_base
private theorem eq_f5w24_prover_commit_folded_g_loop0_loop2_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0_loop2 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0_loop2 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g_loop0_loop2 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0.body H = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0.body AspisV2Prover.f5w24_prover.commit_folded_g_loop0.body
  try simp only [eq_f5w24_prover_BlockDomainF5_eval_256_m31x4, eq_f5w24_prover_BlockDomainF5_fill_block, eq_f5w24_prover_SUBTREE_BITS, eq_f5w24_prover_commit_folded_g_loop0_loop0, eq_f5w24_prover_commit_folded_g_loop0_loop1_app, eq_f5w24_prover_commit_folded_g_loop0_loop1_app1, eq_f5w24_prover_commit_folded_g_loop0_loop2_app, eq_f5w24_prover_commit_folded_g_loop0_loop2_app1, eq_f5w24_prover_reduce_subtree_root_app, eq_f5w24_prover_reduce_subtree_root_app1, eq_speed_kernels_sha256_fast_hash_folded_active_g_batch, eq_speed_kernels_sha256_fast_hash_folded_inactive_g_batch]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (i1 : Std.Usize) (hash : H) (fast_sha : Bool) (n : Std.Usize) (v : alloc.vec.Vec aspis_core.field.CM31) (salt_seed : Array Std.U8 32#usize) (q1_packed : Array (Array speed_kernels.m31_simd.M31x4 256#usize) 3#usize) (active_subtrees : Std.Usize) (zero_buf : Array Std.U8 160#usize) (iter : core.ops.range.Range Std.Usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (dom : f5w24_prover.BlockDomainF5) (w0 : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (w1 : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (w2 : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (scratch : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (leaf_bufs : alloc.vec.Vec Std.U8) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0.body H aspis_coredigestDigest32Inst i i1 hash fast_sha n v salt_seed q1_packed active_subtrees zero_buf iter top_leaves dom w0 w1 w2 scratch leaf_bufs sub_buf = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0.body H aspis_coredigestDigest32Inst i i1 hash fast_sha n v salt_seed q1_packed active_subtrees zero_buf iter top_leaves dom w0 w1 w2 scratch leaf_bufs sub_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g_loop0_body H)) aspis_coredigestDigest32Inst) i) i1) hash) fast_sha) n) v) salt_seed) q1_packed) active_subtrees) zero_buf) iter) top_leaves) dom) w0) w1) w2) scratch) leaf_bufs) sub_buf
private theorem eq_f5w24_prover_commit_folded_g_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0 H = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0 AspisV2Prover.f5w24_prover.commit_folded_g_loop0
  try simp only [eq_f5w24_prover_commit_folded_g_loop0_body_app, eq_f5w24_prover_commit_folded_g_loop0_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (hash : H) (fast_sha : Bool) (n : Std.Usize) (v : alloc.vec.Vec aspis_core.field.CM31) (salt_seed : Array Std.U8 32#usize) (q1_packed : Array (Array speed_kernels.m31_simd.M31x4 256#usize) 3#usize) (top_leaves : alloc.vec.Vec (Array Std.U8 32#usize)) (active_subtrees : Std.Usize) (dom : f5w24_prover.BlockDomainF5) (w0 : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (w1 : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (w2 : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (scratch : alloc.vec.Vec speed_kernels.m31_simd.M31x4) (leaf_bufs : alloc.vec.Vec Std.U8) (sub_buf : alloc.vec.Vec (Array Std.U8 32#usize)) (zero_buf : Array Std.U8 160#usize) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0 H aspis_coredigestDigest32Inst i i1 iter hash fast_sha n v salt_seed q1_packed top_leaves active_subtrees dom w0 w1 w2 scratch leaf_bufs sub_buf zero_buf = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0 H aspis_coredigestDigest32Inst i i1 iter hash fast_sha n v salt_seed q1_packed top_leaves active_subtrees dom w0 w1 w2 scratch leaf_bufs sub_buf zero_buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g_loop0 H)) aspis_coredigestDigest32Inst) i) i1) iter) hash) fast_sha) n) v) salt_seed) q1_packed) top_leaves) active_subtrees) dom) w0) w1) w2) scratch) leaf_bufs) sub_buf) zero_buf
private theorem eq_f5w24_prover_commit_folded_g_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_folded_g {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_folded_g H = @AspisV2Prover.f5w24_prover.commit_folded_g H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_folded_g AspisV2Prover.f5w24_prover.commit_folded_g
  try simp only [eq_aspis_core_r0_FIBRE_COUNT, eq_aspis_core_r0_heap_filled_app, eq_aspis_core_r0_heap_filled_app1, eq_f5w24_format_FOLDED_LEAF_BYTES, eq_f5w24_prover_BlockDomainF5_new, eq_f5w24_prover_PrunedArityTree_from_top_leaves_app, eq_f5w24_prover_PrunedArityTree_from_top_leaves_app1, eq_f5w24_prover_SUBTREE_BITS, eq_f5w24_prover_SUBTREE_LEAVES, eq_f5w24_prover_TOP_LEAVES, eq_f5w24_prover_commit_folded_g_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_app, eq_f5w24_prover_commit_folded_g_loop0_app, eq_f5w24_prover_commit_folded_g_loop0_app1, eq_f5w24_prover_pack_q1_g_coeffs, eq_speed_kernels_m31_simd_M31x4_Insts_CoreCloneClone, eq_speed_kernels_m31_simd_M31x4_zero]
  try rfl
private theorem eq_f5w24_prover_commit_folded_g_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (fast_sha : Bool) (shared : f5w24_prover.SharedLoPoints) (q1 : Slice aspis_core.field.decic.Decic) (salt_seed : Array Std.U8 32#usize) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g H aspis_coredigestDigest32Inst hash fast_sha shared q1 salt_seed = @AspisV2Prover.f5w24_prover.commit_folded_g H aspis_coredigestDigest32Inst hash fast_sha shared q1 salt_seed := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_folded_g H)) aspis_coredigestDigest32Inst) hash) fast_sha) shared) q1) salt_seed
private theorem eq_f5w24_prover_commit_folded_g_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_folded_g H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_folded_g H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_folded_g H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_helpers_absorb_sample {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_helpers.absorb_sample H = @AspisV2Prover.f5w24_prover.commit_helpers.absorb_sample H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_helpers.absorb_sample AspisV2Prover.f5w24_prover.commit_helpers.absorb_sample
  try simp only [eq_aspis_core_field_quintic_ordinary_sample_f, eq_f5w24_format_encode_record_f5]
  try rfl
private theorem eq_f5w24_prover_commit_helpers_absorb_sample_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (row : Std.U8) (payload : Slice Std.U8) (st : Array Std.U8 32#usize) (buf : alloc.vec.Vec Std.U8) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.absorb_sample H aspis_coredigestDigest32Inst hash row payload st buf = @AspisV2Prover.f5w24_prover.commit_helpers.absorb_sample H aspis_coredigestDigest32Inst hash row payload st buf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_helpers_absorb_sample H)) aspis_coredigestDigest32Inst) hash) row) payload) st) buf
private theorem eq_f5w24_prover_commit_helpers_absorb_sample_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.absorb_sample H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_helpers.absorb_sample H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_helpers_absorb_sample H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H = @AspisV2Prover.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once AspisV2Prover.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once
  rfl
private theorem eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.commit_helpers.closure H) (_arg_2_0 : Unit) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 = @AspisV2Prover.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 := congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H)) aspis_coredigestDigest32Inst) c) _arg_2_0
private theorem eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H = @AspisV2Prover.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError AspisV2Prover.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
  try simp only [eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app, eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_helpers.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_commit_helpers_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_helpers_empty_rows_loop_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop.body H = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop.body AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop.body
  try simp only [eq_f5w24_prover_commit_helpers_absorb_sample_app, eq_f5w24_prover_commit_helpers_absorb_sample_app1]
  try rfl
private theorem eq_f5w24_prover_commit_helpers_empty_rows_loop_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (state : Array Std.U8 32#usize) (sem_bytes : alloc.vec.Vec Std.U8) (wide : Array aspis_core.field.quintic.Quintic 17#usize) (row : Std.U8) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop.body H aspis_coredigestDigest32Inst hash state sem_bytes wide row = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop.body H aspis_coredigestDigest32Inst hash state sem_bytes wide row := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_helpers_empty_rows_loop_body H)) aspis_coredigestDigest32Inst) hash) state) sem_bytes) wide) row
private theorem eq_f5w24_prover_commit_helpers_empty_rows_loop_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_helpers_empty_rows_loop_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_helpers_empty_rows_loop {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop H = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop
  try simp only [eq_f5w24_prover_commit_helpers_empty_rows_loop_body_app, eq_f5w24_prover_commit_helpers_empty_rows_loop_body_app1]
  try rfl
private theorem eq_f5w24_prover_commit_helpers_empty_rows_loop_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (state : Array Std.U8 32#usize) (sem_bytes : alloc.vec.Vec Std.U8) (wide : Array aspis_core.field.quintic.Quintic 17#usize) (row : Std.U8) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop H aspis_coredigestDigest32Inst hash state sem_bytes wide row = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop H aspis_coredigestDigest32Inst hash state sem_bytes wide row := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_helpers_empty_rows_loop H)) aspis_coredigestDigest32Inst) hash) state) sem_bytes) wide) row
private theorem eq_f5w24_prover_commit_helpers_empty_rows_loop_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows_loop H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows_loop H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_helpers_empty_rows_loop H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_commit_helpers_empty_rows {H : Type _} : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows H = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows H := by
  unfold AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows AspisV2Prover.f5w24_prover.commit_helpers.empty_rows
  try simp only [eq_f5w24_prover_commit_helpers_empty_rows_loop_app, eq_f5w24_prover_commit_helpers_empty_rows_loop_app1]
  try rfl
private theorem eq_f5w24_prover_commit_helpers_empty_rows_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (state : Array Std.U8 32#usize) (sem_bytes : alloc.vec.Vec Std.U8) (wide : Array aspis_core.field.quintic.Quintic 17#usize) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows H aspis_coredigestDigest32Inst hash state sem_bytes wide = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows H aspis_coredigestDigest32Inst hash state sem_bytes wide := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_commit_helpers_empty_rows H)) aspis_coredigestDigest32Inst) hash) state) sem_bytes) wide
private theorem eq_f5w24_prover_commit_helpers_empty_rows_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.commit_helpers.empty_rows H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.commit_helpers.empty_rows H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_commit_helpers_empty_rows H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_cube_sum_f_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0_loop0.body = AspisV2Prover.f5w24_prover.cube_sum_f_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0_loop0.body AspisV2Prover.f5w24_prover.cube_sum_f_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_f5w24_prover_cube_sum_f_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0_loop0 = AspisV2Prover.f5w24_prover.cube_sum_f_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0_loop0 AspisV2Prover.f5w24_prover.cube_sum_f_loop0_loop0
  try simp only [eq_f5w24_prover_cube_sum_f_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_cube_sum_f_loop0_body : AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0.body = AspisV2Prover.f5w24_prover.cube_sum_f_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0.body AspisV2Prover.f5w24_prover.cube_sum_f_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_f5w24_prover_cube_sum_f_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_cube_sum_f_loop0 : AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0 = AspisV2Prover.f5w24_prover.cube_sum_f_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.cube_sum_f_loop0 AspisV2Prover.f5w24_prover.cube_sum_f_loop0
  try simp only [eq_f5w24_prover_cube_sum_f_loop0_body]
  try rfl

theorem eq_f5w24_prover_cube_sum_f : AspisV2ProverPin8.f5w24_prover.cube_sum_f = AspisV2Prover.f5w24_prover.cube_sum_f := by
  unfold AspisV2ProverPin8.f5w24_prover.cube_sum_f AspisV2Prover.f5w24_prover.cube_sum_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_f5w24_prover_cube_sum_f_loop0]
  try rfl

theorem eq_f5w24_rank_selected : AspisV2ProverPin8.f5w24_rank.selected = AspisV2Prover.f5w24_rank.selected := by
  unfold AspisV2ProverPin8.f5w24_rank.selected AspisV2Prover.f5w24_rank.selected
  rfl

theorem eq_transport_Variant_Insts_CoreCmpPartialEqVariant_eq : AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq = AspisV2Prover.transport.Variant.Insts.CoreCmpPartialEqVariant.eq := by
  unfold AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq AspisV2Prover.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
  rfl

theorem eq_transport_TAU : AspisV2ProverPin8.transport.TAU = AspisV2Prover.transport.TAU := by
  unfold AspisV2ProverPin8.transport.TAU AspisV2Prover.transport.TAU
  rfl

theorem eq_transport_Variant_row_loop_body : AspisV2ProverPin8.transport.Variant.row_loop.body = AspisV2Prover.transport.Variant.row_loop.body := by
  unfold AspisV2ProverPin8.transport.Variant.row_loop.body AspisV2Prover.transport.Variant.row_loop.body
  try simp only [eq_transport_TAU]
  try rfl

theorem eq_transport_Variant_row_loop : AspisV2ProverPin8.transport.Variant.row_loop = AspisV2Prover.transport.Variant.row_loop := by
  unfold AspisV2ProverPin8.transport.Variant.row_loop AspisV2Prover.transport.Variant.row_loop
  try simp only [eq_transport_Variant_row_loop_body]
  try rfl

theorem eq_transport_Variant_row : AspisV2ProverPin8.transport.Variant.row = AspisV2Prover.transport.Variant.row := by
  unfold AspisV2ProverPin8.transport.Variant.row AspisV2Prover.transport.Variant.row
  try simp only [eq_aspis_core_r0_transport_COEFFICIENT_TO_ROW, eq_transport_Variant_Insts_CoreCmpPartialEqVariant_eq, eq_transport_Variant_row_loop]
  try rfl

theorem eq_f5w24_prover_derive_balanced_d_loop_body : AspisV2ProverPin8.f5w24_prover.derive_balanced_d_loop.body = AspisV2Prover.f5w24_prover.derive_balanced_d_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_balanced_d_loop.body AspisV2Prover.f5w24_prover.derive_balanced_d_loop.body
  try simp only [eq_f5w24_rank_selected, eq_transport_Variant_row]
  try rfl

theorem eq_f5w24_prover_derive_balanced_d_loop : AspisV2ProverPin8.f5w24_prover.derive_balanced_d_loop = AspisV2Prover.f5w24_prover.derive_balanced_d_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_balanced_d_loop AspisV2Prover.f5w24_prover.derive_balanced_d_loop
  try simp only [eq_f5w24_prover_derive_balanced_d_loop_body]
  try rfl

theorem eq_f5w24_prover_try_sample_f_uniform : AspisV2ProverPin8.f5w24_prover.try_sample_f_uniform = AspisV2Prover.f5w24_prover.try_sample_f_uniform := by
  unfold AspisV2ProverPin8.f5w24_prover.try_sample_f_uniform AspisV2Prover.f5w24_prover.try_sample_f_uniform
  try simp only [eq_aspis_core_field_quintic_ordinary_sample_f, eq_f5w24_prover_UNIFORM_F_LIMIT_LE_U64]
  try rfl

theorem eq_f5w24_prover_sample_f_uniform_row {H : Type _} : @AspisV2ProverPin8.f5w24_prover.sample_f_uniform_row H = @AspisV2Prover.f5w24_prover.sample_f_uniform_row H := by
  unfold AspisV2ProverPin8.f5w24_prover.sample_f_uniform_row AspisV2Prover.f5w24_prover.sample_f_uniform_row
  try simp only [eq_f5w24_prover_try_sample_f_uniform]
  try rfl
private theorem eq_f5w24_prover_sample_f_uniform_row_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (col_seed : Array Std.U8 32#usize) (row : Std.U32) : @AspisV2ProverPin8.f5w24_prover.sample_f_uniform_row H aspis_coredigestDigest32Inst hash col_seed row = @AspisV2Prover.f5w24_prover.sample_f_uniform_row H aspis_coredigestDigest32Inst hash col_seed row := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_sample_f_uniform_row H)) aspis_coredigestDigest32Inst) hash) col_seed) row
private theorem eq_f5w24_prover_sample_f_uniform_row_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.sample_f_uniform_row H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.sample_f_uniform_row H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_sample_f_uniform_row H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_derive_f5_column_loop_body {H : Type _} : @AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop.body H = @AspisV2Prover.f5w24_prover.derive_f5_column_loop.body H := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop.body AspisV2Prover.f5w24_prover.derive_f5_column_loop.body
  try simp only [eq_f5w24_prover_sample_f_uniform_row_app, eq_f5w24_prover_sample_f_uniform_row_app1]
  try rfl
private theorem eq_f5w24_prover_derive_f5_column_loop_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (seed : Array Std.U8 32#usize) (out : Array aspis_core.field.quintic.Quintic 1024#usize) (row : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop.body H aspis_coredigestDigest32Inst hash seed out row = @AspisV2Prover.f5w24_prover.derive_f5_column_loop.body H aspis_coredigestDigest32Inst hash seed out row := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_derive_f5_column_loop_body H)) aspis_coredigestDigest32Inst) hash) seed) out) row
private theorem eq_f5w24_prover_derive_f5_column_loop_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.derive_f5_column_loop.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_derive_f5_column_loop_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_derive_f5_column_loop {H : Type _} : @AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop H = @AspisV2Prover.f5w24_prover.derive_f5_column_loop H := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop AspisV2Prover.f5w24_prover.derive_f5_column_loop
  try simp only [eq_f5w24_prover_derive_f5_column_loop_body_app, eq_f5w24_prover_derive_f5_column_loop_body_app1]
  try rfl
private theorem eq_f5w24_prover_derive_f5_column_loop_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (seed : Array Std.U8 32#usize) (out : Array aspis_core.field.quintic.Quintic 1024#usize) (row : Std.Usize) : @AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop H aspis_coredigestDigest32Inst hash seed out row = @AspisV2Prover.f5w24_prover.derive_f5_column_loop H aspis_coredigestDigest32Inst hash seed out row := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_derive_f5_column_loop H)) aspis_coredigestDigest32Inst) hash) seed) out) row
private theorem eq_f5w24_prover_derive_f5_column_loop_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.derive_f5_column_loop H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.derive_f5_column_loop H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_derive_f5_column_loop H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_derive_f5_column {H : Type _} : @AspisV2ProverPin8.f5w24_prover.derive_f5_column H = @AspisV2Prover.f5w24_prover.derive_f5_column H := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_f5_column AspisV2Prover.f5w24_prover.derive_f5_column
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_derive_f5_column_loop_app, eq_f5w24_prover_derive_f5_column_loop_app1]
  try rfl
private theorem eq_f5w24_prover_derive_f5_column_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (domain_sep : Slice Std.U8) (nonce : Array Std.U8 32#usize) (ctx_bytes : Slice Std.U8) : @AspisV2ProverPin8.f5w24_prover.derive_f5_column H aspis_coredigestDigest32Inst hash domain_sep nonce ctx_bytes = @AspisV2Prover.f5w24_prover.derive_f5_column H aspis_coredigestDigest32Inst hash domain_sep nonce ctx_bytes := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_derive_f5_column H)) aspis_coredigestDigest32Inst) hash) domain_sep) nonce) ctx_bytes
private theorem eq_f5w24_prover_derive_f5_column_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.derive_f5_column H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.derive_f5_column H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_derive_f5_column H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_inactive_sum_f_loop_body : AspisV2ProverPin8.f5w24_prover.inactive_sum_f_loop.body = AspisV2Prover.f5w24_prover.inactive_sum_f_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_f_loop.body AspisV2Prover.f5w24_prover.inactive_sum_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add]
  try rfl

theorem eq_f5w24_prover_inactive_sum_f_loop : AspisV2ProverPin8.f5w24_prover.inactive_sum_f_loop = AspisV2Prover.f5w24_prover.inactive_sum_f_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_f_loop AspisV2Prover.f5w24_prover.inactive_sum_f_loop
  try simp only [eq_f5w24_prover_inactive_sum_f_loop_body]
  try rfl

theorem eq_f5w24_prover_inactive_sum_f : AspisV2ProverPin8.f5w24_prover.inactive_sum_f = AspisV2Prover.f5w24_prover.inactive_sum_f := by
  unfold AspisV2ProverPin8.f5w24_prover.inactive_sum_f AspisV2Prover.f5w24_prover.inactive_sum_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_inactive_sum_f_loop]
  try rfl

theorem eq_f5w24_prover_derive_balanced_d {H : Type _} : @AspisV2ProverPin8.f5w24_prover.derive_balanced_d H = @AspisV2Prover.f5w24_prover.derive_balanced_d H := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_balanced_d AspisV2Prover.f5w24_prover.derive_balanced_d
  try simp only [eq_aspis_core_field_quintic_Quintic_sub, eq_f5w24_prover_derive_balanced_d_loop, eq_f5w24_prover_derive_f5_column_app, eq_f5w24_prover_derive_f5_column_app1, eq_f5w24_prover_inactive_sum_f]
  try rfl
private theorem eq_f5w24_prover_derive_balanced_d_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (nonce : Array Std.U8 32#usize) (ctx_bytes : Slice Std.U8) (masks : Array Std.U16 64#usize) : @AspisV2ProverPin8.f5w24_prover.derive_balanced_d H aspis_coredigestDigest32Inst hash nonce ctx_bytes masks = @AspisV2Prover.f5w24_prover.derive_balanced_d H aspis_coredigestDigest32Inst hash nonce ctx_bytes masks := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_derive_balanced_d H)) aspis_coredigestDigest32Inst) hash) nonce) ctx_bytes) masks
private theorem eq_f5w24_prover_derive_balanced_d_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.derive_balanced_d H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.derive_balanced_d H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_derive_balanced_d H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_derive_balanced_h_padding_loop_body : AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding_loop.body = AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding_loop.body AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_f5w24_prover_derive_balanced_h_padding_loop : AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding_loop = AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding_loop AspisV2Prover.f5w24_prover.derive_balanced_h_padding_loop
  try simp only [eq_f5w24_prover_derive_balanced_h_padding_loop_body]
  try rfl

theorem eq_f5w24_prover_derive_balanced_h_padding {H : Type _} : @AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding H = @AspisV2Prover.f5w24_prover.derive_balanced_h_padding H := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding AspisV2Prover.f5w24_prover.derive_balanced_h_padding
  try simp only [eq_aspis_core_field_quintic_Quintic_sub, eq_f5w24_prover_derive_balanced_h_padding_loop, eq_f5w24_prover_derive_f5_column_app, eq_f5w24_prover_derive_f5_column_app1, eq_f5w24_prover_inactive_sum_f]
  try rfl
private theorem eq_f5w24_prover_derive_balanced_h_padding_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (domain_sep : Slice Std.U8) (nonce : Array Std.U8 32#usize) (ctx_bytes : Slice Std.U8) (masks : Array Std.U16 64#usize) : @AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding H aspis_coredigestDigest32Inst hash domain_sep nonce ctx_bytes masks = @AspisV2Prover.f5w24_prover.derive_balanced_h_padding H aspis_coredigestDigest32Inst hash domain_sep nonce ctx_bytes masks := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_derive_balanced_h_padding H)) aspis_coredigestDigest32Inst) hash) domain_sep) nonce) ctx_bytes) masks
private theorem eq_f5w24_prover_derive_balanced_h_padding_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.derive_balanced_h_padding H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.derive_balanced_h_padding H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_derive_balanced_h_padding H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_derive_salt_seed {H : Type _} : @AspisV2ProverPin8.f5w24_prover.derive_salt_seed H = @AspisV2Prover.f5w24_prover.derive_salt_seed H := by
  unfold AspisV2ProverPin8.f5w24_prover.derive_salt_seed AspisV2Prover.f5w24_prover.derive_salt_seed
  rfl
private theorem eq_f5w24_prover_derive_salt_seed_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (nonce : Array Std.U8 32#usize) (ctx_bytes : Slice Std.U8) (tag : Std.U8) : @AspisV2ProverPin8.f5w24_prover.derive_salt_seed H aspis_coredigestDigest32Inst hash nonce ctx_bytes tag = @AspisV2Prover.f5w24_prover.derive_salt_seed H aspis_coredigestDigest32Inst hash nonce ctx_bytes tag := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_derive_salt_seed H)) aspis_coredigestDigest32Inst) hash) nonce) ctx_bytes) tag
private theorem eq_f5w24_prover_derive_salt_seed_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.derive_salt_seed H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.derive_salt_seed H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_derive_salt_seed H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_distinct_sorted_loop_body : AspisV2ProverPin8.f5w24_prover.distinct_sorted_loop.body = AspisV2Prover.f5w24_prover.distinct_sorted_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.distinct_sorted_loop.body AspisV2Prover.f5w24_prover.distinct_sorted_loop.body
  rfl

theorem eq_f5w24_prover_distinct_sorted_loop : AspisV2ProverPin8.f5w24_prover.distinct_sorted_loop = AspisV2Prover.f5w24_prover.distinct_sorted_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.distinct_sorted_loop AspisV2Prover.f5w24_prover.distinct_sorted_loop
  try simp only [eq_f5w24_prover_distinct_sorted_loop_body]
  try rfl

theorem eq_f5w24_prover_distinct_sorted : AspisV2ProverPin8.f5w24_prover.distinct_sorted = AspisV2Prover.f5w24_prover.distinct_sorted := by
  unfold AspisV2ProverPin8.f5w24_prover.distinct_sorted AspisV2Prover.f5w24_prover.distinct_sorted
  try simp only [eq_f5w24_format_QUERIES, eq_f5w24_prover_distinct_sorted_loop]
  try rfl

theorem eq_f5w24_prover_encode_f_slice_loop_body : AspisV2ProverPin8.f5w24_prover.encode_f_slice_loop.body = AspisV2Prover.f5w24_prover.encode_f_slice_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_f_slice_loop.body AspisV2Prover.f5w24_prover.encode_f_slice_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes]
  try rfl

theorem eq_f5w24_prover_encode_f_slice_loop : AspisV2ProverPin8.f5w24_prover.encode_f_slice_loop = AspisV2Prover.f5w24_prover.encode_f_slice_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_f_slice_loop AspisV2Prover.f5w24_prover.encode_f_slice_loop
  try simp only [eq_f5w24_prover_encode_f_slice_loop_body]
  try rfl

theorem eq_f5w24_prover_encode_f_slice : AspisV2ProverPin8.f5w24_prover.encode_f_slice = AspisV2Prover.f5w24_prover.encode_f_slice := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_f_slice AspisV2Prover.f5w24_prover.encode_f_slice
  try simp only [eq_f5w24_format_F_BYTES, eq_f5w24_prover_encode_f_slice_loop]
  try rfl

theorem eq_f5w24_prover_encode_g_slice_loop_body : AspisV2ProverPin8.f5w24_prover.encode_g_slice_loop.body = AspisV2Prover.f5w24_prover.encode_g_slice_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_g_slice_loop.body AspisV2Prover.f5w24_prover.encode_g_slice_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_to_le_bytes]
  try rfl

theorem eq_f5w24_prover_encode_g_slice_loop : AspisV2ProverPin8.f5w24_prover.encode_g_slice_loop = AspisV2Prover.f5w24_prover.encode_g_slice_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_g_slice_loop AspisV2Prover.f5w24_prover.encode_g_slice_loop
  try simp only [eq_f5w24_prover_encode_g_slice_loop_body]
  try rfl

theorem eq_f5w24_prover_encode_g_slice : AspisV2ProverPin8.f5w24_prover.encode_g_slice = AspisV2Prover.f5w24_prover.encode_g_slice := by
  unfold AspisV2ProverPin8.f5w24_prover.encode_g_slice AspisV2Prover.f5w24_prover.encode_g_slice
  try simp only [eq_f5w24_prover_encode_g_slice_loop]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0_loop0.body = AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0_loop0.body AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0_loop0 = AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0_loop0 AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0
  try simp only [eq_f5w24_prover_eval_at_ood_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop0_body : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0.body = AspisV2Prover.f5w24_prover.eval_at_ood_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0.body AspisV2Prover.f5w24_prover.eval_at_ood_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub, eq_f5w24_prover_eval_at_ood_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop0 : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0 = AspisV2Prover.f5w24_prover.eval_at_ood_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop0 AspisV2Prover.f5w24_prover.eval_at_ood_loop0
  try simp only [eq_f5w24_prover_eval_at_ood_loop0_body]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop1_loop0_body : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop0.body = AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop0.body AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop1_loop0 : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop0 = AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop0 AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop0
  try simp only [eq_f5w24_prover_eval_at_ood_loop1_loop0_body]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop1_loop1_body : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop1.body = AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop1.body AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop1_loop1 : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop1 = AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop1 AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop1
  try simp only [eq_f5w24_prover_eval_at_ood_loop1_loop1_body]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop1_body : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1.body = AspisV2Prover.f5w24_prover.eval_at_ood_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1.body AspisV2Prover.f5w24_prover.eval_at_ood_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul, eq_f5w24_prover_eval_at_ood_loop1_loop0, eq_f5w24_prover_eval_at_ood_loop1_loop1]
  try rfl

theorem eq_f5w24_prover_eval_at_ood_loop1 : AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1 = AspisV2Prover.f5w24_prover.eval_at_ood_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1 AspisV2Prover.f5w24_prover.eval_at_ood_loop1
  try simp only [eq_f5w24_prover_eval_at_ood_loop1_body]
  try rfl

theorem eq_f5w24_prover_eval_at_ood : AspisV2ProverPin8.f5w24_prover.eval_at_ood = AspisV2Prover.f5w24_prover.eval_at_ood := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood AspisV2Prover.f5w24_prover.eval_at_ood
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_COLS, eq_f5w24_prover_eval_at_ood_loop0, eq_f5w24_prover_eval_at_ood_loop1]
  try rfl

theorem eq_f5w24_prover_eval_poly_28_f_loop_body : AspisV2ProverPin8.f5w24_prover.eval_poly_28_f_loop.body = AspisV2Prover.f5w24_prover.eval_poly_28_f_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_poly_28_f_loop.body AspisV2Prover.f5w24_prover.eval_poly_28_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_add]
  try rfl

theorem eq_f5w24_prover_eval_poly_28_f_loop : AspisV2ProverPin8.f5w24_prover.eval_poly_28_f_loop = AspisV2Prover.f5w24_prover.eval_poly_28_f_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_poly_28_f_loop AspisV2Prover.f5w24_prover.eval_poly_28_f_loop
  try simp only [eq_f5w24_prover_eval_poly_28_f_loop_body]
  try rfl

theorem eq_f5w24_prover_eval_poly_28_f : AspisV2ProverPin8.f5w24_prover.eval_poly_28_f = AspisV2Prover.f5w24_prover.eval_poly_28_f := by
  unfold AspisV2ProverPin8.f5w24_prover.eval_poly_28_f AspisV2Prover.f5w24_prover.eval_poly_28_f
  try simp only [eq_f5w24_prover_eval_poly_28_f_loop]
  try rfl

theorem eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut : AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut = AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut := by
  unfold AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
  rfl

theorem eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once : AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once = AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic.call_once
  try simp only [eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut]
  try rfl

theorem eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic : AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic = AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQuintic
  try simp only [eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic_call_once]
  try rfl

theorem eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic : AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic = AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic := by
  unfold AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic AspisV2Prover.f5w24_prover.gather_lane_claims_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
  try simp only [eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic_call_mut, eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeQuintic]
  try rfl

theorem eq_f5w24_prover_gather_lane_claims_f5 : AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5 = AspisV2Prover.f5w24_prover.gather_lane_claims_f5 := by
  unfold AspisV2ProverPin8.f5w24_prover.gather_lane_claims_f5 AspisV2Prover.f5w24_prover.gather_lane_claims_f5
  try simp only [eq_f5w24_prover_gather_lane_claims_f5_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0 = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0 AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0
  try simp only [eq_f5w24_prover_interpolate_28_f_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0.body = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0.body AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_ZERO, eq_aspis_core_field_M31_mul, eq_aspis_core_field_P, eq_f5w24_prover_interpolate_28_f_loop0_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0 = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0 AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0
  try simp only [eq_f5w24_prover_interpolate_28_f_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0_loop1_body : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop1.body = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop1.body AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0_loop1 : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop1 = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop1 AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop1
  try simp only [eq_f5w24_prover_interpolate_28_f_loop0_loop1_body]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0_body : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0.body = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0.body AspisV2Prover.f5w24_prover.interpolate_28_f_loop0.body
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_try_inv, eq_aspis_core_field_M31_ONE, eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_f5w24_prover_interpolate_28_f_loop0_loop0, eq_f5w24_prover_interpolate_28_f_loop0_loop1]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f_loop0 : AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0 = AspisV2Prover.f5w24_prover.interpolate_28_f_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0 AspisV2Prover.f5w24_prover.interpolate_28_f_loop0
  try simp only [eq_f5w24_prover_interpolate_28_f_loop0_body]
  try rfl

theorem eq_f5w24_prover_interpolate_28_f : AspisV2ProverPin8.f5w24_prover.interpolate_28_f = AspisV2Prover.f5w24_prover.interpolate_28_f := by
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f AspisV2Prover.f5w24_prover.interpolate_28_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_interpolate_28_f_loop0]
  try rfl

theorem eq_f5w24_prover_line_values_into_f5_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0.body = AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0.body AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_add, eq_aspis_core_field_quintic_Quintic_mul_m31, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_f5w24_prover_line_values_into_f5_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0 = AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0 AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0
  try simp only [eq_f5w24_prover_line_values_into_f5_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_line_values_into_f5_loop0_body : AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0.body = AspisV2Prover.f5w24_prover.line_values_into_f5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0.body AspisV2Prover.f5w24_prover.line_values_into_f5_loop0.body
  try simp only [eq_f5w24_prover_line_values_into_f5_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_line_values_into_f5_loop0 : AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0 = AspisV2Prover.f5w24_prover.line_values_into_f5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0 AspisV2Prover.f5w24_prover.line_values_into_f5_loop0
  try simp only [eq_f5w24_prover_line_values_into_f5_loop0_body]
  try rfl

theorem eq_f5w24_prover_line_values_into_f5 : AspisV2ProverPin8.f5w24_prover.line_values_into_f5 = AspisV2Prover.f5w24_prover.line_values_into_f5 := by
  unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5 AspisV2Prover.f5w24_prover.line_values_into_f5
  try simp only [eq_f5w24_format_COLS, eq_f5w24_prover_line_values_into_f5_loop0]
  try rfl

theorem eq_f5w24_prover_mask_at_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.mask_at_loop0_loop0.body = AspisV2Prover.f5w24_prover.mask_at_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.mask_at_loop0_loop0.body AspisV2Prover.f5w24_prover.mask_at_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_add]
  try rfl

theorem eq_f5w24_prover_mask_at_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.mask_at_loop0_loop0 = AspisV2Prover.f5w24_prover.mask_at_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.mask_at_loop0_loop0 AspisV2Prover.f5w24_prover.mask_at_loop0_loop0
  try simp only [eq_f5w24_prover_mask_at_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_mask_at_loop0_body : AspisV2ProverPin8.f5w24_prover.mask_at_loop0.body = AspisV2Prover.f5w24_prover.mask_at_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.mask_at_loop0.body AspisV2Prover.f5w24_prover.mask_at_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_f5w24_prover_mask_at_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_mask_at_loop0 : AspisV2ProverPin8.f5w24_prover.mask_at_loop0 = AspisV2Prover.f5w24_prover.mask_at_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.mask_at_loop0 AspisV2Prover.f5w24_prover.mask_at_loop0
  try simp only [eq_f5w24_prover_mask_at_loop0_body]
  try rfl

theorem eq_f5w24_prover_mask_at : AspisV2ProverPin8.f5w24_prover.mask_at = AspisV2Prover.f5w24_prover.mask_at := by
  unfold AspisV2ProverPin8.f5w24_prover.mask_at AspisV2Prover.f5w24_prover.mask_at
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_mask_at_loop0]
  try rfl

theorem eq_f5w24_prover_point_claims_f5 : AspisV2ProverPin8.f5w24_prover.point_claims_f5 = AspisV2Prover.f5w24_prover.point_claims_f5 := by
  unfold AspisV2ProverPin8.f5w24_prover.point_claims_f5 AspisV2Prover.f5w24_prover.point_claims_f5
  try simp only [eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f, eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f, eq_f5w24_prover_carried_claims_f5]
  try rfl

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once
  rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.prove_f5w24_attempt.closure H) (_arg_2_0 : Unit) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 := congrFun (congrFun (congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H)) aspis_coredigestDigest32Inst) c) _arg_2_0
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
  try simp only [eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app, eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once
  rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.prove_f5w24_attempt.closure_1 H) (tupled_args : aspis_prover.state_only_hiding.StateOnlyMaskBuildError) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
  try simp only [eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app, eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_1_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once
  rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.prove_f5w24_attempt.closure_2 H) (tupled_args : aspis_prover.state_only_hiding.StateOnlyMaskBuildError) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
  try simp only [eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app, eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_2_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once
  rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.prove_f5w24_attempt.closure_3 H) (tupled_args : aspis_prover.state_only_hiding.StateOnlyMaskBuildError) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
  try simp only [eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app, eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_3_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once
  rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_prover.prove_f5w24_attempt.closure_4 H) (tupled_args : aspis_prover.state_only_hiding.StateOnlyMaskBuildError) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
  try simp only [eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app, eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_closure_4_Insts_CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError H)) aspis_coredigestDigest32Inst

theorem eq_transport_Variant_tag : AspisV2ProverPin8.transport.Variant.tag = AspisV2Prover.transport.Variant.tag := by
  unfold AspisV2ProverPin8.transport.Variant.tag AspisV2Prover.transport.Variant.tag
  rfl

theorem eq_f5w24_prover_prove_f5w24_attempt_fixture_secret {H : Type _} : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.fixture_secret H = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret H := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.fixture_secret AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret
  try simp only [eq_transport_Variant_tag]
  try rfl
private theorem eq_f5w24_prover_prove_f5w24_attempt_fixture_secret_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (seed : Slice Std.U8) (public_bytes : Slice Std.U8) (dom : Slice Std.U8) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.fixture_secret H aspis_coredigestDigest32Inst hash seed public_bytes dom = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret H aspis_coredigestDigest32Inst hash seed public_bytes dom := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_prover_prove_f5w24_attempt_fixture_secret H)) aspis_coredigestDigest32Inst) hash) seed) public_bytes) dom
private theorem eq_f5w24_prover_prove_f5w24_attempt_fixture_secret_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.fixture_secret H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_prover.prove_f5w24_attempt.fixture_secret H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_prover_prove_f5w24_attempt_fixture_secret H) aspis_coredigestDigest32Inst

theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut {T : Type _} : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut T = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut T := by
  unfold AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut
  try simp only [eq_transport_Variant_row]
  try rfl
private theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) (c : transport.Variant.coefficients.closure T) (tupled_args : Std.Usize) : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut T coremarkerCopyInst c tupled_args = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut T coremarkerCopyInst c tupled_args := congrFun (congrFun (congrFun ((@eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut T)) coremarkerCopyInst) c) tupled_args
private theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut_app1 {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut T coremarkerCopyInst = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut T coremarkerCopyInst := congrFun (@eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut T) coremarkerCopyInst

theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_call_once {T : Type _} : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once T = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once T := by
  unfold AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once
  try simp only [eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut_app, eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut_app1]
  try rfl
private theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_call_once_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) (c : transport.Variant.coefficients.closure T) (i : Std.Usize) : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once T coremarkerCopyInst c i = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once T coremarkerCopyInst c i := congrFun (congrFun (congrFun ((@eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_call_once T)) coremarkerCopyInst) c) i
private theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_call_once_app1 {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once T coremarkerCopyInst = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT.call_once T coremarkerCopyInst := congrFun (@eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_call_once T) coremarkerCopyInst

theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT {T : Type _} : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT T = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT T := by
  unfold AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT
  try simp only [eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_call_once_app, eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_call_once_app1]
  try rfl
private theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT T coremarkerCopyInst = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeT T coremarkerCopyInst := congrFun ((@eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT T)) coremarkerCopyInst

theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT {T : Type _} : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT T = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT T := by
  unfold AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
  try simp only [eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut_app, eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_call_mut_app1, eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeT_app]
  try rfl
private theorem eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT T coremarkerCopyInst = @AspisV2Prover.transport.Variant.coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT T coremarkerCopyInst := congrFun ((@eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT T)) coremarkerCopyInst

theorem eq_transport_Variant_coefficients {T : Type _} : @AspisV2ProverPin8.transport.Variant.coefficients T = @AspisV2Prover.transport.Variant.coefficients T := by
  unfold AspisV2ProverPin8.transport.Variant.coefficients AspisV2Prover.transport.Variant.coefficients
  try simp only [eq_transport_Variant_coefficients_closure_Insts_CoreOpsFunctionFnMutTupleUsizeT_app]
  try rfl
private theorem eq_transport_Variant_coefficients_app {T : Type _} (coremarkerCopyInst : core.marker.Copy T) (self : transport.Variant) (rows : Array T 1024#usize) : @AspisV2ProverPin8.transport.Variant.coefficients T coremarkerCopyInst self rows = @AspisV2Prover.transport.Variant.coefficients T coremarkerCopyInst self rows := congrFun (congrFun (congrFun ((@eq_transport_Variant_coefficients T)) coremarkerCopyInst) self) rows
private theorem eq_transport_Variant_coefficients_app1 {T : Type _} (coremarkerCopyInst : core.marker.Copy T) : @AspisV2ProverPin8.transport.Variant.coefficients T coremarkerCopyInst = @AspisV2Prover.transport.Variant.coefficients T coremarkerCopyInst := congrFun (@eq_transport_Variant_coefficients T) coremarkerCopyInst

theorem eq_f5w24_prover_prove_f5w24_attempt_loop_body : AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt_loop.body = AspisV2Prover.f5w24_prover.prove_f5w24_attempt_loop.body := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt_loop.body AspisV2Prover.f5w24_prover.prove_f5w24_attempt_loop.body
  try simp only [eq_aspis_core_field_M31_Insts_CoreMarkerCopy, eq_aspis_statement_pool_v1_f5w24_trace_Trace24_base_column_array, eq_transport_Variant_coefficients_app, eq_transport_Variant_coefficients_app1]
  try rfl

theorem eq_f5w24_prover_prove_f5w24_attempt_loop : AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt_loop = AspisV2Prover.f5w24_prover.prove_f5w24_attempt_loop := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt_loop AspisV2Prover.f5w24_prover.prove_f5w24_attempt_loop
  try simp only [eq_f5w24_prover_prove_f5w24_attempt_loop_body]
  try rfl

theorem eq_f5w24_prover_prove_f5w24_with_ranks_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_prover_prove_f5w24_with_ranks_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_prover.prove_f5w24_with_ranks.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_prover_prove_f5w24_with_ranks_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_prover_prove_sumcheck_f5_loop0_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0.body = AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0.body AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_f5w24_prover_prove_sumcheck_f5_loop0_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0 = AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0 AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop0_loop0_loop0
  try simp only [eq_f5w24_prover_prove_sumcheck_f5_loop0_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_prove_sumcheck_f5_loop0_loop1_body : AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop1.body = AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop1.body AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_to_le_bytes]
  try rfl

theorem eq_f5w24_prover_prove_sumcheck_f5_loop0_loop1 : AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop1 = AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.prove_sumcheck_f5_loop0_loop1 AspisV2Prover.f5w24_prover.prove_sumcheck_f5_loop0_loop1
  try simp only [eq_f5w24_prover_prove_sumcheck_f5_loop0_loop1_body]
  try rfl

theorem eq_weights_PERM : AspisV2ProverPin8.weights.PERM = AspisV2Prover.weights.PERM := by
  unfold AspisV2ProverPin8.weights.PERM AspisV2Prover.weights.PERM
  rfl

theorem eq_f5w24_prover_round_poly_gf_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0_loop0.body = AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0_loop0.body AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul_f, eq_weights_PERM]
  try rfl

theorem eq_f5w24_prover_round_poly_gf_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0_loop0 = AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0_loop0 AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0_loop0
  try simp only [eq_f5w24_prover_round_poly_gf_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gf_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0.body = AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0.body AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0.body
  try simp only [eq_f5w24_prover_round_poly_gf_loop0_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_round_poly_gf_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0 = AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0_loop0 AspisV2Prover.f5w24_prover.round_poly_gf_loop0_loop0
  try simp only [eq_f5w24_prover_round_poly_gf_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gf_loop0_body : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0.body = AspisV2Prover.f5w24_prover.round_poly_gf_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0.body AspisV2Prover.f5w24_prover.round_poly_gf_loop0.body
  try simp only [eq_f5w24_prover_round_poly_gf_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_round_poly_gf_loop0 : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0 = AspisV2Prover.f5w24_prover.round_poly_gf_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop0 AspisV2Prover.f5w24_prover.round_poly_gf_loop0
  try simp only [eq_f5w24_prover_round_poly_gf_loop0_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gf_loop1_body : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop1.body = AspisV2Prover.f5w24_prover.round_poly_gf_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop1.body AspisV2Prover.f5w24_prover.round_poly_gf_loop1.body
  try simp only [eq_aspis_core_field_decic_Decic_mul_m31, eq_weights_QUARTER]
  try rfl

theorem eq_f5w24_prover_round_poly_gf_loop1 : AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop1 = AspisV2Prover.f5w24_prover.round_poly_gf_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf_loop1 AspisV2Prover.f5w24_prover.round_poly_gf_loop1
  try simp only [eq_f5w24_prover_round_poly_gf_loop1_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gf : AspisV2ProverPin8.f5w24_prover.round_poly_gf = AspisV2Prover.f5w24_prover.round_poly_gf := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gf AspisV2Prover.f5w24_prover.round_poly_gf
  try simp only [eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_prover_round_poly_gf_loop0, eq_f5w24_prover_round_poly_gf_loop1]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0_loop0.body = AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0_loop0.body AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul, eq_weights_PERM]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0_loop0 = AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0_loop0 AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0_loop0
  try simp only [eq_f5w24_prover_round_poly_gg_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop0_loop0_body : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0.body = AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0.body AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0.body
  try simp only [eq_f5w24_prover_round_poly_gg_loop0_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop0_loop0 : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0 = AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0_loop0 AspisV2Prover.f5w24_prover.round_poly_gg_loop0_loop0
  try simp only [eq_f5w24_prover_round_poly_gg_loop0_loop0_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop0_body : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0.body = AspisV2Prover.f5w24_prover.round_poly_gg_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0.body AspisV2Prover.f5w24_prover.round_poly_gg_loop0.body
  try simp only [eq_f5w24_prover_round_poly_gg_loop0_loop0]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop0 : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0 = AspisV2Prover.f5w24_prover.round_poly_gg_loop0 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop0 AspisV2Prover.f5w24_prover.round_poly_gg_loop0
  try simp only [eq_f5w24_prover_round_poly_gg_loop0_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop1_body : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop1.body = AspisV2Prover.f5w24_prover.round_poly_gg_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop1.body AspisV2Prover.f5w24_prover.round_poly_gg_loop1.body
  try simp only [eq_aspis_core_field_decic_Decic_mul_m31, eq_weights_QUARTER]
  try rfl

theorem eq_f5w24_prover_round_poly_gg_loop1 : AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop1 = AspisV2Prover.f5w24_prover.round_poly_gg_loop1 := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg_loop1 AspisV2Prover.f5w24_prover.round_poly_gg_loop1
  try simp only [eq_f5w24_prover_round_poly_gg_loop1_body]
  try rfl

theorem eq_f5w24_prover_round_poly_gg : AspisV2ProverPin8.f5w24_prover.round_poly_gg = AspisV2Prover.f5w24_prover.round_poly_gg := by
  unfold AspisV2ProverPin8.f5w24_prover.round_poly_gg AspisV2Prover.f5w24_prover.round_poly_gg
  try simp only [eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_prover_round_poly_gg_loop0, eq_f5w24_prover_round_poly_gg_loop1]
  try rfl

theorem eq_f5w24_rank_basis_m31_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.basis_m31_loop0_loop0.body = AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.basis_m31_loop0_loop0.body AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_f5w24_rank_basis_m31_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.basis_m31_loop0_loop0 = AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.basis_m31_loop0_loop0 AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0
  try simp only [eq_f5w24_rank_basis_m31_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_basis_m31_loop0_body : AspisV2ProverPin8.f5w24_rank.basis_m31_loop0.body = AspisV2Prover.f5w24_rank.basis_m31_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.basis_m31_loop0.body AspisV2Prover.f5w24_rank.basis_m31_loop0.body
  try simp only [eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub, eq_f5w24_rank_basis_m31_loop0_loop0]
  try rfl

theorem eq_f5w24_rank_basis_m31_loop0 : AspisV2ProverPin8.f5w24_rank.basis_m31_loop0 = AspisV2Prover.f5w24_rank.basis_m31_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.basis_m31_loop0 AspisV2Prover.f5w24_rank.basis_m31_loop0
  try simp only [eq_f5w24_rank_basis_m31_loop0_body]
  try rfl

theorem eq_f5w24_rank_basis_m31 : AspisV2ProverPin8.f5w24_rank.basis_m31 = AspisV2Prover.f5w24_rank.basis_m31 := by
  unfold AspisV2ProverPin8.f5w24_rank.basis_m31 AspisV2Prover.f5w24_rank.basis_m31
  try simp only [eq_aspis_core_field_M31_ONE, eq_f5w24_rank_basis_m31_loop0]
  try rfl

theorem eq_f5w24_rank_normalise_f5_loop_body : AspisV2ProverPin8.f5w24_rank.normalise_f5_loop.body = AspisV2Prover.f5w24_rank.normalise_f5_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.normalise_f5_loop.body AspisV2Prover.f5w24_rank.normalise_f5_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_rank_normalise_f5_loop : AspisV2ProverPin8.f5w24_rank.normalise_f5_loop = AspisV2Prover.f5w24_rank.normalise_f5_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.normalise_f5_loop AspisV2Prover.f5w24_rank.normalise_f5_loop
  try simp only [eq_f5w24_rank_normalise_f5_loop_body]
  try rfl

theorem eq_f5w24_rank_normalise_f5 : AspisV2ProverPin8.f5w24_rank.normalise_f5 = AspisV2Prover.f5w24_rank.normalise_f5 := by
  unfold AspisV2ProverPin8.f5w24_rank.normalise_f5 AspisV2Prover.f5w24_rank.normalise_f5
  try simp only [eq_f5w24_rank_normalise_f5_loop]
  try rfl

theorem eq_f5w24_rank_pivot_f5_loop0_body : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop0.body = AspisV2Prover.f5w24_rank.pivot_f5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop0.body AspisV2Prover.f5w24_rank.pivot_f5_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic_eq, eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_f5w24_rank_pivot_f5_loop0 : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop0 = AspisV2Prover.f5w24_rank.pivot_f5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop0 AspisV2Prover.f5w24_rank.pivot_f5_loop0
  try simp only [eq_f5w24_rank_pivot_f5_loop0_body]
  try rfl

theorem eq_f5w24_rank_pivot_f5_loop1_body : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop1.body = AspisV2Prover.f5w24_rank.pivot_f5_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop1.body AspisV2Prover.f5w24_rank.pivot_f5_loop1.body
  rfl

theorem eq_f5w24_rank_pivot_f5_loop1 : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop1 = AspisV2Prover.f5w24_rank.pivot_f5_loop1 := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop1 AspisV2Prover.f5w24_rank.pivot_f5_loop1
  try simp only [eq_f5w24_rank_pivot_f5_loop1_body]
  try rfl

theorem eq_f5w24_rank_subtract_f5_loop_body : AspisV2ProverPin8.f5w24_rank.subtract_f5_loop.body = AspisV2Prover.f5w24_rank.subtract_f5_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.subtract_f5_loop.body AspisV2Prover.f5w24_rank.subtract_f5_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_f5w24_rank_subtract_f5_loop : AspisV2ProverPin8.f5w24_rank.subtract_f5_loop = AspisV2Prover.f5w24_rank.subtract_f5_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.subtract_f5_loop AspisV2Prover.f5w24_rank.subtract_f5_loop
  try simp only [eq_f5w24_rank_subtract_f5_loop_body]
  try rfl

theorem eq_f5w24_rank_subtract_f5 : AspisV2ProverPin8.f5w24_rank.subtract_f5 = AspisV2Prover.f5w24_rank.subtract_f5 := by
  unfold AspisV2ProverPin8.f5w24_rank.subtract_f5 AspisV2Prover.f5w24_rank.subtract_f5
  try simp only [eq_f5w24_rank_subtract_f5_loop]
  try rfl

theorem eq_f5w24_rank_pivot_f5_loop2_body : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop2.body = AspisV2Prover.f5w24_rank.pivot_f5_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop2.body AspisV2Prover.f5w24_rank.pivot_f5_loop2.body
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_rank_subtract_f5]
  try rfl

theorem eq_f5w24_rank_pivot_f5_loop2 : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop2 = AspisV2Prover.f5w24_rank.pivot_f5_loop2 := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop2 AspisV2Prover.f5w24_rank.pivot_f5_loop2
  try simp only [eq_f5w24_rank_pivot_f5_loop2_body]
  try rfl

theorem eq_f5w24_rank_pivot_f5_loop3_body : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop3.body = AspisV2Prover.f5w24_rank.pivot_f5_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop3.body AspisV2Prover.f5w24_rank.pivot_f5_loop3.body
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_rank_subtract_f5]
  try rfl

theorem eq_f5w24_rank_pivot_f5_loop3 : AspisV2ProverPin8.f5w24_rank.pivot_f5_loop3 = AspisV2Prover.f5w24_rank.pivot_f5_loop3 := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5_loop3 AspisV2Prover.f5w24_rank.pivot_f5_loop3
  try simp only [eq_f5w24_rank_pivot_f5_loop3_body]
  try rfl

theorem eq_f5w24_rank_pivot_f5 : AspisV2ProverPin8.f5w24_rank.pivot_f5 = AspisV2Prover.f5w24_rank.pivot_f5 := by
  unfold AspisV2ProverPin8.f5w24_rank.pivot_f5 AspisV2Prover.f5w24_rank.pivot_f5
  try simp only [eq_aspis_core_field_quintic_Quintic_try_inv, eq_f5w24_rank_normalise_f5, eq_f5w24_rank_pivot_f5_loop0, eq_f5w24_rank_pivot_f5_loop1, eq_f5w24_rank_pivot_f5_loop2, eq_f5w24_rank_pivot_f5_loop3]
  try rfl

theorem eq_f5w24_rank_eliminate_groups_flat_f5_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body = AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0.body
  try simp only [eq_f5w24_rank_pivot_f5]
  try rfl

theorem eq_f5w24_rank_eliminate_groups_flat_f5_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0 = AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0 AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0_loop0
  try simp only [eq_f5w24_rank_eliminate_groups_flat_f5_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_eliminate_groups_flat_f5_loop0_body : AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0.body = AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0.body AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0.body
  try simp only [eq_f5w24_rank_eliminate_groups_flat_f5_loop0_loop0]
  try rfl

theorem eq_f5w24_rank_eliminate_groups_flat_f5_loop0 : AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0 = AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5_loop0 AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5_loop0
  try simp only [eq_f5w24_rank_eliminate_groups_flat_f5_loop0_body]
  try rfl

theorem eq_f5w24_rank_eliminate_groups_flat_f5 : AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5 = AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5 := by
  unfold AspisV2ProverPin8.f5w24_rank.eliminate_groups_flat_f5 AspisV2Prover.f5w24_rank.eliminate_groups_flat_f5
  try simp only [eq_f5w24_rank_eliminate_groups_flat_f5_loop0]
  try rfl

theorem eq_f5w24_rank_fold_f_to_g_dual_loop_body : AspisV2ProverPin8.f5w24_rank.fold_f_to_g_dual_loop.body = AspisV2Prover.f5w24_rank.fold_f_to_g_dual_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.fold_f_to_g_dual_loop.body AspisV2Prover.f5w24_rank.fold_f_to_g_dual_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_add_f, eq_aspis_core_field_decic_Decic_mul, eq_aspis_core_field_decic_Decic_mul_f, eq_aspis_core_field_decic_Decic_mul_m31, eq_weights_QUARTER]
  try rfl

theorem eq_f5w24_rank_fold_f_to_g_dual_loop : AspisV2ProverPin8.f5w24_rank.fold_f_to_g_dual_loop = AspisV2Prover.f5w24_rank.fold_f_to_g_dual_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.fold_f_to_g_dual_loop AspisV2Prover.f5w24_rank.fold_f_to_g_dual_loop
  try simp only [eq_f5w24_rank_fold_f_to_g_dual_loop_body]
  try rfl

theorem eq_f5w24_rank_fold_f_to_g_dual : AspisV2ProverPin8.f5w24_rank.fold_f_to_g_dual = AspisV2Prover.f5w24_rank.fold_f_to_g_dual := by
  unfold AspisV2ProverPin8.f5w24_rank.fold_f_to_g_dual AspisV2Prover.f5w24_rank.fold_f_to_g_dual
  try simp only [eq_f5w24_rank_fold_f_to_g_dual_loop]
  try rfl

theorem eq_f5w24_rank_fold_g_loop_body : AspisV2ProverPin8.f5w24_rank.fold_g_loop.body = AspisV2Prover.f5w24_rank.fold_g_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.fold_g_loop.body AspisV2Prover.f5w24_rank.fold_g_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_mul, eq_aspis_core_field_decic_Decic_mul_m31, eq_weights_QUARTER]
  try rfl

theorem eq_f5w24_rank_fold_g_loop : AspisV2ProverPin8.f5w24_rank.fold_g_loop = AspisV2Prover.f5w24_rank.fold_g_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.fold_g_loop AspisV2Prover.f5w24_rank.fold_g_loop
  try simp only [eq_f5w24_rank_fold_g_loop_body]
  try rfl

theorem eq_f5w24_rank_fold_g : AspisV2ProverPin8.f5w24_rank.fold_g = AspisV2Prover.f5w24_rank.fold_g := by
  unfold AspisV2ProverPin8.f5w24_rank.fold_g AspisV2Prover.f5w24_rank.fold_g
  try simp only [eq_f5w24_rank_fold_g_loop]
  try rfl

theorem eq_f5w24_rank_hiding_rank_f5 : AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 = AspisV2Prover.f5w24_rank.hiding_rank_f5 := by
  unfold AspisV2ProverPin8.f5w24_rank.hiding_rank_f5 AspisV2Prover.f5w24_rank.hiding_rank_f5
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic, eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_rank_normalise_m31_loop_body : AspisV2ProverPin8.f5w24_rank.normalise_m31_loop.body = AspisV2Prover.f5w24_rank.normalise_m31_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.normalise_m31_loop.body AspisV2Prover.f5w24_rank.normalise_m31_loop.body
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_f5w24_rank_normalise_m31_loop : AspisV2ProverPin8.f5w24_rank.normalise_m31_loop = AspisV2Prover.f5w24_rank.normalise_m31_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.normalise_m31_loop AspisV2Prover.f5w24_rank.normalise_m31_loop
  try simp only [eq_f5w24_rank_normalise_m31_loop_body]
  try rfl

theorem eq_f5w24_rank_normalise_m31 : AspisV2ProverPin8.f5w24_rank.normalise_m31 = AspisV2Prover.f5w24_rank.normalise_m31 := by
  unfold AspisV2ProverPin8.f5w24_rank.normalise_m31 AspisV2Prover.f5w24_rank.normalise_m31
  try simp only [eq_f5w24_rank_normalise_m31_loop]
  try rfl

theorem eq_f5w24_rank_subtract_m31_loop_body : AspisV2ProverPin8.f5w24_rank.subtract_m31_loop.body = AspisV2Prover.f5w24_rank.subtract_m31_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.subtract_m31_loop.body AspisV2Prover.f5w24_rank.subtract_m31_loop.body
  try simp only [eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_f5w24_rank_subtract_m31_loop : AspisV2ProverPin8.f5w24_rank.subtract_m31_loop = AspisV2Prover.f5w24_rank.subtract_m31_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.subtract_m31_loop AspisV2Prover.f5w24_rank.subtract_m31_loop
  try simp only [eq_f5w24_rank_subtract_m31_loop_body]
  try rfl

theorem eq_f5w24_rank_subtract_m31 : AspisV2ProverPin8.f5w24_rank.subtract_m31 = AspisV2Prover.f5w24_rank.subtract_m31 := by
  unfold AspisV2ProverPin8.f5w24_rank.subtract_m31 AspisV2Prover.f5w24_rank.subtract_m31
  try simp only [eq_f5w24_rank_subtract_m31_loop]
  try rfl

theorem eq_f5w24_rank_m31_insert_col_loop_body : AspisV2ProverPin8.f5w24_rank.m31_insert_col_loop.body = AspisV2Prover.f5w24_rank.m31_insert_col_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.m31_insert_col_loop.body AspisV2Prover.f5w24_rank.m31_insert_col_loop.body
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_try_inv, eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31_eq, eq_aspis_core_field_M31_Insts_CoreMarkerCopy, eq_aspis_core_field_M31_ZERO, eq_f5w24_rank_normalise_m31, eq_f5w24_rank_subtract_m31]
  try rfl

theorem eq_f5w24_rank_m31_insert_col_loop : AspisV2ProverPin8.f5w24_rank.m31_insert_col_loop = AspisV2Prover.f5w24_rank.m31_insert_col_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.m31_insert_col_loop AspisV2Prover.f5w24_rank.m31_insert_col_loop
  try simp only [eq_f5w24_rank_m31_insert_col_loop_body]
  try rfl

theorem eq_f5w24_rank_m31_insert_col : AspisV2ProverPin8.f5w24_rank.m31_insert_col = AspisV2Prover.f5w24_rank.m31_insert_col := by
  unfold AspisV2ProverPin8.f5w24_rank.m31_insert_col AspisV2Prover.f5w24_rank.m31_insert_col
  try simp only [eq_f5w24_rank_m31_insert_col_loop]
  try rfl

theorem eq_f5w24_rank_m31_rank_subset_loop_body {T0 : Type _} : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop.body T0 = @AspisV2Prover.f5w24_rank.m31_rank_subset_loop.body T0 := by
  unfold AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop.body AspisV2Prover.f5w24_rank.m31_rank_subset_loop.body
  try simp only [eq_aspis_core_field_M31_Insts_CoreMarkerCopy, eq_f5w24_rank_m31_insert_col]
  try rfl
private theorem eq_f5w24_rank_m31_rank_subset_loop_body_app {T0 : Type _} (coreopsfunctionFnT0TupleUsizeBoolInst : core.ops.function.Fn T0 Std.Usize Bool) (balanced : Slice (alloc.vec.Vec aspis_core.field.M31)) (n_obs : Std.Usize) (pred : T0) (iter : core.ops.range.Range Std.Usize) (basis : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31)) (used : alloc.vec.Vec Bool) (rank : Std.Usize) (col : alloc.vec.Vec aspis_core.field.M31) : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop.body T0 coreopsfunctionFnT0TupleUsizeBoolInst balanced n_obs pred iter basis used rank col = @AspisV2Prover.f5w24_rank.m31_rank_subset_loop.body T0 coreopsfunctionFnT0TupleUsizeBoolInst balanced n_obs pred iter basis used rank col := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_rank_m31_rank_subset_loop_body T0)) coreopsfunctionFnT0TupleUsizeBoolInst) balanced) n_obs) pred) iter) basis) used) rank) col
private theorem eq_f5w24_rank_m31_rank_subset_loop_body_app1 {T0 : Type _} (coreopsfunctionFnT0TupleUsizeBoolInst : core.ops.function.Fn T0 Std.Usize Bool) : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop.body T0 coreopsfunctionFnT0TupleUsizeBoolInst = @AspisV2Prover.f5w24_rank.m31_rank_subset_loop.body T0 coreopsfunctionFnT0TupleUsizeBoolInst := congrFun (@eq_f5w24_rank_m31_rank_subset_loop_body T0) coreopsfunctionFnT0TupleUsizeBoolInst

theorem eq_f5w24_rank_m31_rank_subset_loop {T0 : Type _} : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop T0 = @AspisV2Prover.f5w24_rank.m31_rank_subset_loop T0 := by
  unfold AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop AspisV2Prover.f5w24_rank.m31_rank_subset_loop
  try simp only [eq_f5w24_rank_m31_rank_subset_loop_body_app, eq_f5w24_rank_m31_rank_subset_loop_body_app1]
  try rfl
private theorem eq_f5w24_rank_m31_rank_subset_loop_app {T0 : Type _} (coreopsfunctionFnT0TupleUsizeBoolInst : core.ops.function.Fn T0 Std.Usize Bool) (iter : core.ops.range.Range Std.Usize) (balanced : Slice (alloc.vec.Vec aspis_core.field.M31)) (n_obs : Std.Usize) (pred : T0) (basis : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31)) (used : alloc.vec.Vec Bool) (rank : Std.Usize) (col : alloc.vec.Vec aspis_core.field.M31) : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop T0 coreopsfunctionFnT0TupleUsizeBoolInst iter balanced n_obs pred basis used rank col = @AspisV2Prover.f5w24_rank.m31_rank_subset_loop T0 coreopsfunctionFnT0TupleUsizeBoolInst iter balanced n_obs pred basis used rank col := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_rank_m31_rank_subset_loop T0)) coreopsfunctionFnT0TupleUsizeBoolInst) iter) balanced) n_obs) pred) basis) used) rank) col
private theorem eq_f5w24_rank_m31_rank_subset_loop_app1 {T0 : Type _} (coreopsfunctionFnT0TupleUsizeBoolInst : core.ops.function.Fn T0 Std.Usize Bool) : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset_loop T0 coreopsfunctionFnT0TupleUsizeBoolInst = @AspisV2Prover.f5w24_rank.m31_rank_subset_loop T0 coreopsfunctionFnT0TupleUsizeBoolInst := congrFun (@eq_f5w24_rank_m31_rank_subset_loop T0) coreopsfunctionFnT0TupleUsizeBoolInst

theorem eq_f5w24_rank_m31_rank_subset {T0 : Type _} : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset T0 = @AspisV2Prover.f5w24_rank.m31_rank_subset T0 := by
  unfold AspisV2ProverPin8.f5w24_rank.m31_rank_subset AspisV2Prover.f5w24_rank.m31_rank_subset
  try simp only [eq_aspis_core_field_M31_Insts_CoreCloneClone, eq_aspis_core_field_M31_ZERO, eq_f5w24_rank_m31_rank_subset_loop_app, eq_f5w24_rank_m31_rank_subset_loop_app1]
  try rfl
private theorem eq_f5w24_rank_m31_rank_subset_app {T0 : Type _} (coreopsfunctionFnT0TupleUsizeBoolInst : core.ops.function.Fn T0 Std.Usize Bool) (balanced : Slice (alloc.vec.Vec aspis_core.field.M31)) (n_obs : Std.Usize) (pred : T0) : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset T0 coreopsfunctionFnT0TupleUsizeBoolInst balanced n_obs pred = @AspisV2Prover.f5w24_rank.m31_rank_subset T0 coreopsfunctionFnT0TupleUsizeBoolInst balanced n_obs pred := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_rank_m31_rank_subset T0)) coreopsfunctionFnT0TupleUsizeBoolInst) balanced) n_obs) pred
private theorem eq_f5w24_rank_m31_rank_subset_app1 {T0 : Type _} (coreopsfunctionFnT0TupleUsizeBoolInst : core.ops.function.Fn T0 Std.Usize Bool) : @AspisV2ProverPin8.f5w24_rank.m31_rank_subset T0 coreopsfunctionFnT0TupleUsizeBoolInst = @AspisV2Prover.f5w24_rank.m31_rank_subset T0 coreopsfunctionFnT0TupleUsizeBoolInst := congrFun (@eq_f5w24_rank_m31_rank_subset T0) coreopsfunctionFnT0TupleUsizeBoolInst

theorem eq_f5w24_rank_ranks_joint_g_NCOLS : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.NCOLS = AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.NCOLS AspisV2Prover.f5w24_rank.ranks_joint_g.NCOLS
  rfl

theorem eq_f5w24_rank_ranks_joint_g_ROWS : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.ROWS = AspisV2Prover.f5w24_rank.ranks_joint_g.ROWS := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.ROWS AspisV2Prover.f5w24_rank.ranks_joint_g.ROWS
  try simp only [eq_f5w24_format_QUERIES]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_push_batch_f_loop_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_f_loop.body = AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_f_loop.body AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_mul_f, eq_aspis_core_field_quintic_Quintic_Insts_CoreCmpPartialEqQuintic, eq_aspis_core_field_quintic_Quintic_ZERO]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_push_batch_f_loop : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_f_loop = AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_f_loop AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f_loop
  try simp only [eq_f5w24_rank_ranks_joint_g_push_batch_f_loop_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_push_batch_f : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_f = AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_f AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_f
  try simp only [eq_f5w24_rank_ranks_joint_g_NCOLS, eq_f5w24_rank_ranks_joint_g_push_batch_f_loop]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_push_batch_g_loop_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_g_loop.body = AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g_loop.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_g_loop.body AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCmpPartialEqDecic, eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_field_decic_Decic_mul]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_push_batch_g_loop : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_g_loop = AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g_loop := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_g_loop AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g_loop
  try simp only [eq_f5w24_rank_ranks_joint_g_push_batch_g_loop_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_push_batch_g : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_g = AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_batch_g AspisV2Prover.f5w24_rank.ranks_joint_g.push_batch_g
  try simp only [eq_f5w24_rank_ranks_joint_g_NCOLS, eq_f5w24_rank_ranks_joint_g_push_batch_g_loop]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_push_indiv : AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_indiv = AspisV2Prover.f5w24_rank.ranks_joint_g.push_indiv := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g.push_indiv AspisV2Prover.f5w24_rank.ranks_joint_g.push_indiv
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, eq_f5w24_rank_ranks_joint_g_NCOLS]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop1_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop1.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop1.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop1.body
  try simp only [eq_f5w24_rank_selected]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop1 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop1 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop1 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop1 AspisV2Prover.f5w24_rank.ranks_joint_g_loop1
  try simp only [eq_f5w24_rank_ranks_joint_g_loop1_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop3_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_from_m31]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop3_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop3_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop3_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_rank_ranks_joint_g_push_indiv, eq_f5w24_rank_ranks_joint_g_loop3_loop0_loop0]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop3_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop3_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop3_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop3_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop3.body
  try simp only [eq_aspis_core_r0_Error_Insts_CoreFmtDebug, eq_aspis_core_r0_domain_FibreIndex_new, eq_f5w24_rank_basis_m31, eq_f5w24_rank_ranks_joint_g_loop3_loop0, eq_fast_domain_line_node]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop3 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop3 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop3 AspisV2Prover.f5w24_rank.ranks_joint_g_loop3
  try simp only [eq_f5w24_rank_ranks_joint_g_loop3_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop4_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_mul]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop4_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop4_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop4_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop4_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop4.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop4.body
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone, eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_rank_ranks_joint_g_push_batch_g, eq_f5w24_rank_ranks_joint_g_loop4_loop0]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop4 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop4 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop4 AspisV2Prover.f5w24_rank.ranks_joint_g_loop4
  try simp only [eq_f5w24_rank_ranks_joint_g_loop4_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_mul_m31]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body
  try simp only [eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0_loop0]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone, eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_rank_ranks_joint_g_push_batch_g, eq_f5w24_rank_ranks_joint_g_loop5_loop0_loop0]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop5_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop5.body
  try simp only [eq_aspis_core_r0_Error_Insts_CoreFmtDebug, eq_aspis_core_r0_domain_FibreIndex_new, eq_f5w24_rank_basis_m31, eq_f5w24_rank_ranks_joint_g_loop5_loop0, eq_fast_domain_line_node]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop5 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop5 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5 AspisV2Prover.f5w24_rank.ranks_joint_g_loop5
  try simp only [eq_f5w24_rank_ranks_joint_g_loop5_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0.body
  try simp only [eq_weights_PERM]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop6_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0.body
  try simp only [eq_f5w24_rank_ranks_joint_g_loop6_loop0_loop0]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop6_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop1_loop0_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0.body
  try simp only [eq_aspis_core_field_decic_Decic_mul, eq_weights_PERM]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop1_loop0 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1_loop0 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1_loop0 AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1_loop0
  try simp only [eq_f5w24_rank_ranks_joint_g_loop6_loop1_loop0_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop1_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1.body
  try simp only [eq_f5w24_rank_ranks_joint_g_loop6_loop1_loop0]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_loop1 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6_loop1 AspisV2Prover.f5w24_rank.ranks_joint_g_loop6_loop1
  try simp only [eq_f5w24_rank_ranks_joint_g_loop6_loop1_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop6.body
  try simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone, eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_field_quintic_Quintic_Insts_CoreCloneClone, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_rank_ranks_joint_g_push_batch_f, eq_f5w24_rank_ranks_joint_g_push_batch_g, eq_f5w24_rank_ranks_joint_g_loop6_loop0, eq_f5w24_rank_ranks_joint_g_loop6_loop1]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop6 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop6 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop6 AspisV2Prover.f5w24_rank.ranks_joint_g_loop6
  try simp only [eq_f5w24_rank_ranks_joint_g_loop6_body]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop7_body : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop7.body = AspisV2Prover.f5w24_rank.ranks_joint_g_loop7.body := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop7.body AspisV2Prover.f5w24_rank.ranks_joint_g_loop7.body
  try simp only [eq_f5w24_rank_selected]
  try rfl

theorem eq_f5w24_rank_ranks_joint_g_loop7 : AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop7 = AspisV2Prover.f5w24_rank.ranks_joint_g_loop7 := by
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop7 AspisV2Prover.f5w24_rank.ranks_joint_g_loop7
  try simp only [eq_f5w24_rank_ranks_joint_g_loop7_body]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM314_call_mut : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut = AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314.call_mut
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField, eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_ZERO, eq_aspis_core_r0_fold_phi_inverse_app, eq_aspis_core_r0_fold_phi_inverse_app1]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM314_call_once : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314.call_once = AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314.call_once := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314.call_once AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314.call_once
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM314_call_mut]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM314 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314 = AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314 AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayM314
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM314_call_once]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM314 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314 = AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314 AspisV2Prover.f5w24_rank.trace_guard_w24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayM314
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM314_call_mut, eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeArrayM314]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnTupleUsizeBool_call : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call
  try simp only [eq_aspis_statement_pool_v1_f5w24_trace_is_free_base_cell_24]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnTupleUsizeBool_call]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeBool_call_once : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeBool : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeBool_call_once]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeBool : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBool
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut, eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnOnceTupleUsizeBool]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnTupleUsizeBool : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool AspisV2Prover.f5w24_rank.trace_guard_w24.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeBool, eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnTupleUsizeBool_call]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnTupleUsizeBool_call : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool.call = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool.call := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool.call AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool.call
  rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnTupleUsizeBool_call]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeBool_call_once : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeBool : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeBool_call_once]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeBool : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBool
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeBool_call_mut, eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnOnceTupleUsizeBool]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnTupleUsizeBool : AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool = AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool AspisV2Prover.f5w24_rank.trace_guard_w24.closure_2.Insts.CoreOpsFunctionFnTupleUsizeBool
  try simp only [eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeBool, eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnTupleUsizeBool_call]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body = AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0.body
  rfl

theorem eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0_loop0 = AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop0_loop0_loop0 AspisV2Prover.f5w24_rank.trace_guard_w24_loop0_loop0_loop0
  try simp only [eq_f5w24_rank_trace_guard_w24_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0.body
  try simp only [eq_aspis_core_field_M31_mul]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0 = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0 AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0_loop0
  try simp only [eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0_body : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0.body
  try simp only [eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0_loop0, eq_transport_Variant_row]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0 = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0_loop0 AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0_loop0
  try simp only [eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0_body]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1_loop0_body : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0.body = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0.body AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0.body
  try simp only [eq_f5w24_rank_trace_guard_w24_loop1_loop0_loop0]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1_loop0 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0 = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1_loop0 AspisV2Prover.f5w24_rank.trace_guard_w24_loop1_loop0
  try simp only [eq_f5w24_rank_trace_guard_w24_loop1_loop0_body]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1_body : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1.body = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1.body AspisV2Prover.f5w24_rank.trace_guard_w24_loop1.body
  try simp only [eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField, eq_aspis_core_r0_domain_FibreIndex_new, eq_aspis_core_r0_domain_fibre_point_app, eq_aspis_core_r0_domain_fibre_point_app1, eq_f5w24_rank_basis_m31, eq_f5w24_rank_trace_guard_w24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeArrayM314, eq_f5w24_rank_trace_guard_w24_loop1_loop0, eq_fast_domain_line_node]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop1 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1 = AspisV2Prover.f5w24_rank.trace_guard_w24_loop1 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop1 AspisV2Prover.f5w24_rank.trace_guard_w24_loop1
  try simp only [eq_f5w24_rank_trace_guard_w24_loop1_body]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop2_loop0_body : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2_loop0.body = AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2_loop0.body AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0.body
  try simp only [eq_aspis_core_field_M31_sub]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop2_loop0 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2_loop0 = AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop2_loop0 AspisV2Prover.f5w24_rank.trace_guard_w24_loop2_loop0
  try simp only [eq_f5w24_rank_trace_guard_w24_loop2_loop0_body]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop3_body : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop3.body = AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop3.body AspisV2Prover.f5w24_rank.trace_guard_w24_loop3.body
  try simp only [eq_f5w24_rank_m31_rank_subset_app, eq_f5w24_rank_m31_rank_subset_app1, eq_f5w24_rank_trace_guard_w24_closure_1_Insts_CoreOpsFunctionFnTupleUsizeBool, eq_f5w24_rank_trace_guard_w24_closure_2_Insts_CoreOpsFunctionFnTupleUsizeBool]
  try rfl

theorem eq_f5w24_rank_trace_guard_w24_loop3 : AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop3 = AspisV2Prover.f5w24_rank.trace_guard_w24_loop3 := by
  unfold AspisV2ProverPin8.f5w24_rank.trace_guard_w24_loop3 AspisV2Prover.f5w24_rank.trace_guard_w24_loop3
  try simp only [eq_f5w24_rank_trace_guard_w24_loop3_body]
  try rfl

theorem eq_f5w24_verify_OOD_MAX_ATTEMPTS : AspisV2ProverPin8.f5w24_verify.OOD_MAX_ATTEMPTS = AspisV2Prover.f5w24_verify.OOD_MAX_ATTEMPTS := by
  unfold AspisV2ProverPin8.f5w24_verify.OOD_MAX_ATTEMPTS AspisV2Prover.f5w24_verify.OOD_MAX_ATTEMPTS
  rfl

theorem eq_f5w24_verify_TranscriptF5_new {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.new H = @AspisV2Prover.f5w24_verify.TranscriptF5.new H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.new AspisV2Prover.f5w24_verify.TranscriptF5.new
  try simp only [eq_transport_Variant_tag]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_new_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (semantic_state : Array Std.U8 32#usize) (variant : transport.Variant) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.new H aspis_coredigestDigest32Inst hash semantic_state variant = @AspisV2Prover.f5w24_verify.TranscriptF5.new H aspis_coredigestDigest32Inst hash semantic_state variant := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_new H)) aspis_coredigestDigest32Inst) hash) semantic_state) variant
private theorem eq_f5w24_verify_TranscriptF5_new_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.new H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.new H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_new H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0_body : AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body = AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0.body
  rfl

theorem eq_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0 : AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0 = AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0 AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0_loop0
  try simp only [eq_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0_body]
  try rfl

theorem eq_f5w24_verify_TranscriptF5_queries_loop0_loop0_body : AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0.body = AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0.body AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0.body
  try simp only [eq_f5w24_format_QUERIES, eq_f5w24_format_TREE_LEVELS, eq_f5w24_verify_TranscriptF5_queries_loop0_loop0_loop0]
  try rfl

theorem eq_f5w24_verify_TranscriptF5_queries_loop0_loop0 : AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0 = AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0_loop0 AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0_loop0
  try simp only [eq_f5w24_verify_TranscriptF5_queries_loop0_loop0_body]
  try rfl

theorem eq_f5w24_verify_TranscriptF5_queries_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0.body H = @AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0.body AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0.body
  try simp only [eq_f5w24_verify_TranscriptF5_queries_loop0_loop0]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_queries_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (t : H) (accepted : Array Std.U32 21#usize) (accepted_len : Std.Usize) (draws : Std.Usize) (buf : Array Std.U8 33#usize) (block : Array Std.U8 32#usize) (state : Array Std.U8 32#usize) (iter : Std.Usize) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0.body H aspis_coredigestDigest32Inst t accepted accepted_len draws buf block state iter = @AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0.body H aspis_coredigestDigest32Inst t accepted accepted_len draws buf block state iter := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_queries_loop0_body H)) aspis_coredigestDigest32Inst) t) accepted) accepted_len) draws) buf) block) state) iter
private theorem eq_f5w24_verify_TranscriptF5_queries_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_queries_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_queries_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0 H = @AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0 AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0
  try simp only [eq_f5w24_verify_TranscriptF5_queries_loop0_body_app, eq_f5w24_verify_TranscriptF5_queries_loop0_body_app1]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_queries_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (t : H) (accepted : Array Std.U32 21#usize) (accepted_len : Std.Usize) (draws : Std.Usize) (buf : Array Std.U8 33#usize) (block : Array Std.U8 32#usize) (state : Array Std.U8 32#usize) (iter : Std.Usize) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0 H aspis_coredigestDigest32Inst t accepted accepted_len draws buf block state iter = @AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0 H aspis_coredigestDigest32Inst t accepted accepted_len draws buf block state iter := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_queries_loop0 H)) aspis_coredigestDigest32Inst) t) accepted) accepted_len) draws) buf) block) state) iter
private theorem eq_f5w24_verify_TranscriptF5_queries_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.queries_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_queries_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_queries {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries H = @AspisV2Prover.f5w24_verify.TranscriptF5.queries H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries AspisV2Prover.f5w24_verify.TranscriptF5.queries
  try simp only [eq_f5w24_format_QUERIES, eq_f5w24_verify_TranscriptF5_absorb_app, eq_f5w24_verify_TranscriptF5_absorb_app1, eq_f5w24_verify_TranscriptF5_queries_loop0_app, eq_f5w24_verify_TranscriptF5_queries_loop0_app1]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_queries_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : f5w24_verify.TranscriptF5 H) (row : Std.U8) (payload : Slice Std.U8) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries H aspis_coredigestDigest32Inst self row payload = @AspisV2Prover.f5w24_verify.TranscriptF5.queries H aspis_coredigestDigest32Inst self row payload := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_queries H)) aspis_coredigestDigest32Inst) self) row) payload
private theorem eq_f5w24_verify_TranscriptF5_queries_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.queries H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.queries H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_queries H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_resume {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.resume H = @AspisV2Prover.f5w24_verify.TranscriptF5.resume H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.resume AspisV2Prover.f5w24_verify.TranscriptF5.resume
  rfl
private theorem eq_f5w24_verify_TranscriptF5_resume_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (state : Array Std.U8 32#usize) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.resume H aspis_coredigestDigest32Inst hash state = @AspisV2Prover.f5w24_verify.TranscriptF5.resume H aspis_coredigestDigest32Inst hash state := congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_resume H)) aspis_coredigestDigest32Inst) hash) state
private theorem eq_f5w24_verify_TranscriptF5_resume_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.resume H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.resume H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_resume H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_body {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop.body AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop.body
  try simp only [eq_aspis_core_field_decic_ordinary_sample_g, eq_f5w24_format_COLS]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (t : H) (buf : Array Std.U8 35#usize) (b0 : Array Std.U8 32#usize) (b1 : Array Std.U8 32#usize) (out : Array aspis_core.field.decic.Decic 30#usize) (j : Std.Usize) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H aspis_coredigestDigest32Inst t buf b0 b1 out j = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H aspis_coredigestDigest32Inst t buf b0 b1 out j := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_body H)) aspis_coredigestDigest32Inst) t) buf) b0) b1) out) j
private theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_loop {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop H = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop
  try simp only [eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_body_app, eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_body_app1]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (t : H) (buf : Array Std.U8 35#usize) (b0 : Array Std.U8 32#usize) (b1 : Array Std.U8 32#usize) (out : Array aspis_core.field.decic.Decic 30#usize) (j : Std.Usize) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop H aspis_coredigestDigest32Inst t buf b0 b1 out j = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop H aspis_coredigestDigest32Inst t buf b0 b1 out j := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_sample_affine_g_loop H)) aspis_coredigestDigest32Inst) t) buf) b0) b1) out) j
private theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g_loop H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g_loop H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_sample_affine_g_loop H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_sample_affine_g {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g H = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g
  try simp only [eq_aspis_core_field_decic_Decic_ONE, eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_verify_TranscriptF5_absorb_app, eq_f5w24_verify_TranscriptF5_absorb_app1, eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_app, eq_f5w24_verify_TranscriptF5_sample_affine_g_loop_app1]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : f5w24_verify.TranscriptF5 H) (row : Std.U8) (payload : Slice Std.U8) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g H aspis_coredigestDigest32Inst self row payload = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g H aspis_coredigestDigest32Inst self row payload := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_sample_affine_g H)) aspis_coredigestDigest32Inst) self) row) payload
private theorem eq_f5w24_verify_TranscriptF5_sample_affine_g_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.sample_affine_g H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.sample_affine_g H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_sample_affine_g H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_TranscriptF5_scalar_g {H : Type _} : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_g H = @AspisV2Prover.f5w24_verify.TranscriptF5.scalar_g H := by
  unfold AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_g AspisV2Prover.f5w24_verify.TranscriptF5.scalar_g
  try simp only [eq_aspis_core_field_decic_gamma_sample_g, eq_aspis_core_field_decic_ordinary_sample_g, eq_f5w24_verify_TranscriptF5_absorb_app, eq_f5w24_verify_TranscriptF5_absorb_app1]
  try rfl
private theorem eq_f5w24_verify_TranscriptF5_scalar_g_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (self : f5w24_verify.TranscriptF5 H) (row : Std.U8) (payload : Slice Std.U8) (nonzero : Bool) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_g H aspis_coredigestDigest32Inst self row payload nonzero = @AspisV2Prover.f5w24_verify.TranscriptF5.scalar_g H aspis_coredigestDigest32Inst self row payload nonzero := congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_TranscriptF5_scalar_g H)) aspis_coredigestDigest32Inst) self) row) payload) nonzero
private theorem eq_f5w24_verify_TranscriptF5_scalar_g_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.TranscriptF5.scalar_g H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.TranscriptF5.scalar_g H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_TranscriptF5_scalar_g H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop0_body : AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body = AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add, eq_f5w24_format_COLS, eq_f5w24_weights_field_f]
  try rfl

theorem eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop0 : AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 = AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 := by
  unfold AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop0
  try simp only [eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop0_body]
  try rfl

theorem eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop1_body : AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body = AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_f5w24_format_COLS]
  try rfl

theorem eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop1 : AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 = AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 := by
  unfold AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop1
  try simp only [eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop1_body]
  try rfl

theorem eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop2_body : AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body = AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body
  try simp only [eq_aspis_core_field_quintic_DenseDot_push, eq_f5w24_format_COLS]
  try rfl

theorem eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop2 : AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 = AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 := by
  unfold AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted_loop2
  try simp only [eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop2_body]
  try rfl

theorem eq_f5w24_verify_batch_parts_and_horner_g_commuted : AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted = AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted := by
  unfold AspisV2ProverPin8.f5w24_verify.batch_parts_and_horner_g_commuted AspisV2Prover.f5w24_verify.batch_parts_and_horner_g_commuted
  try simp only [eq_aspis_core_field_decic_Decic_mul_f_add, eq_aspis_core_field_decic_Decic_new, eq_aspis_core_field_quintic_DenseDot_finish, eq_aspis_core_field_quintic_DenseDot_new, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_add, eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop0, eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop1, eq_f5w24_verify_batch_parts_and_horner_g_commuted_loop2]
  try rfl

theorem eq_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_verify.decode_f_slice.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_verify_decode_f_slice_loop_body : AspisV2ProverPin8.f5w24_verify.decode_f_slice_loop.body = AspisV2Prover.f5w24_verify.decode_f_slice_loop.body := by
  unfold AspisV2ProverPin8.f5w24_verify.decode_f_slice_loop.body AspisV2Prover.f5w24_verify.decode_f_slice_loop.body
  rfl

theorem eq_f5w24_verify_decode_f_slice_loop : AspisV2ProverPin8.f5w24_verify.decode_f_slice_loop = AspisV2Prover.f5w24_verify.decode_f_slice_loop := by
  unfold AspisV2ProverPin8.f5w24_verify.decode_f_slice_loop AspisV2Prover.f5w24_verify.decode_f_slice_loop
  try simp only [eq_f5w24_verify_decode_f_slice_loop_body]
  try rfl

theorem eq_f5w24_verify_decode_f_slice : AspisV2ProverPin8.f5w24_verify.decode_f_slice = AspisV2Prover.f5w24_verify.decode_f_slice := by
  unfold AspisV2ProverPin8.f5w24_verify.decode_f_slice AspisV2Prover.f5w24_verify.decode_f_slice
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_r0_heap_filled_app, eq_aspis_core_r0_heap_filled_app1, eq_f5w24_format_F_BYTES, eq_f5w24_verify_decode_f_slice_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_verify_decode_f_slice_loop]
  try rfl

theorem eq_f5w24_verify_wide_round_f5_loop0_body : AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop0.body = AspisV2Prover.f5w24_verify.wide_round_f5_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop0.body AspisV2Prover.f5w24_verify.wide_round_f5_loop0.body
  try simp only [eq_f5w24_weights_field_f]
  try rfl

theorem eq_f5w24_verify_wide_round_f5_loop0 : AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop0 = AspisV2Prover.f5w24_verify.wide_round_f5_loop0 := by
  unfold AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop0 AspisV2Prover.f5w24_verify.wide_round_f5_loop0
  try simp only [eq_f5w24_verify_wide_round_f5_loop0_body]
  try rfl

theorem eq_f5w24_verify_wide_round_f5_loop1_body : AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop1.body = AspisV2Prover.f5w24_verify.wide_round_f5_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop1.body AspisV2Prover.f5w24_verify.wide_round_f5_loop1.body
  try simp only [eq_aspis_core_field_quintic_P_U32]
  try rfl

theorem eq_f5w24_verify_wide_round_f5_loop1 : AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop1 = AspisV2Prover.f5w24_verify.wide_round_f5_loop1 := by
  unfold AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop1 AspisV2Prover.f5w24_verify.wide_round_f5_loop1
  try simp only [eq_f5w24_verify_wide_round_f5_loop1_body]
  try rfl

theorem eq_f5w24_verify_wide_round_f5_loop2_body : AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop2.body = AspisV2Prover.f5w24_verify.wide_round_f5_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop2.body AspisV2Prover.f5w24_verify.wide_round_f5_loop2.body
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add]
  try rfl

theorem eq_f5w24_verify_wide_round_f5_loop2 : AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop2 = AspisV2Prover.f5w24_verify.wide_round_f5_loop2 := by
  unfold AspisV2ProverPin8.f5w24_verify.wide_round_f5_loop2 AspisV2Prover.f5w24_verify.wide_round_f5_loop2
  try simp only [eq_f5w24_verify_wide_round_f5_loop2_body]
  try rfl

theorem eq_f5w24_verify_wide_round_f5 : AspisV2ProverPin8.f5w24_verify.wide_round_f5 = AspisV2Prover.f5w24_verify.wide_round_f5 := by
  unfold AspisV2ProverPin8.f5w24_verify.wide_round_f5 AspisV2Prover.f5w24_verify.wide_round_f5
  try simp only [eq_aspis_core_field_quintic_Prepared_mul_add, eq_aspis_core_field_quintic_Prepared_new, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_red_u64, eq_f5w24_format_F_BYTES, eq_f5w24_verify_wide_round_f5_loop0, eq_f5w24_verify_wide_round_f5_loop1, eq_f5w24_verify_wide_round_f5_loop2, eq_f5w24_weights_field_f]
  try rfl

theorem eq_f5w24_verify_read_row {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_row H = @AspisV2Prover.f5w24_verify.read_row H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_row AspisV2Prover.f5w24_verify.read_row
  try simp only [eq_aspis_core_field_quintic_Quintic_from_le_bytes, eq_aspis_core_field_quintic_ordinary_sample_f, eq_f5w24_format_F_BYTES, eq_f5w24_format_parse_record_f5, eq_f5w24_format_row_shape_f5, eq_f5w24_verify_wide_round_f5]
  try rfl
private theorem eq_f5w24_verify_read_row_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (row : Std.U8) (sem_prefix : Slice Std.U8) («at» : Std.Usize) (hash : H) (state : Array Std.U8 32#usize) (running : aspis_core.field.quintic.Quintic) : @AspisV2ProverPin8.f5w24_verify.read_row H aspis_coredigestDigest32Inst row sem_prefix «at» hash state running = @AspisV2Prover.f5w24_verify.read_row H aspis_coredigestDigest32Inst row sem_prefix «at» hash state running := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_read_row H)) aspis_coredigestDigest32Inst) row) sem_prefix) «at») hash) state) running
private theorem eq_f5w24_verify_read_row_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_row H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_row H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_read_row H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_rows_loop_body {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_rows_loop.body H = @AspisV2Prover.f5w24_verify.read_rows_loop.body H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_rows_loop.body AspisV2Prover.f5w24_verify.read_rows_loop.body
  try simp only [eq_f5w24_verify_read_row_app, eq_f5w24_verify_read_row_app1]
  try rfl
private theorem eq_f5w24_verify_read_rows_loop_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (sem_prefix : Slice Std.U8) (hash : H) (iter : core.ops.range.Range Std.U8) (state : Array Std.U8 32#usize) (wide : Array aspis_core.field.quintic.Quintic 17#usize) (alpha : Array aspis_core.field.quintic.Quintic 10#usize) (running : aspis_core.field.quintic.Quintic) («at» : Std.Usize) : @AspisV2ProverPin8.f5w24_verify.read_rows_loop.body H aspis_coredigestDigest32Inst sem_prefix hash iter state wide alpha running «at» = @AspisV2Prover.f5w24_verify.read_rows_loop.body H aspis_coredigestDigest32Inst sem_prefix hash iter state wide alpha running «at» := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_read_rows_loop_body H)) aspis_coredigestDigest32Inst) sem_prefix) hash) iter) state) wide) alpha) running) «at»
private theorem eq_f5w24_verify_read_rows_loop_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_rows_loop.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_rows_loop.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_read_rows_loop_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_rows_loop {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_rows_loop H = @AspisV2Prover.f5w24_verify.read_rows_loop H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_rows_loop AspisV2Prover.f5w24_verify.read_rows_loop
  try simp only [eq_f5w24_verify_read_rows_loop_body_app, eq_f5w24_verify_read_rows_loop_body_app1]
  try rfl
private theorem eq_f5w24_verify_read_rows_loop_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (iter : core.ops.range.Range Std.U8) (sem_prefix : Slice Std.U8) (hash : H) (state : Array Std.U8 32#usize) (wide : Array aspis_core.field.quintic.Quintic 17#usize) (alpha : Array aspis_core.field.quintic.Quintic 10#usize) (running : aspis_core.field.quintic.Quintic) («at» : Std.Usize) : @AspisV2ProverPin8.f5w24_verify.read_rows_loop H aspis_coredigestDigest32Inst iter sem_prefix hash state wide alpha running «at» = @AspisV2Prover.f5w24_verify.read_rows_loop H aspis_coredigestDigest32Inst iter sem_prefix hash state wide alpha running «at» := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_read_rows_loop H)) aspis_coredigestDigest32Inst) iter) sem_prefix) hash) state) wide) alpha) running) «at»
private theorem eq_f5w24_verify_read_rows_loop_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_rows_loop H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_rows_loop H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_read_rows_loop H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_rows {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_rows H = @AspisV2Prover.f5w24_verify.read_rows H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_rows AspisV2Prover.f5w24_verify.read_rows
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_verify_read_rows_loop_app, eq_f5w24_verify_read_rows_loop_app1]
  try rfl
private theorem eq_f5w24_verify_read_rows_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (sem_prefix : Slice Std.U8) (hash : H) (state : Array Std.U8 32#usize) (wide : Array aspis_core.field.quintic.Quintic 17#usize) (alpha : Array aspis_core.field.quintic.Quintic 10#usize) : @AspisV2ProverPin8.f5w24_verify.read_rows H aspis_coredigestDigest32Inst sem_prefix hash state wide alpha = @AspisV2Prover.f5w24_verify.read_rows H aspis_coredigestDigest32Inst sem_prefix hash state wide alpha := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_read_rows H)) aspis_coredigestDigest32Inst) sem_prefix) hash) state) wide) alpha
private theorem eq_f5w24_verify_read_rows_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_rows H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_rows H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_read_rows H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once
  rfl
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_verify.read_state_f5_with_slices.closure H) (_arg_2_0 : Unit) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 := congrFun (congrFun (congrFun ((@eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H)) aspis_coredigestDigest32Inst) c) _arg_2_0
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError
  try simp only [eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app, eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1]
  try rfl
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_verify_read_state_f5_with_slices_closure_Insts_CoreOpsFunctionFnOnceTupleTupleError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once
  rfl
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_verify.read_state_f5_with_slices.closure_1 H) (tupled_args : core.array.TryFromSliceError) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H aspis_coredigestDigest32Inst c tupled_args := congrFun (congrFun (congrFun ((@eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once H)) aspis_coredigestDigest32Inst) c) tupled_args
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
  try simp only [eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once_app, eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_call_once_app1]
  try rfl
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_verify_read_state_f5_with_slices_closure_1_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once
  rfl
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (c : f5w24_verify.read_state_f5_with_slices.closure_2 H) (_arg_2_0 : Unit) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst c _arg_2_0 := congrFun (congrFun (congrFun ((@eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H)) aspis_coredigestDigest32Inst) c) _arg_2_0
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError {H : Type _} : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError H = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError H := by
  unfold AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError
  try simp only [eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app, eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_call_once_app1]
  try rfl
private theorem eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError H aspis_coredigestDigest32Inst := congrFun ((@eq_f5w24_verify_read_state_f5_with_slices_closure_2_Insts_CoreOpsFunctionFnOnceTupleTupleError H)) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0.body AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_circle_point_from_param_f, eq_aspis_core_field_quintic_ordinary_sample_f, eq_f5w24_verify_OOD_MAX_ATTEMPTS]
  try rfl
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize) (counters : Array Std.U8 3#usize) (draw : Std.U8) (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize) (c : Std.U8) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H aspis_coredigestDigest32Inst hash pts counters draw buf block c = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H aspis_coredigestDigest32Inst hash pts counters draw buf block c := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_body H)) aspis_coredigestDigest32Inst) hash) pts) counters) draw) buf) block) c
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_sample_ood_f_simul_loop0_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0 H = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0 AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0
  try simp only [eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_body_app, eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_body_app1]
  try rfl
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize) (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize) (counters : Array Std.U8 3#usize) (draw : Std.U8) (c : Std.U8) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0 H aspis_coredigestDigest32Inst hash buf block pts counters draw c = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0 H aspis_coredigestDigest32Inst hash buf block pts counters draw c := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_sample_ood_f_simul_loop0_loop0 H)) aspis_coredigestDigest32Inst) hash) buf) block) pts) counters) draw) c
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_sample_ood_f_simul_loop0_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_sample_ood_f_simul_loop0_body {H : Type _} : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0.body H = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0.body H := by
  unfold AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0.body AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0.body
  try simp only [eq_aspis_core_field_quintic_QuinticCirclePoint_Insts_CoreCmpPartialEqQuinticCirclePoint_eq, eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_app, eq_f5w24_verify_sample_ood_f_simul_loop0_loop0_app1]
  try rfl
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_body_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize) (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize) (counters : Array Std.U8 3#usize) (draw : Std.U8) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0.body H aspis_coredigestDigest32Inst hash buf block pts counters draw = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0.body H aspis_coredigestDigest32Inst hash buf block pts counters draw := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_sample_ood_f_simul_loop0_body H)) aspis_coredigestDigest32Inst) hash) buf) block) pts) counters) draw
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_body_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0.body H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0.body H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_sample_ood_f_simul_loop0_body H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_sample_ood_f_simul_loop0 {H : Type _} : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0 H = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0 H := by
  unfold AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0 AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0
  try simp only [eq_f5w24_verify_sample_ood_f_simul_loop0_body_app, eq_f5w24_verify_sample_ood_f_simul_loop0_body_app1]
  try rfl
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (hash : H) (buf : Array Std.U8 36#usize) (block : Array Std.U8 32#usize) (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize) (counters : Array Std.U8 3#usize) (draw : Std.U8) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0 H aspis_coredigestDigest32Inst hash buf block pts counters draw = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0 H aspis_coredigestDigest32Inst hash buf block pts counters draw := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_sample_ood_f_simul_loop0 H)) aspis_coredigestDigest32Inst) hash) buf) block) pts) counters) draw
private theorem eq_f5w24_verify_sample_ood_f_simul_loop0_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul_loop0 H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.sample_ood_f_simul_loop0 H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_sample_ood_f_simul_loop0 H) aspis_coredigestDigest32Inst

theorem eq_f5w24_verify_sample_ood_f_simul {H : Type _} : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul H = @AspisV2Prover.f5w24_verify.sample_ood_f_simul H := by
  unfold AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul AspisV2Prover.f5w24_verify.sample_ood_f_simul
  try simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_verify_sample_ood_f_simul_loop0_app, eq_f5w24_verify_sample_ood_f_simul_loop0_app1]
  try rfl
private theorem eq_f5w24_verify_sample_ood_f_simul_app {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) (state : Array Std.U8 32#usize) (r27 : Slice Std.U8) (hash : H) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul H aspis_coredigestDigest32Inst state r27 hash = @AspisV2Prover.f5w24_verify.sample_ood_f_simul H aspis_coredigestDigest32Inst state r27 hash := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_verify_sample_ood_f_simul H)) aspis_coredigestDigest32Inst) state) r27) hash
private theorem eq_f5w24_verify_sample_ood_f_simul_app1 {H : Type _} (aspis_coredigestDigest32Inst : aspis_core.digest.Digest32 H) : @AspisV2ProverPin8.f5w24_verify.sample_ood_f_simul H aspis_coredigestDigest32Inst = @AspisV2Prover.f5w24_verify.sample_ood_f_simul H aspis_coredigestDigest32Inst := congrFun (@eq_f5w24_verify_sample_ood_f_simul H) aspis_coredigestDigest32Inst

theorem eq_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once = AspisV2Prover.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once AspisV2Prover.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  rfl

theorem eq_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError = AspisV2Prover.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError AspisV2Prover.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError
  try simp only [eq_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError_call_once]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_new_loop0_loop0_body : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body = AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_double_x_f]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_new_loop0_loop0 : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 = AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0_loop0
  try simp only [eq_f5w24_weights_PointWeightsF5W24_new_loop0_loop0_body]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_new_loop0_body : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0.body = AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0.body AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_double_x_f, eq_f5w24_weights_PointWeightsF5W24_new_loop0_loop0]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_new_loop0 : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0 = AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0 := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new_loop0 AspisV2Prover.f5w24_weights.PointWeightsF5W24.new_loop0
  try simp only [eq_f5w24_weights_PointWeightsF5W24_new_loop0_body]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_new : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new = AspisV2Prover.f5w24_weights.PointWeightsF5W24.new := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.new AspisV2Prover.f5w24_weights.PointWeightsF5W24.new
  try simp only [eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy, eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_r0_heap_filled_app, eq_aspis_core_r0_heap_filled_app1, eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f, eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f, eq_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError, eq_f5w24_weights_PointWeightsF5W24_new_loop0]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop0_body : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop0.body = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop0.body := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop0.body AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop0.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop0 : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop0 = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop0 := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop0 AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop0
  try simp only [eq_f5w24_weights_PointWeightsF5W24_raw_loop0_body]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop1_body : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop1.body = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop1.body := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop1.body AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop1.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop1 : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop1 = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop1 := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop1 AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop1
  try simp only [eq_f5w24_weights_PointWeightsF5W24_raw_loop1_body]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop2_body : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop2.body = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop2.body := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop2.body AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop2.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop2 : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop2 = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop2 := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop2 AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop2
  try simp only [eq_f5w24_weights_PointWeightsF5W24_raw_loop2_body]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop3_body : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop3.body = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop3.body := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop3.body AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop3.body
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_mul, eq_aspis_core_field_quintic_Quintic_sub]
  try rfl

theorem eq_f5w24_weights_PointWeightsF5W24_raw_loop3 : AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop3 = AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop3 := by
  unfold AspisV2ProverPin8.f5w24_weights.PointWeightsF5W24.raw_loop3 AspisV2Prover.f5w24_weights.PointWeightsF5W24.raw_loop3
  try simp only [eq_f5w24_weights_PointWeightsF5W24_raw_loop3_body]
  try rfl

theorem eq_f5w24_weights_kappa_sum_f_loop_body : AspisV2ProverPin8.f5w24_weights.kappa_sum_f_loop.body = AspisV2Prover.f5w24_weights.kappa_sum_f_loop.body := by
  unfold AspisV2ProverPin8.f5w24_weights.kappa_sum_f_loop.body AspisV2Prover.f5w24_weights.kappa_sum_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul_add]
  try rfl

theorem eq_f5w24_weights_kappa_sum_f_loop : AspisV2ProverPin8.f5w24_weights.kappa_sum_f_loop = AspisV2Prover.f5w24_weights.kappa_sum_f_loop := by
  unfold AspisV2ProverPin8.f5w24_weights.kappa_sum_f_loop AspisV2Prover.f5w24_weights.kappa_sum_f_loop
  try simp only [eq_f5w24_weights_kappa_sum_f_loop_body]
  try rfl

theorem eq_f5w24_weights_kappa_sum_f : AspisV2ProverPin8.f5w24_weights.kappa_sum_f = AspisV2Prover.f5w24_weights.kappa_sum_f := by
  unfold AspisV2ProverPin8.f5w24_weights.kappa_sum_f AspisV2Prover.f5w24_weights.kappa_sum_f
  try simp only [eq_f5w24_weights_kappa_sum_f_loop]
  try rfl

theorem eq_f5w24_weights_powers_f_loop_body {N : Std.Usize} : @AspisV2ProverPin8.f5w24_weights.powers_f_loop.body N = @AspisV2Prover.f5w24_weights.powers_f_loop.body N := by
  unfold AspisV2ProverPin8.f5w24_weights.powers_f_loop.body AspisV2Prover.f5w24_weights.powers_f_loop.body
  try simp only [eq_aspis_core_field_quintic_Quintic_mul]
  try rfl
private theorem eq_f5w24_weights_powers_f_loop_body_app {N : Std.Usize} (x : aspis_core.field.quintic.Quintic) (out : Array aspis_core.field.quintic.Quintic N) (p : aspis_core.field.quintic.Quintic) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_weights.powers_f_loop.body N x out p i = @AspisV2Prover.f5w24_weights.powers_f_loop.body N x out p i := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_weights_powers_f_loop_body N)) x) out) p) i
private theorem eq_f5w24_weights_powers_f_loop_body_app1 {N : Std.Usize} (x : aspis_core.field.quintic.Quintic) : @AspisV2ProverPin8.f5w24_weights.powers_f_loop.body N x = @AspisV2Prover.f5w24_weights.powers_f_loop.body N x := congrFun (@eq_f5w24_weights_powers_f_loop_body N) x

theorem eq_f5w24_weights_powers_f_loop {N : Std.Usize} : @AspisV2ProverPin8.f5w24_weights.powers_f_loop N = @AspisV2Prover.f5w24_weights.powers_f_loop N := by
  unfold AspisV2ProverPin8.f5w24_weights.powers_f_loop AspisV2Prover.f5w24_weights.powers_f_loop
  try simp only [eq_f5w24_weights_powers_f_loop_body_app, eq_f5w24_weights_powers_f_loop_body_app1]
  try rfl
private theorem eq_f5w24_weights_powers_f_loop_app {N : Std.Usize} (x : aspis_core.field.quintic.Quintic) (out : Array aspis_core.field.quintic.Quintic N) (p : aspis_core.field.quintic.Quintic) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_weights.powers_f_loop N x out p i = @AspisV2Prover.f5w24_weights.powers_f_loop N x out p i := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_weights_powers_f_loop N)) x) out) p) i
private theorem eq_f5w24_weights_powers_f_loop_app1 {N : Std.Usize} (x : aspis_core.field.quintic.Quintic) : @AspisV2ProverPin8.f5w24_weights.powers_f_loop N x = @AspisV2Prover.f5w24_weights.powers_f_loop N x := congrFun (@eq_f5w24_weights_powers_f_loop N) x

theorem eq_f5w24_weights_powers_f : AspisV2ProverPin8.f5w24_weights.powers_f = AspisV2Prover.f5w24_weights.powers_f := by
  unfold AspisV2ProverPin8.f5w24_weights.powers_f AspisV2Prover.f5w24_weights.powers_f
  try simp only [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_weights_powers_f_loop_app, eq_f5w24_weights_powers_f_loop_app1]
  try rfl

theorem eq_f5w24_weights_powers_g_loop_body {N : Std.Usize} : @AspisV2ProverPin8.f5w24_weights.powers_g_loop.body N = @AspisV2Prover.f5w24_weights.powers_g_loop.body N := by
  unfold AspisV2ProverPin8.f5w24_weights.powers_g_loop.body AspisV2Prover.f5w24_weights.powers_g_loop.body
  try simp only [eq_aspis_core_field_decic_Decic_mul]
  try rfl
private theorem eq_f5w24_weights_powers_g_loop_body_app {N : Std.Usize} (x : aspis_core.field.decic.Decic) (out : Array aspis_core.field.decic.Decic N) (p : aspis_core.field.decic.Decic) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_weights.powers_g_loop.body N x out p i = @AspisV2Prover.f5w24_weights.powers_g_loop.body N x out p i := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_weights_powers_g_loop_body N)) x) out) p) i
private theorem eq_f5w24_weights_powers_g_loop_body_app1 {N : Std.Usize} (x : aspis_core.field.decic.Decic) : @AspisV2ProverPin8.f5w24_weights.powers_g_loop.body N x = @AspisV2Prover.f5w24_weights.powers_g_loop.body N x := congrFun (@eq_f5w24_weights_powers_g_loop_body N) x

theorem eq_f5w24_weights_powers_g_loop {N : Std.Usize} : @AspisV2ProverPin8.f5w24_weights.powers_g_loop N = @AspisV2Prover.f5w24_weights.powers_g_loop N := by
  unfold AspisV2ProverPin8.f5w24_weights.powers_g_loop AspisV2Prover.f5w24_weights.powers_g_loop
  try simp only [eq_f5w24_weights_powers_g_loop_body_app, eq_f5w24_weights_powers_g_loop_body_app1]
  try rfl
private theorem eq_f5w24_weights_powers_g_loop_app {N : Std.Usize} (x : aspis_core.field.decic.Decic) (out : Array aspis_core.field.decic.Decic N) (p : aspis_core.field.decic.Decic) (i : Std.Usize) : @AspisV2ProverPin8.f5w24_weights.powers_g_loop N x out p i = @AspisV2Prover.f5w24_weights.powers_g_loop N x out p i := congrFun (congrFun (congrFun (congrFun ((@eq_f5w24_weights_powers_g_loop N)) x) out) p) i
private theorem eq_f5w24_weights_powers_g_loop_app1 {N : Std.Usize} (x : aspis_core.field.decic.Decic) : @AspisV2ProverPin8.f5w24_weights.powers_g_loop N x = @AspisV2Prover.f5w24_weights.powers_g_loop N x := congrFun (@eq_f5w24_weights_powers_g_loop N) x

theorem eq_f5w24_weights_powers_g : AspisV2ProverPin8.f5w24_weights.powers_g = AspisV2Prover.f5w24_weights.powers_g := by
  unfold AspisV2ProverPin8.f5w24_weights.powers_g AspisV2Prover.f5w24_weights.powers_g
  try simp only [eq_aspis_core_field_decic_Decic_ONE, eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_weights_powers_g_loop_app, eq_f5w24_weights_powers_g_loop_app1]
  try rfl

theorem eq_r1_wire_DOMAIN : AspisV2ProverPin8.r1_wire.DOMAIN = AspisV2Prover.r1_wire.DOMAIN := by
  unfold AspisV2ProverPin8.r1_wire.DOMAIN AspisV2Prover.r1_wire.DOMAIN
  rfl

theorem eq_transport_Variant_Insts_CoreCmpPartialEqVariant : AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant = AspisV2Prover.transport.Variant.Insts.CoreCmpPartialEqVariant := by
  unfold AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant AspisV2Prover.transport.Variant.Insts.CoreCmpPartialEqVariant
  try simp only [eq_transport_Variant_Insts_CoreCmpPartialEqVariant_eq]
  try rfl

#print axioms eq_f5w24_prover_derive_balanced_d
#print axioms eq_f5w24_prover_derive_balanced_h_padding
#print axioms eq_f5w24_prover_inactive_sum_f
#print axioms eq_f5w24_prover_SharedLoPoints_new
#print axioms eq_f5w24_prover_sample_f_uniform_row
#print axioms eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes

end V2.NKWallet.Arith.ProverLeaf
