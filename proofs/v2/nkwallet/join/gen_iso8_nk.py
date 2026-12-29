#!/usr/bin/env python3
"""Generate PIN-8 relational client-vs-prover isomorphism modules:
  - IsoEngine8NK.lean
  - IsoBatch8aNK.lean
  - IsoBatch8bNK.lean
  - MonoIso8NK.lean  (proves reservedSuffix8_of_alloc_nk and serialEqNK)

Reuses docs/v2-128/clientproof8/gen_iso8.py and extends it to pair
`AspisV2ClientPin8` / `ClientHashNK.AspisV2ClientPin8` with
`AspisV2ProverPin8` / `OpenHashPin8.AspisV2ProverPin8` while sharing
all unchanged types from `AspisV2Client.Types` / `AspisV2Prover.Types`.
"""
from pathlib import Path
import subprocess
import sys
import tempfile


def transform_engine(eng: str) -> str:
    eng = eng.replace(
        "import IsoBase8",
        "import IsoBase8\nimport nkwallet.join.SplitEquivNK\nimport nkwallet.join.WorkerParityNK\nimport nkwallet.join.ProverParityNK",
        1,
    )
    helpers = """
namespace V2.ClientProof.Iso8NK
open Aeneas Aeneas.Std Result
open V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8

theorem m31_debug_eq_nk :
    AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreFmtDebug =
    AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug := by
  unfold AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreFmtDebug
    AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug
  rfl

theorem partial_bit_cell_eq_nk :
    AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.partial_bit_cell =
    AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.partial_bit_cell := by
  funext base bit
  unfold AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.partial_bit_cell
    AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.partial_bit_cell
  rfl

theorem is_partial_bit_cell_fnMut_eq_nk :
    AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool =
    AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool := by
  have hmut :
      AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut =
      AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut := by
    funext c i
    unfold AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
      AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
    rw [partial_bit_cell_eq_nk]
    rfl
  have honce :
      AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once =
      AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once := by
    funext c i
    unfold AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
      AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
    rw [hmut]
    rfl
  unfold AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
    AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
    AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
    AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
  rw [hmut, honce]
  rfl

theorem eq_heap_filled_client_nk :
    @AspisV2ClientPin8.aspis_core.r0.heap.filled = @AspisV2Client.aspis_core.r0.heap.filled := by
  funext T c n v
  unfold AspisV2ClientPin8.aspis_core.r0.heap.filled AspisV2Client.aspis_core.r0.heap.filled
  rfl

theorem eq_heap_filled_prover_nk :
    @AspisV2ProverPin8.aspis_core.r0.heap.filled = @AspisV2Prover.aspis_core.r0.heap.filled := by
  funext T c n v
  unfold AspisV2ProverPin8.aspis_core.r0.heap.filled AspisV2Prover.aspis_core.r0.heap.filled
  rfl

theorem rel_heap_filled_same_nk (T : Type) (RT : T → T → Prop)
    (hRefl : ∀ x, RT x x)
    (RE : AspisV2Client.aspis_core.r0.Error → AspisV2Prover.aspis_core.r0.Error → Prop)
    (hAlloc : RE .Allocation .Allocation)
    (c1 c2 : core.marker.Copy T) (hc : RelCopy RT c1 c2)
    (n1 n2 : Usize) (hn : n1 = n2) (v1 v2 : T) (hv : RT v1 v2) :
    RelResult (RelCoreResult (RelVec RT) RE)
      (AspisV2ClientPin8.aspis_core.r0.heap.filled c1 n1 v1)
      (AspisV2ProverPin8.aspis_core.r0.heap.filled c2 n2 v2) := by
  rw [eq_heap_filled_client_nk, eq_heap_filled_prover_nk]
  exact rel_heap_filled_same T RT hRefl RE hAlloc c1 c2 hc n1 n2 hn v1 v2 hv

theorem rel_heap_filled_point_nk (halloc : TryReserveAllocations)
    (RP : AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31 →
          AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31 → Prop)
    (RE : AspisV2Client.aspis_core.r0.Error → AspisV2Prover.aspis_core.r0.Error → Prop)
    (c1 : core.marker.Copy (AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31))
    (c2 : core.marker.Copy (AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31))
    (hc : RelCopy RP c1 c2)
    (n1 n2 : Usize) (hn : n1 = n2) (hsize : n1 = 256#usize ∨ n1 = 1024#usize)
    (v1 : AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31)
    (v2 : AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31)
    (hv : RP v1 v2) :
    RelResult (RelCoreResult (RelVec RP) RE)
      (AspisV2ClientPin8.aspis_core.r0.heap.filled c1 n1 v1)
      (AspisV2ProverPin8.aspis_core.r0.heap.filled c2 n2 v2) := by
  rw [eq_heap_filled_client_nk, eq_heap_filled_prover_nk]
  exact rel_heap_filled_point halloc RP RE c1 c2 hc n1 n2 hn hsize v1 v2 hv

theorem subtree_leaves_prover_nk :
    AspisV2ProverPin8.f5w24_prover.SUBTREE_LEAVES = ok 256#usize := by
  have heq : AspisV2ProverPin8.f5w24_prover.SUBTREE_LEAVES = AspisV2Prover.f5w24_prover.SUBTREE_LEAVES := by
    unfold AspisV2ProverPin8.f5w24_prover.SUBTREE_LEAVES AspisV2ProverPin8.f5w24_prover.SUBTREE_BITS
      AspisV2Prover.f5w24_prover.SUBTREE_LEAVES AspisV2Prover.f5w24_prover.SUBTREE_BITS
    rfl
  rw [heq]
  exact subtree_leaves_prover

theorem rel_bind_subtree_leaves_nk {B1 B2 : Type} {RB : B1 → B2 → Prop}
    (k1 : Usize → Result B1) (k2 : Usize → Result B2)
    (hk : RelResult RB (k1 256#usize) (k2 256#usize)) :
    RelResult RB
      (Std.bind AspisV2ClientPin8.f5w24_prover.SUBTREE_LEAVES k1)
      (Std.bind AspisV2ProverPin8.f5w24_prover.SUBTREE_LEAVES k2) := by
  rw [V2.NKWallet.WorkerParityNK.eq_f5w24_prover_SUBTREE_LEAVES,
      subtree_leaves_client, subtree_leaves_prover_nk, bind_ok, bind_ok]
  exact hk

end V2.ClientProof.Iso8NK
"""
    eng = eng.replace(
        "namespace V2.ClientProof.Iso8.Engine\nopen Lean Meta Elab Command\nopen V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8",
        helpers + "\nnamespace V2.ClientProof.Iso8NK.Engine\nopen Lean Meta Elab Command\nopen V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8 V2.ClientProof.Iso8NK",
        1,
    )
    eng = eng.replace("end V2.ClientProof.Iso8.Engine", "end V2.ClientProof.Iso8NK.Engine", 1)
    eng = eng.replace("`V2.ClientProof.Iso8.GenRel8", "`V2.ClientProof.Iso8NK.GenRel8NK")
    eng = eng.replace("`V2.ClientProof.Iso8.GenThm8", "`V2.ClientProof.Iso8NK.GenThm8NK")

    # Extend pairName & isClientDecl for Pin8
    old_pair = """def pairName (cName : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let s := cName.toString
  if s.startsWith "ClientHash.AspisV2Client." then
    let rest := applyOverrides (s.drop 25).toString
    for pfx in ["OpenHash.AspisV2Prover.", "OpenHash.", "AspisV2Prover.", "AspisV2.", ""] do
      let cand := (pfx ++ rest).toName
      if env.contains cand then return some cand
    return none
  else if s.startsWith "AspisV2Client." then
    let rest := applyOverrides (s.drop 14).toString
    for pfx in ["AspisV2Prover.", "AspisV2.", ""] do
      let cand := (pfx ++ rest).toName
      if env.contains cand then return some cand
    return none
  else
    return none

def isClientDecl (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "ClientHash.AspisV2Client." || s.startsWith "AspisV2Client.\""""

    new_pair = """def pairName (cName : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let s := cName.toString
  if s.startsWith "ClientHashNK.AspisV2ClientPin8." then
    let rest := applyOverrides (s.drop 31).toString
    for pfx in ["OpenHashPin8.AspisV2ProverPin8.", "OpenHashPin8.", "AspisV2ProverPin8.", "AspisV2Prover.", "AspisV2.", ""] do
      let cand := (pfx ++ rest).toName
      if env.contains cand then return some cand
    return none
  else if s.startsWith "AspisV2ClientPin8." then
    let rest := applyOverrides (s.drop 18).toString
    for pfx in ["AspisV2ProverPin8.", "AspisV2Prover.", "AspisV2.", ""] do
      let cand := (pfx ++ rest).toName
      if env.contains cand then return some cand
    return none
  else if s.startsWith "ClientHash.AspisV2Client." then
    let rest := applyOverrides (s.drop 25).toString
    for pfx in ["OpenHash.AspisV2Prover.", "OpenHash.", "AspisV2Prover.", "AspisV2.", ""] do
      let cand := (pfx ++ rest).toName
      if env.contains cand then return some cand
    return none
  else if s.startsWith "AspisV2Client." then
    let rest := applyOverrides (s.drop 14).toString
    for pfx in ["AspisV2Prover.", "AspisV2.", ""] do
      let cand := (pfx ++ rest).toName
      if env.contains cand then return some cand
    return none
  else
    return none

def isClientDecl (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "ClientHashNK.AspisV2ClientPin8." || s.startsWith "AspisV2ClientPin8." ||
  s.startsWith "ClientHash.AspisV2Client." || s.startsWith "AspisV2Client.\""""
    assert old_pair in eng, "old_pair not found"
    eng = eng.replace(old_pair, new_pair, 1)

    # Extend isUnifiedWrapper / isUnifiedAbbrev / dictEqLemma? / primRelLemma? for Pin8 & _root_
    old_wrap = """def isUnifiedWrapper (c : Name) : Bool :=
  [ ``AspisV2Client.alloc.collections.btree.set.BTreeSet.insert,
    ``AspisV2Client.zeroize.Zeroizing.new,
    ``AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    ``AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref,
    ``AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2Client.zeroize.Zeroize.Blanket.zeroize
  ].contains c"""
    new_wrap = """def isUnifiedWrapper (c : Name) : Bool :=
  [ ``AspisV2Client.alloc.collections.btree.set.BTreeSet.insert,
    ``AspisV2Client.zeroize.Zeroizing.new,
    ``AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    ``AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref,
    ``AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2Client.zeroize.Zeroize.Blanket.zeroize,
    ``AspisV2ClientPin8.alloc.collections.btree.set.BTreeSet.insert,
    ``AspisV2ClientPin8.zeroize.Zeroizing.new,
    ``AspisV2ClientPin8.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    ``AspisV2ClientPin8.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref,
    ``AspisV2ClientPin8.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2ClientPin8.Array.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2ClientPin8.zeroize.Zeroize.Blanket.zeroize
  ].contains c"""
    assert old_wrap in eng, "old_wrap not found"
    eng = eng.replace(old_wrap, new_wrap, 1)

    old_abbr = """def isUnifiedAbbrev (c : Name) : Bool :=
  [ ``AspisV2Client.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,"""
    new_abbr = """def isUnifiedAbbrev (c : Name) : Bool :=
  [ ``_root_.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
    ``_root_.alloc.vec.Vec.try_reserve_exact,
    ``_root_.core.iter.traits.iterator.Iterator.any.default,
    ``_root_.core.slice.Slice.sort_unstable,
    ``_root_.alloc.vec.Vec.dedup,
    ``_root_.Pair.Insts.CoreCmpPartialEqPair.eq,
    ``_root_.Pair.Insts.CoreCmpPartialEqPair.ne,
    ``_root_.Pair.Insts.CoreCmpPartialOrdPair.partial_cmp,
    ``_root_.Pair.Insts.CoreCmpPartialOrdPair.lt,
    ``_root_.Pair.Insts.CoreCmpOrd.cmp,
    ``_root_.Array.Insts.CoreCmpPartialOrdArray.partial_cmp,
    ``_root_.Array.Insts.CoreCmpPartialOrdArray.lt,
    ``_root_.Array.Insts.CoreCmpOrd.cmp,
    ``_root_.core.ops.range.Range.contains,
    ``_root_.alloc.vec.Vec.into_boxed_slice,
    ``_root_.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
    ``_root_.Box.Insts.CoreFmtDebug.fmt,
    ``_root_.Slice.Insts.CoreFmtDebug.fmt,
    ``_root_.alloc.vec.Vec.truncate,
    ``_root_.alloc.vec.Vec.clear,
    ``AspisV2Client.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,"""
    assert old_abbr in eng, "old_abbr not found"
    eng = eng.replace(old_abbr, new_abbr, 1)

    old_dict = """  | .const ``AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug _,
    .const ``AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug _ =>
    some ``V2.ClientProof.Iso8.m31_debug_eq"""
    new_dict = """  | .const ``AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug _,
    .const ``AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug _ =>
    some ``V2.ClientProof.Iso8.m31_debug_eq
  | .const ``AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool _,
    .const ``AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool _ =>
    some ``V2.ClientProof.Iso8NK.is_partial_bit_cell_fnMut_eq_nk
  | .const ``AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreFmtDebug _,
    .const ``AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug _ =>
    some ``V2.ClientProof.Iso8NK.m31_debug_eq_nk"""
    assert old_dict in eng, "old_dict not found"
    eng = eng.replace(old_dict, new_dict, 1)

    # Extend primRelLemma? for _root_ externals used by AspisV2ClientPin8
    old_prim = """  | ``AspisV2Client.core.num.U8.reverse_bits => some ``V2.ClientProof.Iso8.rel_u8_reverse_bits"""
    new_prim = """  | ``AspisV2Client.core.num.U8.reverse_bits => some ``V2.ClientProof.Iso8.rel_u8_reverse_bits
  | ``_root_.core.mem.drop => some ``V2.ClientProof.Iso8.rel_drop_proved
  | ``_root_.core.result.Result.is_err => some ``V2.ClientProof.Iso8.rel_result_is_err
  | ``_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch => some ``V2.ClientProof.Iso8.rel_option_branch
  | ``_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual => some ``V2.ClientProof.Iso8.rel_option_from_residual
  | ``_root_.Slice.Insts.CoreCmpPartialEqArray.ne => some ``V2.ClientProof.Iso8.rel_slice_ne_array
  | ``_root_.core.slice.Slice.as_chunks => some ``V2.ClientProof.Iso8.rel_slice_as_chunks
  | ``_root_.core.num.U32.reverse_bits => some ``V2.ClientProof.Iso8.rel_u32_reverse_bits
  | ``_root_.core.num.U8.reverse_bits => some ``V2.ClientProof.Iso8.rel_u8_reverse_bits"""
    assert old_prim in eng, "old_prim not found"
    eng = eng.replace(old_prim, new_prim, 1)

    # Special cases: SUBTREE_LEAVES, heap.filled, BlockDomainF5.new, SharedLoPoints.new for Pin8
    old_sub = """    if args1[2]!.isConstOf ``AspisV2Client.f5w24_prover.SUBTREE_LEAVES then
      let u256 := mkConst ``V2.ClientProof.Iso8.usize256
      let hk ← paramExpr ctx (args1[3]!.beta #[u256]) (args2[3]!.beta #[u256])
      let rB ← relType ctx args1[1]! args2[1]!
      return mkAppN (mkConst ``V2.ClientProof.Iso8.rel_bind_subtree_leaves)
        #[args1[1]!, args2[1]!, rB, args1[3]!, args2[3]!, hk]"""
    new_sub = old_sub + """
    if args1[2]!.isConstOf ``AspisV2ClientPin8.f5w24_prover.SUBTREE_LEAVES then
      let u256 := mkConst ``V2.ClientProof.Iso8.usize256
      let hk ← paramExpr ctx (args1[3]!.beta #[u256]) (args2[3]!.beta #[u256])
      let rB ← relType ctx args1[1]! args2[1]!
      return mkAppN (mkConst ``V2.ClientProof.Iso8NK.rel_bind_subtree_leaves_nk)
        #[args1[1]!, args2[1]!, rB, args1[3]!, args2[3]!, hk]"""
    assert old_sub in eng, "old_sub not found"
    eng = eng.replace(old_sub, new_sub, 1)

    old_fill = """    if c1 == ``AspisV2Client.aspis_core.r0.heap.filled && args1.size == 4 then"""
    new_fill = """    if (c1 == ``AspisV2Client.aspis_core.r0.heap.filled || c1 == ``AspisV2ClientPin8.aspis_core.r0.heap.filled) && args1.size == 4 then
      let isNk := c1 == ``AspisV2ClientPin8.aspis_core.r0.heap.filled"""
    assert old_fill in eng, "old_fill not found"
    eng = eng.replace(old_fill, new_fill, 1)
    eng = eng.replace(
        "return mkAppN (mkConst ``V2.ClientProof.Iso8.rel_heap_filled_same)",
        "return mkAppN (mkConst (if isNk then ``V2.ClientProof.Iso8NK.rel_heap_filled_same_nk else ``V2.ClientProof.Iso8.rel_heap_filled_same))",
        1,
    )
    eng = eng.replace(
        "return mkAppN (mkConst ``V2.ClientProof.Iso8.rel_heap_filled_point)",
        "return mkAppN (mkConst (if isNk then ``V2.ClientProof.Iso8NK.rel_heap_filled_point_nk else ``V2.ClientProof.Iso8.rel_heap_filled_point))",
        1,
    )

    eng = eng.replace(
        "c1 == ``AspisV2Client.f5w24_prover.BlockDomainF5.new",
        "(c1 == ``AspisV2Client.f5w24_prover.BlockDomainF5.new || c1 == ``AspisV2ClientPin8.f5w24_prover.BlockDomainF5.new)",
    )
    eng = eng.replace(
        """    if cName == ``AspisV2Client.f5w24_prover.SharedLoPoints.new ||
       cName == ``AspisV2Client.f5w24_prover.BlockDomainF5.new then""",
        """    if cName == ``AspisV2Client.f5w24_prover.SharedLoPoints.new ||
       cName == ``AspisV2Client.f5w24_prover.BlockDomainF5.new ||
       cName == ``AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new ||
       cName == ``AspisV2ClientPin8.f5w24_prover.BlockDomainF5.new then""",
        1,
    )
    return eng


def transform_batch1(b1: str) -> str:
    b1 = b1.replace("import IsoEngine8", "import nkwallet.join.IsoEngine8NK", 1)
    b1 = b1.replace("V2.ClientProof.Iso8.Engine", "V2.ClientProof.Iso8NK.Engine")
    b1 = b1.replace("V2.ClientProof.Iso8.GenThm8", "V2.ClientProof.Iso8NK.GenThm8NK")
    b1 = b1.replace("V2.ClientProof.Iso8.GenRel8", "V2.ClientProof.Iso8NK.GenRel8NK")
    b1 = b1.replace("GenThm8.", "GenThm8NK.")
    b1 = b1.replace("GenRel8.", "GenRel8NK.")

    # Replace function names in IsoBatch8a with Pin8 variants (keeping type names untouched!)
    fn_names = [
        "f5w24_prover.SharedLoPoints.new",
        "f5w24_prover.ProverSessionC1.start_attempt_loop",
        "aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24",
        "f5w24_prover.derive_balanced_d",
        "f5w24_prover.derive_balanced_h_padding",
        "aspis_prover.state_only_hiding.sample_mask_h1_padding_row",
        "aspis_prover.state_only_hiding.sample_mask_h1_padding_from",
        "aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS",
        "aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1",
        "aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default",
        "aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore",
        "aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest",
        "aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest",
        "aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone",
        "f5w24_prover.derive_salt_seed",
        "aspis_core.field.M31.ZERO",
        "aspis_core.field.M31.Insts.CoreCloneClone",
        "aspis_core.field.M31.Insts.CoreFmtDebug",
        "aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy",
        "transport.Variant.coefficients",
        "aspis_core.r0.merkle.C1_TAG",
        "aspis_core.r0.merkle.C2_TAG",
        "aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1",
        "aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1",
        "aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0",
        "aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1",
        "aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop2",
        "aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop3",
        "aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop4",
        "aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths",
        "aspis_statement.pool_v1.pair_tree_hiding.links_without_private_paths",
        "aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1",
        "aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1_LEN",
        "aspis_statement.pool_v1.pair_forest_hiding.PAIR_FOREST_EXTRA_PATH_ROWS",
        "aspis_statement.pool_v1.pair_forest_hiding.PAIR_FOREST_PRIVATE_PATH_ROWS",
        "aspis_statement.pool_v1.pair_forest_hiding.PAIR_FOREST_EXTRA_PATH_LEVELS",
        "aspis_statement.pool_v1.pair_forest_hiding.PAIR_FOREST_EXTRA_PATH_ROW_BASE",
        "aspis_statement.pool_v1.pair_forest_hiding.PAIR_FOREST_PATH_COPY_ROWS_PER_LEVEL",
        "aspis_statement.pool_v1.pair_forest_hiding.PAIR_FOREST_UPPER_PATH_LEVELS",
        "aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1",
        "aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1",
        "aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts",
        "aspis_statement.pool_v1.pair_forest_hiding.PAIR_FOREST_UPPER_PATH_ROW_BASE",
    ]
    b1 = b1.replace(
        "ClientHash.AspisV2Client.f5w24_prover.commit_c1_f5",
        "ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_c1_f5",
    )
    b1 = b1.replace("V2.ClientProof.Iso8.ScheduleHelpers", "V2.ClientProof.Iso8NK.ScheduleHelpers")
    for fn in fn_names:
        b1 = b1.replace("AspisV2Client." + fn, "AspisV2ClientPin8." + fn)
        b1 = b1.replace("AspisV2Prover." + fn, "AspisV2ProverPin8." + fn)
    variant_eq_pre = """-- Pre-seed `transport.Variant.Insts.CoreCmpPartialEqVariant.eq` (uses `read_discriminant`)
run_cmd liftTermElabM do
  let mut st : IsoState := {}
  let (thm, st') ← (proveDecl ``AspisV2ClientPin8.transport.Variant.tag).run st
  st := st'
  logInfo m!"PRE OK {thm}"

namespace V2.ClientProof.Iso8NK.GenThm8NK

theorem AspisV2ClientPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
    (_agree : TryReserveAllocations)
    (a1 : _root_.AspisV2Client.transport.Variant)
    (a2 : _root_.AspisV2Prover.transport.Variant)
    (ha : GenRel8NK.AspisV2Client.transport.Variant a1 a2)
    (b1 : _root_.AspisV2Client.transport.Variant)
    (b2 : _root_.AspisV2Prover.transport.Variant)
    (hb : GenRel8NK.AspisV2Client.transport.Variant b1 b2) :
    RelResult Eq
      (_root_.AspisV2ClientPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq a1 b1)
      (_root_.AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first
    | exact False.elim ha
    | exact False.elim hb
    | (unfold _root_.AspisV2ClientPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq
         _root_.AspisV2ProverPin8.transport.Variant.Insts.CoreCmpPartialEqVariant.eq;
       exact relResult_ok rfl)

end V2.ClientProof.Iso8NK.GenThm8NK

-- Phase 1a:"""
    b1 = b1.replace("-- Phase 1a:", variant_eq_pre, 1)
    return b1


def transform_batch2(b2: str) -> str:
    b2 = b2.replace("import IsoBatch8a", "import nkwallet.join.IsoBatch8aNK", 1)
    b2 = b2.replace("V2.ClientProof.Iso8.Engine", "V2.ClientProof.Iso8NK.Engine")
    b2 = b2.replace("V2.ClientProof.Iso8.GenThm8", "V2.ClientProof.Iso8NK.GenThm8NK")
    b2 = b2.replace("V2.ClientProof.Iso8.GenRel8", "V2.ClientProof.Iso8NK.GenRel8NK")
    b2 = b2.replace("GenThm8.", "GenThm8NK.")
    b2 = b2.replace("GenRel8.", "GenRel8NK.")
    opt_inst = """
theorem AspisV2ClientPin8.core.option.Option.Insts.CoreCmpPartialEqOption
    (_agree : TryReserveAllocations) (T1 T2 : Type) (RT : T1 → T2 → Prop)
    (e1 : core.cmp.PartialEq T1 T1) (e2 : core.cmp.PartialEq T2 T2) (he : RelPartialEq RT RT e1 e2) :
    RelPartialEq (RelOption RT) (RelOption RT)
      (_root_.AspisV2ClientPin8.core.option.Option.Insts.CoreCmpPartialEqOption e1)
      (_root_.AspisV2ProverPin8.core.option.Option.Insts.CoreCmpPartialEqOption e2) := by
  have heq : ∀ x1 x2, RelOption RT x1 x2 → ∀ y1 y2, RelOption RT y1 y2 →
      RelResult Eq
        (_root_.core.option.Option.Insts.CoreCmpPartialEqOption.eq e1 x1 y1)
        (_root_.core.option.Option.Insts.CoreCmpPartialEqOption.eq e2 x2 y2) := by
    intro a1 a2 ha b1 b2 hb
    cases a1 with
    | none =>
      cases a2 with
      | some _ => cases ha
      | none =>
        cases b1 with
        | none => cases b2 with | some _ => cases hb | none => exact relResult_ok rfl
        | some _ => cases b2 with | none => cases hb | some _ => exact relResult_ok rfl
    | some x1 =>
      cases a2 with
      | none => cases ha
      | some x2 =>
        cases b1 with
        | none => cases b2 with | some _ => cases hb | none => exact relResult_ok rfl
        | some y1 => cases b2 with | none => cases hb | some y2 => exact he.1 x1 x2 ha y1 y2 hb
  refine ⟨heq, fun x1 x2 hx y1 y2 hy => ?_⟩
  change RelResult Eq
    (core.cmp.PartialEq.ne.trait_default (_root_.AspisV2ClientPin8.core.option.Option.Insts.CoreCmpPartialEqOption e1) x1 y1)
    (core.cmp.PartialEq.ne.trait_default (_root_.AspisV2ProverPin8.core.option.Option.Insts.CoreCmpPartialEqOption e2) x2 y2)
  unfold core.cmp.PartialEq.ne.trait_default
  apply relResult_bind (heq x1 x2 hx y1 y2 hy)
  intro b1 b2 hb; subst hb; exact relResult_ok rfl

end V2.ClientProof.Iso8NK.GenThm8NK"""
    b2 = b2.replace("end V2.ClientProof.Iso8NK.GenThm8NK", opt_inst, 1)
    b2 = b2.replace(
        "ClientHash.AspisV2Client.f5w24_prover.commit_helpers",
        "ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_helpers",
    )
    return b2


def transform_mono(mi: str) -> str:
    mi = mi.replace(
        "import IsoBatch8b\nimport WorkerEquivalence",
        "import nkwallet.join.IsoBatch8bNK\nimport WorkerEquivalence",
        1,
    )
    mi = mi.replace(
        "namespace V2.ClientProof.Iso8\nopen V2.ClientProof V2.ClientProof.Iso",
        "namespace V2.ClientProof.Iso8NK\nopen V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8",
        1,
    )
    mi = mi.replace("end V2.ClientProof.Iso8", "end V2.ClientProof.Iso8NK", 1)
    mi = mi.replace("GenThm8.", "GenThm8NK.")
    mi = mi.replace("GenRel8.", "GenRel8NK.")

    # Point ClientHash / OpenHash & Pin8 functions at Pin8
    mi = mi.replace("ClientHash.AspisV2Client.", "ClientHashNK.AspisV2ClientPin8.")
    mi = mi.replace("OpenHash.AspisV2Prover.", "OpenHashPin8.AspisV2ProverPin8.")
    for fn in [
        "f5w24_prover.SharedLoPoints.new",
        "f5w24_prover.ProverSessionC1.start_attempt_loop",
        "f5w24_prover.ProverSessionC1.start_attempt.closure_1",
        "f5w24_prover.ProverSessionC1.start_attempt.closure_2",
        "f5w24_prover.ProverSessionC1.start_attempt.closure_3",
        "f5w24_prover.ProverSessionC1.start_attempt.closure_4",
        "f5w24_prover.prove_f5w24_attempt.closure_1",
        "f5w24_prover.prove_f5w24_attempt.closure_2",
        "f5w24_prover.prove_f5w24_attempt.closure_3",
        "f5w24_prover.prove_f5w24_attempt.closure_4",
        "aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24",
        "f5w24_prover.derive_balanced_d",
        "f5w24_prover.derive_balanced_h_padding",
        "aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1",
        "aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default",
        "aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore",
        "aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest",
        "aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest",
        "aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone",
        "f5w24_prover.derive_salt_seed",
        "aspis_core.field.M31.ZERO",
        "aspis_core.field.M31.Insts.CoreCloneClone",
        "aspis_core.field.M31.Insts.CoreFmtDebug",
        "aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy",
        "transport.Variant.coefficients",
        "aspis_core.r0.merkle.C1_TAG",
        "aspis_core.r0.merkle.C2_TAG",
        "aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24",
    ]:
        mi = mi.replace("AspisV2Client." + fn, "AspisV2ClientPin8." + fn)
        mi = mi.replace("AspisV2Prover." + fn, "AspisV2ProverPin8." + fn)
    mi = mi.replace("ClientHashNK.AspisV2ClientPin8.AspisV2ClientPin8.", "ClientHashNK.AspisV2ClientPin8.")
    mi = mi.replace("OpenHashPin8.AspisV2ProverPin8.AspisV2ProverPin8.", "OpenHashPin8.AspisV2ProverPin8.")

    # sharedLo_from_new: keep theorem signature on AspisV2Client/AspisV2Prover.SharedLoPoints.new
    # (matching HonestDeviceAllocations8) and rewrite GenThm8NK's Pin8 call via parity!
    mi = mi.replace(
        "(large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))\n"
        "    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)) :\n"
        "    GenRel8NK.AspisV2Client.f5w24_prover.SharedLoPoints w.shared1024 lo ∧\n"
        "    ∃ hiC, AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hiC) ∧",
        "(large : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))\n"
        "    (small : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)) :\n"
        "    GenRel8NK.AspisV2Client.f5w24_prover.SharedLoPoints w.shared1024 lo ∧\n"
        "    ∃ hiC, AspisV2Client.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hiC) ∧",
        1,
    )
    mi = mi.replace(
        "    cases hc : AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new 256#usize with",
        "    cases hc : AspisV2Client.f5w24_prover.SharedLoPoints.new 256#usize with",
        1,
    )
    mi = mi.replace(
        "    have hrel := GenThm8NK.AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new agree 1024#usize 1024#usize rfl sharedLenValid_1024",
        "    have hrel := GenThm8NK.AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new agree 1024#usize 1024#usize rfl sharedLenValid_1024\n"
        "    rw [NKWallet.WorkerParityNK.eq_f5w24_prover_SharedLoPoints_new, NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new] at hrel",
        1,
    )
    mi = mi.replace(
        "  · have hrel := GenThm8NK.AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new agree 256#usize 256#usize rfl sharedLenValid_256",
        "  · have hrel := GenThm8NK.AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new agree 256#usize 256#usize rfl sharedLenValid_256\n"
        "    rw [NKWallet.WorkerParityNK.eq_f5w24_prover_SharedLoPoints_new, NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new] at hrel",
        1,
    )
    # Replace reservedSuffix8_of_alloc and add serialEqNK!
    mi = mi.replace("Seeded.reservedSuffix7", "Seeded.NK.reservedSuffix7NK")
    mi = mi.replace("Interval.Split.remainingEqMono_of_req", "Interval.Split.NK.remainingEqMono_of_reqNK")
    mi = mi.replace("theorem reservedSuffix8_of_alloc", "theorem reservedSuffix8_of_alloc_nk")
    mi = mi.replace("#print axioms reservedSuffix8_of_alloc", """theorem serialEqNK
    (H : MultiRho3.Hash) (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (alloc : HonestDeviceAllocations8 w lo hi)
    (master : Digest) (i : Fin 8) (v : Interval.Output)
    (enc : s.encode_public_bytes = .ok (.Ok v)) :
    Fourteen.Worker.serial (Dispatch.NK.stagesNK H (Workspace.fresh w) s t
      (block (MultiRho3.attemptSeed H master i)) false) =
    Coupling.NK.trial H (statement s) (trace t) master lo hi i :=
  Seeded.NK.attemptNK H w s t lo hi master i v enc
    (Seeded.NK.includeErrorsNK H w s t lo hi _
      (Seeded.NK.checkedNK H w s t lo hi _
        (Seeded.NK.resumeBoth7NK H w s t lo hi _
          (reservedSuffix8_of_alloc_nk H w s t lo hi alloc _))))

#print axioms reservedSuffix8_of_alloc_nk
#print axioms serialEqNK""")
    return mi


def main() -> None:
    v2 = Path(sys.argv[1])
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        subprocess.run(
            [sys.executable, str(v2 / "clientproof8" / "gen_iso8.py"), td],
            check=True,
        )
        tdir = Path(td)
        eng = transform_engine((tdir / "IsoEngine8.lean").read_text())
        b1 = transform_batch1((tdir / "IsoBatch8a.lean").read_text())
        b2 = transform_batch2((tdir / "IsoBatch8b.lean").read_text())
        mi = transform_mono((tdir / "MonoIso8.lean").read_text())

        (out / "IsoEngine8NK.lean").write_text(eng)
        (out / "IsoBatch8aNK.lean").write_text(b1)
        (out / "IsoBatch8bNK.lean").write_text(b2)
        (out / "MonoIso8NK.lean").write_text(mi)
        print(
            f"Wrote IsoEngine8NK ({len(eng.splitlines())}L), "
            f"IsoBatch8aNK ({len(b1.splitlines())}L), "
            f"IsoBatch8bNK ({len(b2.splitlines())}L), "
            f"MonoIso8NK ({len(mi.splitlines())}L)"
        )


if __name__ == "__main__":
    main()
