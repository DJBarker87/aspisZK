import IsoBase8
import nkwallet.join.SplitEquivNK
import nkwallet.join.WorkerParityNK
import nkwallet.join.ProverParityNK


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

namespace V2.ClientProof.Iso8NK.Engine
open Lean Meta Elab Command
open V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8 V2.ClientProof.Iso8NK

/-! ## Helpers for building And-chains (for struct relations) -/

def mkAndChain (props : Array Expr) : Expr :=
  if props.isEmpty then mkConst ``True
  else
    props.foldr (init := props.back!) (start := props.size - 1) (stop := 0) fun p acc =>
      mkApp2 (mkConst ``And) p acc

def mkAndIntroChain (proofs : Array Expr) : MetaM Expr := do
  if proofs.isEmpty then return mkConst ``True.intro
  let mut acc := proofs.back!
  for i in [0 : proofs.size - 1] do
    let idx := proofs.size - 2 - i
    acc ← mkAppM ``And.intro #[proofs[idx]!, acc]
  return acc

def mkAndProj (h : Expr) (idx total : Nat) : MetaM Expr := do
  if total == 0 then throwError "mkAndProj: empty"
  let mut cur := h
  for _ in [0 : idx] do
    cur ← mkAppM ``And.right #[cur]
  if idx + 1 < total then
    cur ← mkAppM ``And.left #[cur]
  return cur

/-! ## Name Pairing between Client and Prover Translations -/

def renameOverrides : List (String × String) := [
  ("f5w24_prover.ProverSessionC1.start_attempt_loop", "f5w24_prover.prove_f5w24_attempt_loop"),
  ("f5w24_prover.ProverSessionC1.start_attempt_loop.body", "f5w24_prover.prove_f5w24_attempt_loop.body"),
  ("f5w24_prover.ProverSessionC1.start_attempt.closure_1", "f5w24_prover.prove_f5w24_attempt.closure_1"),
  ("f5w24_prover.ProverSessionC1.start_attempt.closure_2", "f5w24_prover.prove_f5w24_attempt.closure_2"),
  ("f5w24_prover.ProverSessionC1.start_attempt.closure_3", "f5w24_prover.prove_f5w24_attempt.closure_3"),
  ("f5w24_prover.ProverSessionC1.start_attempt.closure_4", "f5w24_prover.prove_f5w24_attempt.closure_4")
]

def applyOverrides (rest : String) : String :=
  renameOverrides.foldl (init := rest) fun acc (a, b) =>
    if acc == a || acc.startsWith (a ++ ".") then
      b ++ (acc.drop a.length).toString
    else acc

def pairName (cName : Name) : MetaM (Option Name) := do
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
  s.startsWith "ClientHash.AspisV2Client." || s.startsWith "AspisV2Client."

/-! ## Engine State and Context -/

structure Ctx where
  agree : Expr
  vars : Array (FVarId × Expr × Expr) := #[]     -- fvar1 ↦ (e2, eR)
  propVars : Array (FVarId × Expr) := #[]        -- h1 ↦ h2
  lenProof? : Option Expr := none                -- proof that len1 = 256#usize ∨ len1 = 1024#usize

def Ctx.findVar? (ctx : Ctx) (id : FVarId) : Option (Expr × Expr) :=
  ctx.vars.findSome? fun (k, e2, eR) => if k == id then some (e2, eR) else none

def Ctx.findProp? (ctx : Ctx) (id : FVarId) : Option Expr :=
  ctx.propVars.findSome? fun (k, h2) => if k == id then some h2 else none

structure IsoState where
  indRels : NameMap Name := {}
  proved : NameMap Name := {}

abbrev IsoM := StateT IsoState MetaM

/-! ## Base Eq-Type Detection -/

def eqBaseHeads : List Name := [
  ``Aeneas.Std.U8, ``Aeneas.Std.U16, ``Aeneas.Std.U32, ``Aeneas.Std.U64,
  ``Aeneas.Std.Usize, ``Aeneas.Std.I32, ``Aeneas.Std.Isize,
  ``Aeneas.Std.UScalar, ``Aeneas.Std.IScalar,
  ``Bool, ``Nat, ``Int, ``Unit, ``PUnit, ``Aeneas.Std.Never,
  ``Ordering, ``String, ``Char, ``BitVec, ``Fin,
  ``Aeneas.Std.alloc.alloc.Global,
  ``Aeneas.Std.Error,
  ``Aeneas.Std.UScalarTy,
  ``Aeneas.Std.IScalarTy,
  ``Aeneas.Std.Mutability,
  ``Aeneas.Std.core.array.TryFromSliceError,
  ``Aeneas.Std.core.fmt.Formatter,
  ``Aeneas.Std.core.fmt.Error,
  ``Aeneas.Std.Dyn,
  ``AspisV2Client.aspis_core.field.M31,
  ``AspisV2Prover.aspis_core.field.M31
]

def isEqBaseHead (n : Name) : Bool :=
  eqBaseHeads.contains n

/-! ## Unified External Fast-Path (Zero CrossTypeParametricity) -/

def isUnifiedWrapper (c : Name) : Bool :=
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
  ].contains c

def isUnifiedAbbrev (c : Name) : Bool :=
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
    ``AspisV2Client.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
    ``AspisV2Client.alloc.vec.Vec.try_reserve_exact,
    ``AspisV2Client.core.iter.traits.iterator.Iterator.any.default,
    ``AspisV2Client.core.slice.Slice.sort_unstable,
    ``AspisV2Client.alloc.vec.Vec.dedup,
    ``AspisV2Client.Pair.Insts.CoreCmpPartialEqPair.eq,
    ``AspisV2Client.Pair.Insts.CoreCmpPartialEqPair.ne,
    ``AspisV2Client.Pair.Insts.CoreCmpPartialOrdPair.partial_cmp,
    ``AspisV2Client.Pair.Insts.CoreCmpPartialOrdPair.lt,
    ``AspisV2Client.Pair.Insts.CoreCmpOrd.cmp,
    ``AspisV2Client.Array.Insts.CoreCmpPartialOrdArray.partial_cmp,
    ``AspisV2Client.Array.Insts.CoreCmpPartialOrdArray.lt,
    ``AspisV2Client.Array.Insts.CoreCmpOrd.cmp,
    ``AspisV2Client.core.ops.range.Range.contains,
    ``AspisV2Client.alloc.vec.Vec.into_boxed_slice,
    ``AspisV2Client.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
    ``AspisV2Client.Box.Insts.CoreFmtDebug.fmt,
    ``AspisV2Client.Slice.Insts.CoreFmtDebug.fmt,
    ``AspisV2Client.alloc.vec.Vec.truncate,
    ``AspisV2Client.alloc.vec.Vec.clear
  ].contains c

def dictEqLemma? (a1 a2 : Expr) : Option Name :=
  match a1.getAppFn, a2.getAppFn with
  | .const ``AspisV2Client.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool _,
    .const ``AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool _ =>
    some ``V2.ClientProof.Iso8.is_partial_bit_cell_fnMut_eq
  | .const ``AspisV2Client.Pair.Insts.CoreCmpOrd _,
    .const ``AspisV2Prover.Pair.Insts.CoreCmpOrd _ =>
    some ``V2.ClientProof.Iso8.pair_array_u8_ord_eq
  | .const ``AspisV2Client.Array.Insts.CoreCmpOrd _,
    .const ``AspisV2Prover.Array.Insts.CoreCmpOrd _ =>
    some ``V2.ClientProof.Iso8.array_u8_ord_eq
  | .const ``AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug _,
    .const ``AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug _ =>
    some ``V2.ClientProof.Iso8.m31_debug_eq
  | .const ``AspisV2ClientPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool _,
    .const ``AspisV2ProverPin8.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool _ =>
    some ``V2.ClientProof.Iso8NK.is_partial_bit_cell_fnMut_eq_nk
  | .const ``AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreFmtDebug _,
    .const ``AspisV2ProverPin8.aspis_core.field.M31.Insts.CoreFmtDebug _ =>
    some ``V2.ClientProof.Iso8NK.m31_debug_eq_nk
  | _, _ => none

def isSharedLenLoop (c : Name) : Bool :=
  let s := c.toString
  s.endsWith "f5w24_prover.commit_c1_f5_loop0" ||
  s.endsWith "f5w24_prover.commit_c1_f5_loop0.body" ||
  s.endsWith "f5w24_prover.commit_c2_f5_loop0" ||
  s.endsWith "f5w24_prover.commit_c2_f5_loop0.body" ||
  s.endsWith "f5w24_prover.commit_folded_g_loop0" ||
  s.endsWith "f5w24_prover.commit_folded_g_loop0.body"

def isVecCM31 (e : Expr) : Bool :=
  e.isAppOfArity ``Aeneas.Std.alloc.vec.Vec 1 &&
    e.appArg!.isConstOf ``AspisV2Client.aspis_core.field.CM31

def agreementField? (_cName : Name) : Option Name := none

/-! ## Primitive Lemma Lookup Table -/

def primRelLemma? (n : Name) : Option Name :=
  match n with
  | ``AspisV2Client.core.mem.drop => some ``V2.ClientProof.Iso8.rel_drop_proved
  | ``AspisV2Client.core.result.Result.is_err => some ``V2.ClientProof.Iso8.rel_result_is_err
  | ``AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitTry.branch => some ``V2.ClientProof.Iso8.rel_option_branch
  | ``AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual => some ``V2.ClientProof.Iso8.rel_option_from_residual
  | ``AspisV2Client.Slice.Insts.CoreCmpPartialEqArray.ne => some ``V2.ClientProof.Iso8.rel_slice_ne_array
  | ``AspisV2Client.core.slice.Slice.as_chunks => some ``V2.ClientProof.Iso8.rel_slice_as_chunks
  | ``AspisV2Client.core.num.U32.reverse_bits => some ``V2.ClientProof.Iso8.rel_u32_reverse_bits
  | ``AspisV2Client.core.num.U8.reverse_bits => some ``V2.ClientProof.Iso8.rel_u8_reverse_bits
  | ``_root_.core.mem.drop => some ``V2.ClientProof.Iso8.rel_drop_proved
  | ``_root_.core.result.Result.is_err => some ``V2.ClientProof.Iso8.rel_result_is_err
  | ``_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch => some ``V2.ClientProof.Iso8.rel_option_branch
  | ``_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual => some ``V2.ClientProof.Iso8.rel_option_from_residual
  | ``_root_.Slice.Insts.CoreCmpPartialEqArray.ne => some ``V2.ClientProof.Iso8.rel_slice_ne_array
  | ``_root_.core.slice.Slice.as_chunks => some ``V2.ClientProof.Iso8.rel_slice_as_chunks
  | ``_root_.core.num.U32.reverse_bits => some ``V2.ClientProof.Iso8.rel_u32_reverse_bits
  | ``_root_.core.num.U8.reverse_bits => some ``V2.ClientProof.Iso8.rel_u8_reverse_bits
  | ``Aeneas.Std.Result.ok => some ``V2.ClientProof.Iso.rel_Result_ok
  | ``Aeneas.Std.Result.fail => some ``V2.ClientProof.Iso.rel_Result_fail
  | ``Aeneas.Std.lift => some ``V2.ClientProof.Iso.rel_lift
  | ``Aeneas.Std.bind => some ``V2.ClientProof.Iso.rel_bind
  | ``Aeneas.Std.loop => some ``V2.ClientProof.Iso.rel_loop
  | ``Aeneas.Std.massert => some ``V2.ClientProof.Iso.relResult_massert
  | ``Aeneas.Std.uncurry => some ``V2.ClientProof.Iso.rel_uncurry_prim
  | ``Prod.mk => some ``V2.ClientProof.Iso.rel_Prod_mk
  | ``Subtype.mk => some ``V2.ClientProof.Iso.rel_Subtype_mk
  | ``Option.none => some ``V2.ClientProof.Iso.rel_Option_none
  | ``Option.some => some ``V2.ClientProof.Iso.rel_Option_some
  | ``List.nil => some ``V2.ClientProof.Iso.rel_List_nil
  | ``List.cons => some ``V2.ClientProof.Iso.rel_List_cons
  | ``Aeneas.Std.core.result.Result.Ok => some ``V2.ClientProof.Iso.rel_CoreResult_Ok
  | ``Aeneas.Std.core.result.Result.Err => some ``V2.ClientProof.Iso.rel_CoreResult_Err
  | ``Aeneas.Std.core.ops.control_flow.ControlFlow.Break => some ``V2.ClientProof.Iso.rel_CoreCF_Break
  | ``Aeneas.Std.core.ops.control_flow.ControlFlow.Continue => some ``V2.ClientProof.Iso.rel_CoreCF_Continue
  | ``Aeneas.Std.ControlFlow.cont => some ``V2.ClientProof.Iso.rel_LoopCF_cont
  | ``Aeneas.Std.ControlFlow.done => some ``V2.ClientProof.Iso.rel_LoopCF_done
  | ``Aeneas.Std.core.ops.range.Range.mk => some ``V2.ClientProof.Iso.rel_Range_mk
  | ``Aeneas.Std.core.ops.range.RangeFrom.mk => some ``V2.ClientProof.Iso.rel_RangeFrom_mk
  | ``Aeneas.Std.core.ops.range.RangeTo.mk => some ``V2.ClientProof.Iso.rel_RangeTo_mk
  | ``Aeneas.Std.Array.empty => some ``V2.ClientProof.Iso.rel_Array_empty
  | ``Aeneas.Std.Array.make => some ``V2.ClientProof.Iso.rel_Array_make
  | ``Aeneas.Std.Array.repeat => some ``V2.ClientProof.Iso.rel_Array_repeat
  | ``Aeneas.Std.Array.to_slice => some ``V2.ClientProof.Iso.rel_Array_to_slice
  | ``Aeneas.Std.Array.to_slice_mut => some ``V2.ClientProof.Iso.rel_Array_to_slice_mut
  | ``Aeneas.Std.Array.index_usize => some ``V2.ClientProof.Iso.rel_Array_index_usize
  | ``Aeneas.Std.Array.index_mut_usize => some ``V2.ClientProof.Iso.rel_Array_index_mut_usize
  | ``Aeneas.Std.Array.update => some ``V2.ClientProof.Iso.rel_Array_update
  | ``Aeneas.Std.core.array.CloneArray.clone => some ``V2.ClientProof.Iso.rel_core_array_CloneArray_clone
  | ``Aeneas.Std.core.array.TryFromArrayCopySlice.try_from => some ``V2.ClientProof.Iso.rel_TryFromArrayCopySlice
  | ``Aeneas.Std.core.array.TryFromSharedArraySlice.try_from => some ``V2.ClientProof.Iso.rel_TryFromSharedArraySlice
  | ``Aeneas.Std.core.array.TryFromMutArraySlice.try_from => some ``V2.ClientProof.Iso.rel_TryFromMutArraySlice
  | ``Aeneas.Std.core.array.from_fn => some ``V2.ClientProof.Iso.rel_core_array_from_fn
  | ``Aeneas.Std.core.array.equality.PartialEqArray.eq => some ``V2.ClientProof.Iso.rel_PartialEqArray_eq
  | ``Aeneas.Std.core.array.equality.PartialEqArray.ne => some ``V2.ClientProof.Iso.rel_PartialEqArray_ne
  | ``Aeneas.Std.Slice.len => some ``V2.ClientProof.Iso.rel_Slice_len
  | ``Aeneas.Std.Slice.index_usize => some ``V2.ClientProof.Iso.rel_Slice_index_usize
  | ``Aeneas.Std.Slice.update => some ``V2.ClientProof.Iso.rel_Slice_update
  | ``Aeneas.Std.alloc.slice.Slice.into_vec => some ``V2.ClientProof.Iso.rel_Slice_into_vec
  | ``Aeneas.Std.alloc.slice.Slice.to_vec => some ``V2.ClientProof.Iso.rel_Slice_to_vec
  | ``Aeneas.Std.core.slice.Slice.copy_from_slice => some ``V2.ClientProof.Iso.rel_Slice_copy_from_slice
  | ``Aeneas.Std.core.slice.Slice.fill => some ``V2.ClientProof.Iso.rel_Slice_fill
  | ``Aeneas.Std.core.slice.Slice.is_empty => some ``V2.ClientProof.Iso.rel_Slice_is_empty
  | ``Aeneas.Std.core.slice.Slice.swap => some ``V2.ClientProof.Iso.rel_Slice_swap
  | ``Aeneas.Std.core.slice.Slice.chunks_exact => some ``V2.ClientProof.Iso.rel_Slice_chunks_exact
  | ``Aeneas.Std.alloc.vec.Vec.with_capacity => some ``V2.ClientProof.Iso.rel_Vec_with_capacity
  | ``Aeneas.Std.alloc.vec.Vec.new => some ``V2.ClientProof.Iso.rel_Vec_new
  | ``Aeneas.Std.alloc.vec.Vec.len => some ``V2.ClientProof.Iso.rel_Vec_len
  | ``Aeneas.Std.alloc.vec.Vec.deref => some ``V2.ClientProof.Iso.rel_Vec_deref
  | ``Aeneas.Std.alloc.vec.Vec.deref_mut => some ``V2.ClientProof.Iso.rel_Vec_deref_mut
  | ``Aeneas.Std.alloc.vec.Vec.push => some ``V2.ClientProof.Iso.rel_Vec_push
  | ``Aeneas.Std.alloc.vec.Vec.extend_from_slice => some ``V2.ClientProof.Iso.rel_Vec_extend_from_slice
  | ``Aeneas.Std.alloc.vec.Vec.resize => some ``V2.ClientProof.Iso.rel_Vec_resize
  | ``Aeneas.Std.alloc.vec.from_elem => some ``V2.ClientProof.Iso.rel_vec_from_elem
  | ``Aeneas.Std.alloc.vec.CloneVec.clone => some ``V2.ClientProof.Iso.rel_CloneVec_clone
  | ``Aeneas.Std.core.iter.range.IteratorRange.next => some ``V2.ClientProof.Iso.rel_IteratorRange_next
  | ``Aeneas.Std.core.slice.iter.IteratorChunksExact.next => some ``V2.ClientProof.Iso.rel_IteratorChunksExact_next
  | ``Aeneas.Std.core.slice.iter.IteratorSliceIter.next => some ``V2.ClientProof.Iso.rel_IteratorSliceIter_next
  | ``Aeneas.Std.core.slice.iter.IteratorIterMut.next => some ``V2.ClientProof.Iso.rel_IteratorIterMut_next
  | ``Aeneas.Std.SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter =>
    some ``V2.ClientProof.Iso.rel_SharedArray_into_iter
  | ``Aeneas.Std.SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter =>
    some ``V2.ClientProof.Iso.rel_SharedSlice_into_iter
  | ``Aeneas.Std.MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter =>
    some ``V2.ClientProof.Iso.rel_MutAArray_into_iter
  | ``Aeneas.Std.core.slice.index.SliceIndexUsizeSlice => some ``V2.ClientProof.Iso.rel_SliceIndexUsizeSlice
  | ``Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice => some ``V2.ClientProof.Iso.rel_SliceIndexRangeUsizeSlice
  | ``Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice => some ``V2.ClientProof.Iso.rel_SliceIndexRangeFromUsizeSlice
  | ``Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice => some ``V2.ClientProof.Iso.rel_SliceIndexRangeToUsizeSlice
  | ``Aeneas.Std.alloc.vec.Vec.index => some ``V2.ClientProof.Iso.rel_Vec_index
  | ``Aeneas.Std.alloc.vec.Vec.index_mut => some ``V2.ClientProof.Iso.rel_Vec_index_mut
  | ``Aeneas.Std.core.array.Array.index => some ``V2.ClientProof.Iso.rel_core_array_Array_index
  | ``Aeneas.Std.core.array.Array.index_mut => some ``V2.ClientProof.Iso.rel_core_array_Array_index_mut
  | ``Aeneas.Std.core.slice.index.Slice.index => some ``V2.ClientProof.Iso.rel_Slice_index
  | ``Aeneas.Std.core.slice.index.Slice.index_mut => some ``V2.ClientProof.Iso.rel_Slice_index_mut
  | ``Aeneas.Std.core.slice.Slice.get => some ``V2.ClientProof.Iso.rel_Slice_get
  | ``Aeneas.Std.core.ops.index.IndexSlice => some ``V2.ClientProof.Iso.rel_IndexSlice
  | ``Aeneas.Std.core.ops.index.IndexMutSlice => some ``V2.ClientProof.Iso.rel_IndexMutSlice
  | ``Aeneas.Std.core.ops.range.RangeInclusive.new => some ``V2.ClientProof.Iso.rel_RangeInclusive_new
  | ``Aeneas.Std.core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next =>
    some ``V2.ClientProof.Iso.rel_RangeInclusive_next
  | ``Aeneas.Std.core.iter.adapters.enumerate.IteratorEnumerate.next =>
    some ``V2.ClientProof.Iso.rel_IteratorEnumerate_next
  | ``Aeneas.Std.core.iter.traits.iterator.Iterator.enumerate.trait_default =>
    some ``V2.ClientProof.Iso.rel_Iterator_enumerate_trait_default
  | ``Aeneas.Std.core.option.Option.expect => some ``V2.ClientProof.Iso.rel_Option_expect
  | ``Aeneas.Std.core.option.Option.unwrap => some ``V2.ClientProof.Iso.rel_Option_unwrap
  | ``Aeneas.Std.core.option.Option.is_some => some ``V2.ClientProof.Iso.rel_Option_is_some
  | ``Aeneas.Std.core.option.Option.is_none => some ``V2.ClientProof.Iso.rel_Option_is_none
  | ``Aeneas.Std.core.result.Result.map => some ``V2.ClientProof.Iso.rel_Result_map
  | ``Aeneas.Std.core.result.Result.map_err => some ``V2.ClientProof.Iso.rel_Result_map_err
  | ``Aeneas.Std.core.result.Result.unwrap => some ``V2.ClientProof.Iso.rel_Result_unwrap
  | ``Aeneas.Std.core.result.Result.unwrap.mut => some ``V2.ClientProof.Iso.rel_Result_unwrap_mut
  | ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch => some ``V2.ClientProof.Iso.rel_Result_branch
  | ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual =>
    some ``V2.ClientProof.Iso.rel_Result_from_residual
  | ``Aeneas.Std.core.cmp.min => some ``V2.ClientProof.Iso.rel_cmp_min
  | ``Aeneas.Std.core.cmp.Ord.min.default => some ``V2.ClientProof.Iso.rel_Ord_min_default
  | ``Aeneas.Std.core.cmp.PartialEq.ne.default => some ``V2.ClientProof.Iso.rel_PartialEq_ne_default
  | ``Aeneas.Std.core.cmp.PartialEq.ne.trait_default => some ``V2.ClientProof.Iso.rel_PartialEq_ne_trait_default
  | ``Aeneas.Std.core.cmp.PartialOrd.le_body => some ``V2.ClientProof.Iso.rel_PartialOrd_le_body
  | ``Aeneas.Std.core.cmp.PartialOrd.gt_body => some ``V2.ClientProof.Iso.rel_PartialOrd_gt_body
  | ``Aeneas.Std.core.cmp.PartialOrd.ge_body => some ``V2.ClientProof.Iso.rel_PartialOrd_ge_body
  | ``Aeneas.Std.core.cmp.Ord.max_body => some ``V2.ClientProof.Iso.rel_Ord_max_body
  | ``Aeneas.Std.core.cmp.Ord.clamp_body => some ``V2.ClientProof.Iso.rel_Ord_clamp_body
  | ``Aeneas.Std.core.fmt.DebugShared => some ``V2.ClientProof.Iso.rel_DebugShared
  | ``Aeneas.Std.core.convert.FromSame => some ``V2.ClientProof.Iso.rel_FromSame
  | ``Aeneas.Std.Array.Insts.CoreConvertAsRefSlice => some ``V2.ClientProof.Iso.rel_Array_AsRefSlice
  | ``Aeneas.Std.Array.Insts.CoreFmtDebug => some ``V2.ClientProof.Iso.rel_Array_Debug
  | ``Aeneas.Std.Array.Insts.CoreMarkerCopy => some ``V2.ClientProof.Iso.rel_Array_Copy
  | ``Aeneas.Std.core.clone.CloneArray => some ``V2.ClientProof.Iso.rel_CloneArray
  | ``Aeneas.Std.core.clone.CloneallocvecVec => some ``V2.ClientProof.Iso.rel_CloneallocvecVec
  | ``Aeneas.Std.core.iter.traits.iterator.IteratorRange => some ``V2.ClientProof.Iso.rel_IteratorRange
  | ``Aeneas.Std.core.iter.traits.iterator.IteratorChunksExact => some ``V2.ClientProof.Iso.rel_IteratorChunksExact
  | _ => none

def stdStructFields? (s : Name) : Option Nat :=
  match s with
  | ``Aeneas.Std.core.clone.Clone => some 2
  | ``Aeneas.Std.core.marker.Copy => some 1
  | ``Aeneas.Std.core.cmp.PartialEq => some 2
  | ``Aeneas.Std.core.cmp.Eq => some 2
  | ``Aeneas.Std.core.cmp.PartialOrd => some 6
  | ``Aeneas.Std.core.cmp.Ord => some 6
  | ``Aeneas.Std.core.fmt.Debug => some 1
  | ``Aeneas.Std.core.ops.function.FnOnce => some 1
  | ``Aeneas.Std.core.ops.function.FnMut => some 2
  | ``Aeneas.Std.core.ops.function.Fn => some 2
  | ``Aeneas.Std.core.iter.traits.iterator.Iterator => some 4
  | ``Aeneas.Std.core.convert.From => some 1
  | ``Aeneas.Std.core.convert.AsRef => some 1
  | ``Aeneas.Std.core.ops.index.Index => some 1
  | ``Aeneas.Std.core.ops.index.IndexMut => some 2
  | ``Aeneas.Std.core.slice.index.SliceIndex => some 6
  | ``Aeneas.Std.core.iter.range.Step => some 5
  | ``Aeneas.Std.core.default.Default => some 1
  | ``Aeneas.Std.core.ops.range.Range => some 2
  | ``Aeneas.Std.core.ops.range.RangeFrom => some 1
  | ``Aeneas.Std.core.ops.range.RangeTo => some 1
  | ``Aeneas.Std.core.ops.range.RangeInclusive => some 3
  | ``Aeneas.Std.core.slice.iter.ChunksExact => some 2
  | ``Aeneas.Std.core.slice.iter.Iter => some 2
  | ``Aeneas.Std.core.slice.iter.IterMut => some 2
  | ``Aeneas.Std.core.iter.adapters.enumerate.Enumerate => some 2
  | ``Aeneas.Std.core.iter.adapters.step_by.StepBy => some 2
  | ``Aeneas.Std.core.iter.adapters.take.Take => some 2
  | ``AspisV2Client.zeroize.Zeroize => some 1
  | ``AspisV2Client.zeroize.DefaultIsZeroes => some 2
  | ``AspisV2Client.core.alloc.AllocatorClone => some 1
  | _ => none

/-! ## Relation Type Synthesis (`relType`) & Inductive Relation Generator (`ensureIndRel`) -/

def isTypeSort (e : Expr) : MetaM Bool := do
  let w ← whnf e
  return match w with
  | .sort (.succ _) => true
  | _ => false

def isPropSort (e : Expr) : MetaM Bool := do
  let w ← whnf e
  return match w with
  | .sort .zero => true
  | _ => false

mutual

partial def ensureIndRel (cInd pInd : Name) : IsoM Name := do
  if let some rName := (← get).indRels.find? cInd then
    return rName
  let relName := `V2.ClientProof.Iso8NK.GenRel8NK ++ cInd
  if (← getEnv).contains relName then
    modify fun st => { st with indRels := st.indRels.insert cInd relName }
    return relName
  let env ← getEnv
  let some (.inductInfo cInfo) := env.find? cInd | throwError "ensureIndRel: not induct {cInd}"
  let some (.inductInfo pInfo) := env.find? pInd | throwError "ensureIndRel: not induct {pInd}"
  if cInfo.numIndices != 0 || cInfo.isRec then
    throwError "ensureIndRel: unsupported inductive {cInd}"
  -- Instantiate all translated inductive relations at Type 0 (all Rust types live in Type 0)
  let cLvls := cInfo.levelParams.map fun _ => Level.zero
  let pLvls := pInfo.levelParams.map fun _ => Level.zero
  let allLvlParams : List Name := []
  -- Handle 0 or 1 type params (all 56 reachable inductives have numParams <= 1)
  let buildWithParams (k : Array Expr → Array Expr → Ctx → IsoM Expr) : IsoM (Expr × Expr) := do
    if cInfo.numParams == 0 then
      let cTy := mkConst cInd cLvls
      let pTy := mkConst pInd pLvls
      let emptyCtx : Ctx := { agree := mkConst ``True.intro }
      let body ← k #[] #[] emptyCtx
      let ty ← mkArrow cTy (← mkArrow pTy (mkSort .zero))
      return (ty, body)
    else if cInfo.numParams == 1 then
      let u1 := cLvls[0]!
      let u2 := pLvls[0]!
      withLocalDeclD `A1 (mkSort (.succ u1)) fun a1 =>
      withLocalDeclD `A2 (mkSort (.succ u2)) fun a2 => do
      let rTy ← mkArrow a1 (← mkArrow a2 (mkSort .zero))
      withLocalDeclD `RA rTy fun rA => do
      let ctx : Ctx := { agree := mkConst ``True.intro, vars := #[(a1.fvarId!, a2, rA)] }
      let body ← k #[a1] #[a2] ctx
      let cTy := mkApp (mkConst cInd cLvls) a1
      let pTy := mkApp (mkConst pInd pLvls) a2
      let retTy ← mkArrow cTy (← mkArrow pTy (mkSort .zero))
      let fullTy ← mkForallFVars #[a1, a2, rA] retTy
      let fullBody ← mkLambdaFVars #[a1, a2, rA] body
      return (fullTy, fullBody)
    else
      throwError "ensureIndRel: >1 params on {cInd}"
  let (fullTy, fullBody) ← buildWithParams fun cParams pParams ctx => do
    let cTy := mkAppN (mkConst cInd cLvls) cParams
    let pTy := mkAppN (mkConst pInd pLvls) pParams
    withLocalDeclD `x1 cTy fun x1 =>
    withLocalDeclD `x2 pTy fun x2 => do
    if cInfo.ctors.length == 1 then
      -- Structure: conjunction of field relations using Expr.proj
      let cCtor := cInfo.ctors[0]!
      let pCtor := pInfo.ctors[0]!
      let some (.ctorInfo cCi) := env.find? cCtor | throwError "missing ctor"
      let some (.ctorInfo pCi) := env.find? pCtor | throwError "missing ctor"
      let cCtorTy := cCi.type.instantiateLevelParams cCi.levelParams cLvls
      let pCtorTy := pCi.type.instantiateLevelParams pCi.levelParams pLvls
      let cCtorTy ← instantiateForall cCtorTy cParams
      let pCtorTy ← instantiateForall pCtorTy pParams
      let mut ct1 := cCtorTy
      let mut ct2 := pCtorTy
      let mut props : Array Expr := #[]
      for idx in [0 : cCi.numFields] do
        let .forallE _ d1 b1 _ := ct1 | throwError "expected forall in ctor {cCtor}"
        let .forallE _ d2 b2 _ := ct2 | throwError "expected forall in ctor {pCtor}"
        let rel ← relType ctx d1 d2
        let f1 := Expr.proj cInd idx x1
        let f2 := Expr.proj pInd idx x2
        props := props.push (mkApp2 rel f1 f2)
        ct1 := b1.instantiate1 f1
        ct2 := b2.instantiate1 f2
      if cInd == ``AspisV2Client.f5w24_prover.SharedLoPoints then
        let lenF := Expr.proj cInd 0 x1
        let cond := mkApp (mkConst ``V2.ClientProof.Iso8.SharedLenValid) lenF
        props := props.push cond
      let body := mkAndChain props
      mkLambdaFVars #[x1, x2] body
    else
      -- Multi-constructor enum (numParams == 0)
      let motive1 ← mkLambdaFVars #[x1] (mkSort .zero)
      let motive2 ← mkLambdaFVars #[x2] (mkSort .zero)
      let mut outerAlts : Array Expr := #[]
      for i in [0 : cInfo.ctors.length] do
        let cCtor := cInfo.ctors[i]!
        let some (.ctorInfo cCi) := env.find? cCtor | throwError "missing ctor"
        let cCtorTy := cCi.type.instantiateLevelParams cCi.levelParams cLvls
        let outerAlt ← forallTelescope cCtorTy fun cFields _ => do
          let mut innerAlts : Array Expr := #[]
          for j in [0 : pInfo.ctors.length] do
            let pCtor := pInfo.ctors[j]!
            let some (.ctorInfo pCi) := env.find? pCtor | throwError "missing ctor"
            let pCtorTy := pCi.type.instantiateLevelParams pCi.levelParams pLvls
            let innerAlt ← forallTelescope pCtorTy fun pFields _ => do
              if i != j then
                mkLambdaFVars pFields (mkConst ``False)
              else
                let mut props : Array Expr := #[]
                for k in [0 : cFields.size] do
                  let d1 ← inferType cFields[k]!
                  let d2 ← inferType pFields[k]!
                  let rel ← relType ctx d1 d2
                  props := props.push (mkApp2 rel cFields[k]! pFields[k]!)
                mkLambdaFVars pFields (mkAndChain props)
            innerAlts := innerAlts.push innerAlt
          let innerMatch := mkAppN (mkConst (pInd ++ `casesOn) ([Level.succ .zero] ++ pLvls)) (#[motive2, x2] ++ innerAlts)
          mkLambdaFVars cFields innerMatch
        outerAlts := outerAlts.push outerAlt
      let outerMatch := mkAppN (mkConst (cInd ++ `casesOn) ([Level.succ .zero] ++ cLvls)) (#[motive1, x1] ++ outerAlts)
      mkLambdaFVars #[x1, x2] outerMatch
  addDecl (.defnDecl ⟨⟨relName, allLvlParams, fullTy⟩, fullBody, .abbrev, .safe, [relName]⟩)
  modify fun st => { st with indRels := st.indRels.insert cInd relName }
  return relName

partial def betaClean (e : Expr) : Expr :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  if fn.isLambda && e.isApp then betaClean (fn.beta e.getAppArgs)
  else e

partial def relType (ctx : Ctx) (t1 t2 : Expr) : IsoM Expr := do
  let t1 := betaClean t1
  let t2 := betaClean t2
  -- If t1 is a Prop (a proof type like `a = b` or `l.length = n`), proofs are irrelevant
  if ← isProp t1 then
    return ← withLocalDeclD `h1 t1 fun h1 => withLocalDeclD `h2 t2 fun h2 =>
      mkLambdaFVars #[h1, h2] (mkConst ``True)
  -- Check fvar (type parameter)
  if let .fvar id1 := t1 then
    if let some (_, rT) := ctx.findVar? id1 then
      return rT
  -- Check forallE (function / polymorphic type)
  if let (.forallE n1 d1 b1 _, .forallE n2 d2 b2 _) := (t1, t2) then
    if ← isTypeSort d1 then
      return ←
        withLocalDeclD `f1 t1 fun f1 =>
        withLocalDeclD `f2 t2 fun f2 =>
        withLocalDeclD n1 d1 fun a1 =>
        withLocalDeclD n2 d2 fun a2 => do
        let rTy ← mkArrow a1 (← mkArrow a2 (mkSort .zero))
        withLocalDeclD `R rTy fun rA => do
        let ctx' := { ctx with vars := ctx.vars.push (a1.fvarId!, a2, rA) }
        let rb ← relType ctx' (b1.instantiate1 a1) (b2.instantiate1 a2)
        let body := mkApp2 rb (mkApp f1 a1) (mkApp f2 a2)
        let q ← mkForallFVars #[a1, a2, rA] body
        mkLambdaFVars #[f1, f2] q
    else if ← isPropSort d1 then
      return ←
        withLocalDeclD `f1 t1 fun f1 =>
        withLocalDeclD `f2 t2 fun f2 =>
        withLocalDeclD n1 d1 fun p1 =>
        withLocalDeclD n2 d2 fun p2 =>
        withLocalDeclD `hp (mkApp2 (mkConst ``Iff) p1 p2) fun hp => do
        let ctx' := { ctx with vars := ctx.vars.push (p1.fvarId!, p2, hp) }
        let rb ← relType ctx' (b1.instantiate1 p1) (b2.instantiate1 p2)
        let body := mkApp2 rb (mkApp f1 p1) (mkApp f2 p2)
        let q ← mkForallFVars #[p1, p2, hp] body
        mkLambdaFVars #[f1, f2] q
    else if ← isProp d1 then
      return ←
        withLocalDeclD `f1 t1 fun f1 =>
        withLocalDeclD `f2 t2 fun f2 =>
        withLocalDeclD n1 d1 fun h1 =>
        withLocalDeclD n2 d2 fun h2 => do
        let ctx' := { ctx with propVars := ctx.propVars.push (h1.fvarId!, h2) }
        let rb ← relType ctx' (b1.instantiate1 h1) (b2.instantiate1 h2)
        let body := mkApp2 rb (mkApp f1 h1) (mkApp f2 h2)
        let q ← mkForallFVars #[h1, h2] body
        mkLambdaFVars #[f1, f2] q
    else
      return ←
        withLocalDeclD `f1 t1 fun f1 =>
        withLocalDeclD `f2 t2 fun f2 =>
        withLocalDeclD n1 d1 fun x1 =>
        withLocalDeclD n2 d2 fun x2 => do
        let rD ← relType ctx d1 d2
        withLocalDeclD `h (mkApp2 rD x1 x2) fun hx => do
        let ctx' := { ctx with vars := ctx.vars.push (x1.fvarId!, x2, hx) }
        let rb ← relType ctx' (b1.instantiate1 x1) (b2.instantiate1 x2)
        let body := mkApp2 rb (mkApp f1 x1) (mkApp f2 x2)
        let q ← mkForallFVars #[x1, x2, hx] body
        mkLambdaFVars #[f1, f2] q
  -- Decompose app
  let fn1 := t1.getAppFn
  let args1 := t1.getAppArgs
  let fn2 := t2.getAppFn
  let args2 := t2.getAppArgs
  let .const c1 us1 := fn1 | throwError "relType: unexpected LHS type {t1}"
  let .const c2 us2 := fn2 | throwError "relType: unexpected RHS type {t2}"
  -- Base Eq types
  if isEqBaseHead c1 then
    return mkApp (mkConst ``Eq [← getLevel t1]) t1
  -- Special opaque translated types
  match c1 with
  | ``AspisV2Client.zeroize.Zeroize =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelZeroize #[r]
  | ``AspisV2Client.zeroize.DefaultIsZeroes =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelDefaultIsZeroes #[r]
  | ``AspisV2Client.core.alloc.AllocatorClone =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelAllocClone #[r]
  | ``AspisV2Client.alloc.collections.TryReserveError
  | ``_root_.alloc.collections.TryReserveError =>
    return mkApp (mkConst ``Eq [.succ .zero]) (mkConst ``_root_.alloc.collections.TryReserveError)
  | ``AspisV2Client.zeroize.Zeroizing
  | ``_root_.zeroize.Zeroizing =>
    if ← withReducible (isDefEq args1[0]! args2[0]!) then
      return mkApp (mkConst ``Eq [← getLevel t1]) t1
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelZeroizing #[r]
  | ``AspisV2Client.alloc.collections.btree.set.BTreeSet
  | ``_root_.alloc.collections.btree.set.BTreeSet =>
    if (← withReducible (isDefEq args1[0]! args2[0]!)) && (← withReducible (isDefEq args1[1]! args2[1]!)) then
      return mkApp (mkConst ``Eq [← getLevel t1]) t1
    let rT ← relType ctx args1[0]! args2[0]!
    let rA ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelBTree #[rT, rA]
  -- Aeneas.Std parameterized types
  | ``Decidable =>
    let iffE := mkApp2 (mkConst ``Iff) args1[0]! args2[0]!
    return ← withLocalDeclD `d1 t1 fun d1 => withLocalDeclD `d2 t2 fun d2 => mkLambdaFVars #[d1, d2] iffE
  | ``Aeneas.Std.Result =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelResult #[r]
  | ``Aeneas.Std.core.result.Result =>
    let rT ← relType ctx args1[0]! args2[0]!
    let rE ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelCoreResult #[rT, rE]
  | ``Aeneas.Std.core.ops.control_flow.ControlFlow =>
    let rB ← relType ctx args1[0]! args2[0]!
    let rC ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelCoreCF #[rB, rC]
  | ``Aeneas.Std.ControlFlow =>
    let rA ← relType ctx args1[0]! args2[0]!
    let rB ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelLoopCF #[rA, rB]
  | ``Prod =>
    let rA ← relType ctx args1[0]! args2[0]!
    let rB ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelProd #[rA, rB]
  | ``Subtype =>
    let rA ← relType ctx args1[0]! args2[0]!
    return ← mkAppOptM ``RelSubtype #[some args1[0]!, some args2[0]!, some args1[1]!, some args2[1]!, some rA]
  | ``Option =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelOption #[r]
  | ``List =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelList #[r]
  | ``Aeneas.Std.Array =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppOptM ``RelArray #[some args1[0]!, some args2[0]!, some r, some args1[1]!, some args2[1]!]
  | ``Aeneas.Std.Slice =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelSlice #[r]
  | ``Aeneas.Std.alloc.vec.Vec =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelVec #[r]
  | ``Aeneas.Std.core.ops.range.Range =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelRange #[r]
  | ``Aeneas.Std.core.ops.range.RangeFrom =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelRangeFrom #[r]
  | ``Aeneas.Std.core.ops.range.RangeTo =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelRangeTo #[r]
  | ``Aeneas.Std.core.ops.range.RangeInclusive =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelRangeInclusive #[r]
  | ``Aeneas.Std.core.slice.iter.ChunksExact =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelChunksExact #[r]
  | ``Aeneas.Std.core.slice.iter.Iter =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelIter #[r]
  | ``Aeneas.Std.core.slice.iter.IterMut =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelIterMut #[r]
  | ``Aeneas.Std.core.iter.adapters.enumerate.Enumerate =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelEnumerate #[r]
  | ``Aeneas.Std.core.iter.adapters.step_by.StepBy =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelStepBy #[r]
  | ``Aeneas.Std.core.iter.adapters.take.Take =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelTake #[r]
  | ``Aeneas.Std.RawPtr =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppOptM ``RelRawPtr #[some args1[0]!, some args2[0]!, some args1[1]!, some r]
  | ``Aeneas.Std.core.clone.Clone =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelClone #[r]
  | ``Aeneas.Std.core.marker.Copy =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelCopy #[r]
  | ``Aeneas.Std.core.cmp.PartialEq =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelPartialEq #[r1, r2]
  | ``Aeneas.Std.core.cmp.Eq =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelEq #[r]
  | ``Aeneas.Std.core.cmp.PartialOrd =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelPartialOrd #[r1, r2]
  | ``Aeneas.Std.core.cmp.Ord =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelOrd #[r]
  | ``Aeneas.Std.core.fmt.Debug =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelDebug #[r]
  | ``Aeneas.Std.core.ops.function.FnOnce =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    let r3 ← relType ctx args1[2]! args2[2]!
    return ← mkAppM ``RelFnOnce #[r1, r2, r3]
  | ``Aeneas.Std.core.ops.function.FnMut =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    let r3 ← relType ctx args1[2]! args2[2]!
    return ← mkAppM ``RelFnMut #[r1, r2, r3]
  | ``Aeneas.Std.core.ops.function.Fn =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    let r3 ← relType ctx args1[2]! args2[2]!
    return ← mkAppM ``RelFn #[r1, r2, r3]
  | ``Aeneas.Std.core.iter.traits.iterator.Iterator =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelIterator #[r1, r2]
  | ``Aeneas.Std.core.convert.From =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelFrom #[r1, r2]
  | ``Aeneas.Std.core.convert.AsRef =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelAsRef #[r1, r2]
  | ``Aeneas.Std.core.ops.index.Index =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    let r3 ← relType ctx args1[2]! args2[2]!
    return ← mkAppM ``RelIndex #[r1, r2, r3]
  | ``Aeneas.Std.core.ops.index.IndexMut =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    let r3 ← relType ctx args1[2]! args2[2]!
    return ← mkAppM ``RelIndexMut #[r1, r2, r3]
  | ``Aeneas.Std.core.slice.index.SliceIndex =>
    let r1 ← relType ctx args1[0]! args2[0]!
    let r2 ← relType ctx args1[1]! args2[1]!
    let r3 ← relType ctx args1[2]! args2[2]!
    return ← mkAppM ``RelSliceIndex #[r1, r2, r3]
  | ``Aeneas.Std.core.iter.range.Step =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelStep #[r]
  | ``Aeneas.Std.core.default.Default =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelDefault #[r]
  | _ =>
    -- Check if c1 is a translated inductive
    let env ← getEnv
    match env.find? c1 with
    | some (.inductInfo _) =>
      if isClientDecl c1 then
        let relName ← ensureIndRel c1 c2
        let mut rApp := mkConst relName []
        for i in [0 : args1.size] do
          let rArg ← relType ctx args1[i]! args2[i]!
          rApp := mkApp3 rApp args1[i]! args2[i]! rArg
        return rApp
      else if c1 == c2 && args1.isEmpty then
        return mkApp (mkConst ``Eq [← getLevel t1]) t1
      else
        throwError "relType: unhandled inductive {c1}"
    | some (.defnInfo di) =>
      -- Unfold type alias (Quintic, Inputs, Block, ConstRawPtr, closure_*, etc.)
      let t1' := (di.value.instantiateLevelParams di.levelParams us1).beta args1
      let some (.defnInfo di2) := env.find? c2 | throwError "relType: RHS not defn {c2}"
      let t2' := (di2.value.instantiateLevelParams di2.levelParams us2).beta args2
      relType ctx t1' t2'
    | _ =>
      throwError "relType: unhandled type {t1} vs {t2}"

end

/-! ## Recursive Reflexivity (`∀ x, R x x`) and Equality Extraction (`R x y → x = y`) -/

partial def mkRelRefl? (rel : Expr) : IsoM (Option Expr) := do
  let fn := rel.getAppFn
  let args := rel.getAppArgs
  match fn with
  | .const ``Eq [u] =>
    let ty := args[0]!
    return some (← withLocalDeclD `x ty fun x => mkLambdaFVars #[x] (mkApp2 (mkConst ``Eq.refl [u]) ty x))
  | .const ``RelResult _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkRelRefl? args[2]! then
        return some (← mkAppM ``relResult_refl #[h])
  | .const ``RelOption _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkRelRefl? args[2]! then
        return some (← mkAppM ``relOption_refl #[h])
  | .const ``RelProd _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[2]! args[3]!) then
      if let some h1 ← mkRelRefl? args[4]! then
        if let some h2 ← mkRelRefl? args[5]! then
          return some (← mkAppM ``relProd_refl #[h1, h2])
  | .const ``RelSubtype _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[2]! args[3]!) then
      if let some h1 ← mkRelRefl? args[4]! then
        return some (← mkAppOptM ``relSubtype_refl #[some args[0]!, some args[2]!, some args[4]!, some h1])
  | .const ``RelCoreResult _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[2]! args[3]!) then
      if let some h1 ← mkRelRefl? args[4]! then
        if let some h2 ← mkRelRefl? args[5]! then
          return some (← mkAppM ``relCoreResult_refl #[h1, h2])
  | .const ``RelList _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkRelRefl? args[2]! then
        return some (← mkAppM ``relList_refl #[h])
  | .const ``RelArray _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[3]! args[4]!) then
      if let some h ← mkRelRefl? args[2]! then
        return some (← mkAppOptM ``relArray_refl #[some args[0]!, some args[3]!, some args[2]!, some h])
  | .const ``RelSlice _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkRelRefl? args[2]! then
        return some (← mkAppM ``relSlice_refl #[h])
  | .const ``RelVec _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkRelRefl? args[2]! then
        return some (← mkAppM ``relVec_refl #[h])
  | .const ``RelRange _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      let ty ← mkAppM ``Aeneas.Std.core.ops.range.Range #[args[0]!]
      return some (← withLocalDeclD `x ty fun x => do
        let h ← mkAppM ``relRange_eq_of_eq #[← mkEqRefl x]
        mkLambdaFVars #[x] h)
  | .const ``RelStep _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relStep_eq_refl #[some args[0]!])
  | .const ``RelOrd _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relOrd_eq_refl #[some args[0]!])
  | .const ``RelPartialOrd _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[2]! args[3]!) &&
       args[4]!.getAppFn.isConstOf ``Eq && args[5]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relPartialOrd_eq_refl #[some args[0]!, some args[2]!])
  | .const ``RelEq _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relEq_eq_refl #[some args[0]!])
  | .const ``RelPartialEq _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[2]! args[3]!) &&
       args[4]!.getAppFn.isConstOf ``Eq && args[5]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relPartialEq_eq_refl #[some args[0]!, some args[2]!])
  | .const ``RelCopy _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relCopy_eq_refl #[some args[0]!])
  | .const ``RelClone _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relClone_eq_refl #[some args[0]!])
  | .const ``RelDebug _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relDebug_eq_refl #[some args[0]!])
  | .const ``RelDefault _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      return some (← mkAppOptM ``relDefault_eq_refl #[some args[0]!])
  | _ => pure ()
  return none

partial def mkEqOfRel? (rel : Expr) : IsoM (Option Expr) := do
  let fn := rel.getAppFn
  let args := rel.getAppArgs
  match fn with
  | .const ``Eq [u] =>
    let ty := args[0]!
    return some (←
      withLocalDeclD `x ty fun x =>
      withLocalDeclD `y ty fun y =>
      withLocalDeclD `h (mkApp3 (mkConst ``Eq [u]) ty x y) fun h =>
      mkLambdaFVars #[x, y, h] h)
  | .const ``RelArray _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[3]! args[4]!) then
      if let some h ← mkEqOfRel? args[2]! then
        return some (← mkAppOptM ``eq_of_relArray_sub #[some args[0]!, some args[3]!, some args[2]!, some h])
  | .const ``RelSlice _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkEqOfRel? args[2]! then
        return some (← mkAppOptM ``eq_of_relSlice_sub #[some args[0]!, some args[2]!, some h])
  | .const ``RelVec _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkEqOfRel? args[2]! then
        return some (← mkAppOptM ``eq_of_relVec_sub #[some args[0]!, some args[2]!, some h])
  | .const ``RelRange _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkEqOfRel? args[2]! then
        return some (← mkAppOptM ``eq_of_relRange_sub #[some args[0]!, some args[2]!, some h])
  | .const ``RelList _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      let lTy ← mkAppM ``List #[args[0]!]
      return some (←
        withLocalDeclD `l1 lTy fun l1 =>
        withLocalDeclD `l2 lTy fun l2 =>
        withLocalDeclD `h (mkApp2 rel l1 l2) fun h => do
        mkLambdaFVars #[l1, l2, h] (← mkAppM ``eq_of_relList_eq #[h]))
  | .const ``RelProd _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[2]! args[3]!) then
      if let some h1 ← mkEqOfRel? args[4]! then
        if let some h2 ← mkEqOfRel? args[5]! then
          let pTy ← mkAppM ``Prod #[args[0]!, args[2]!]
          return some (←
            withLocalDeclD `p1 pTy fun p1 =>
            withLocalDeclD `p2 pTy fun p2 =>
            withLocalDeclD `h (mkApp2 rel p1 p2) fun h => do
            mkLambdaFVars #[p1, p2, h] (← mkAppM ``eq_of_relProd_eq #[h1, h2, h]))
  | .const ``RelSubtype _ =>
    if (← isDefEq args[0]! args[1]!) && (← isDefEq args[2]! args[3]!) then
      if let some h1 ← mkEqOfRel? args[4]! then
        let sTy ← mkAppM ``Subtype #[args[2]!]
        return some (←
          withLocalDeclD `x1 sTy fun x1 =>
          withLocalDeclD `x2 sTy fun x2 =>
          withLocalDeclD `h (mkApp2 rel x1 x2) fun h => do
          mkLambdaFVars #[x1, x2, h] (← mkAppOptM ``eq_of_relSubtype_sub #[some args[0]!, some args[2]!, some args[4]!, some h1, some x1, some x2, some h]))
  | _ => pure ()
  return none

partial def liftEqToRel (rel e1 e2 eqProof : Expr) : IsoM Expr := do
  if rel.getAppFn.isConstOf ``Eq then
    return eqProof
  if let some reflFn ← mkRelRefl? rel then
    let ty ← inferType e1
    let .succ u := (← getLevel ty).normalize | throwError "liftEqToRel: non-Type {ty}"
    return mkAppN (mkConst ``rel_of_eq_refl [u]) #[ty, rel, reflFn, e1, e2, eqProof]
  throwError "liftEqToRel: cannot lift eq to {rel} for {e1}"

/-! ## Unfolding `.match_k` helpers -/

def isMatchAux (n : Name) : MetaM Bool := do
  if ← isMatcher n then return true
  let s := n.toString
  return (s.splitOn ".match_").length > 1 || (s.splitOn "._sparseCasesOn_").length > 1

def unfoldHeadOnce (e : Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let .const n us := fn | return none
  let env ← getEnv
  let some ci := env.find? n | return none
  let some val := ci.value? (allowOpaque := true) | return none
  return some ((val.instantiateLevelParams ci.levelParams us).beta args)

/-! ## Parametricity Proof Synthesizer (`paramExpr` & `proveDecl`) -/

mutual

partial def paramProp (ctx : Ctx) (p1 p2 : Expr) : IsoM Expr := do
  if ← withReducible (isDefEq p1 p2) then
    return mkApp (mkConst ``Iff.rfl) p1
  let eqP ← paramEq ctx p1 p2
  mkAppM ``iff_of_eq #[eqP]

partial def paramEq (ctx : Ctx) (e1 e2 : Expr) : IsoM Expr := do
  if ← withReducible (isDefEq e1 e2) then
    return ← mkEqRefl e1
  let e1 := e1.consumeMData
  let e2 := e2.consumeMData
  if let .fvar id1 := e1 then
    if let some (_, hR) := ctx.findVar? id1 then
      return hR
  -- Application congruence (same head constant, excluding dependent decide/ite/dite)
  let fn1 := e1.getAppFn
  let fn2 := e2.getAppFn
  let args1 := e1.getAppArgs
  let args2 := e2.getAppArgs
  if fn1 == fn2 && args1.size == args2.size && args1.size > 0 &&
     !fn1.isConstOf ``Decidable.decide && !fn1.isConstOf ``ite && !fn1.isConstOf ``dite then
    let mut acc? : Option Expr := none
    let mut cur := fn1
    for i in [0 : args1.size] do
      let a1 := args1[i]!
      let a2 := args2[i]!
      let same ← withReducible (isDefEq a1 a2)
      let isPrf ← isProp (← inferType a1)
      if same || isPrf then
        match acc? with
        | none => cur := mkApp cur a1
        | some acc => acc? := some (← mkCongrFun acc a1)
      else
        let ha ← paramEq ctx a1 a2
        match acc? with
        | none => acc? := some (← mkCongrArg cur ha)
        | some acc => acc? := some (← mkCongr acc ha)
    match acc? with
    | none => return ← mkEqRefl cur
    | some acc => return acc
  -- Fallback: call paramExpr and check it's Eq
  let h ← paramExpr ctx e1 e2
  return h

partial def paramCasesOn (ctx : Ctx) (e1 e2 : Expr) : IsoM Expr := do
  let fn1 := e1.getAppFn
  let fn2 := e2.getAppFn
  let args1 := e1.getAppArgs
  let args2 := e2.getAppArgs
  let .const cRec1 us1 := fn1 | throwError "paramCasesOn: not const"
  let .const cRec2 us2 := fn2 | throwError "paramCasesOn: not const"
  let ind1 := cRec1.getPrefix
  let ind2 := cRec2.getPrefix
  let env ← getEnv
  let some (.inductInfo ii1) := env.find? ind1 | throwError "paramCasesOn: not induct {ind1}"
  let some (.inductInfo ii2) := env.find? ind2 | throwError "paramCasesOn: not induct {ind2}"
  let nParams := ii1.numParams
  let scrutIdx := nParams + 1 -- params, motive, scrutinee, alts...
  let scrut1 := args1[scrutIdx]!
  let scrut2 := args2[scrutIdx]!
  let hScrut ← paramExpr ctx scrut1 scrut2
  let t1 ← inferType e1
  let t2 ← inferType e2
  let rRet ← relType ctx t1 t2
  let sTy1 ← inferType scrut1
  let sTy2 ← inferType scrut2
  let rScrut ← relType ctx sTy1 sTy2
  -- Build nested casesOn proof:
  -- Motive for outer casesOn (on scrut1): fun s1 => ∀ s2, rScrut s1 s2 → rRet (casesOn1 s1) (casesOn2 s2)
  let mkCases1 (s : Expr) := mkAppN fn1 (args1.set! scrutIdx s)
  let mkCases2 (s : Expr) := mkAppN fn2 (args2.set! scrutIdx s)
  -- Fast path: scrutinee has Eq relation (e.g. UScalar, Bool, Nat, Ordering)
  if rScrut.getAppFn.isConstOf ``Eq && ind1 == ind2 then
    let f1 ← withLocalDeclD `s sTy1 fun s => mkLambdaFVars #[s] (mkCases1 s)
    let f2 ← withLocalDeclD `s sTy1 fun s => mkLambdaFVars #[s] (mkCases2 s)
    let motive ← withLocalDeclD `s sTy1 fun s => mkLambdaFVars #[s] (mkApp2 rRet (mkCases1 s) (mkCases2 s))
    let mut alts : Array Expr := #[]
    for i in [0 : ii1.ctors.length] do
      let cCtor := ii1.ctors[i]!
      let some (.ctorInfo cCi) := env.find? cCtor | throwError "missing ctor"
      let alt1 := args1[scrutIdx + 1 + i]!
      let alt2 := args2[scrutIdx + 1 + i]!
      let cCtorTy := cCi.type.instantiateLevelParams cCi.levelParams us1.tail!
      let cCtorTy ← instantiateForall cCtorTy (args1.extract 0 nParams)
      let alt ← forallTelescope cCtorTy fun fs _ => do
        let mut ctx' := ctx
        for f in fs do
          let fTy ← inferType f
          if ← isProp fTy then
            ctx' := { ctx' with propVars := ctx'.propVars.push (f.fvarId!, f) }
          else
            let rF ← relType ctx' fTy fTy
            let hRefl ← liftEqToRel rF f f (← mkEqRefl f)
            ctx' := { ctx' with vars := ctx'.vars.push (f.fvarId!, f, hRefl) }
        let prf ← paramExpr ctx' (alt1.beta fs) (alt2.beta fs)
        mkLambdaFVars fs prf
      alts := alts.push alt
    let hf ← withLocalDeclD `s sTy1 fun s => do
      let app := mkAppN (mkConst cRec1 ([.zero] ++ us1.tail!)) (args1.extract 0 nParams ++ #[motive, s] ++ alts)
      mkLambdaFVars #[s] app
    let .succ u := (← getLevel sTy1).normalize | throwError "paramCasesOn eq: non-Type"
    let .succ v := (← getLevel t1).normalize | throwError "paramCasesOn eq: non-Type t1"
    let .succ w := (← getLevel t2).normalize | throwError "paramCasesOn eq: non-Type t2"
    return mkAppN (mkConst ``eq_subst_rel [u, v, w]) #[sTy1, t1, t2, rRet, f1, f2, hf, scrut1, scrut2, hScrut]
  let outerMotive ←
    withLocalDeclD `s1 sTy1 fun s1 =>
    withLocalDeclD `s2 sTy2 fun s2 =>
    withLocalDeclD `hs (mkApp2 rScrut s1 s2) fun hs => do
      let goal := mkApp2 rRet (mkCases1 s1) (mkCases2 s2)
      let inner ← mkForallFVars #[s2, hs] goal
      mkLambdaFVars #[s1] inner
  let mut outerAlts : Array Expr := #[]
  for i in [0 : ii1.ctors.length] do
    let cCtor := ii1.ctors[i]!
    let some (.ctorInfo cCi) := env.find? cCtor | throwError "missing ctor"
    let alt1 := args1[scrutIdx + 1 + i]!
    let cCtorTy := (cCi.type.instantiateLevelParams cCi.levelParams (args1.extract 0 nParams |> fun _ => us1.tail!))
    let cCtorTy ← instantiateForall cCtorTy (args1.extract 0 nParams)
    let outerAlt ← forallTelescope cCtorTy fun f1s _ => do
      let s1Val := mkAppN (mkConst cCtor us1.tail!) (args1.extract 0 nParams ++ f1s)
      let innerMotive ←
        withLocalDeclD `s2 sTy2 fun s2 =>
        withLocalDeclD `hs (mkApp2 rScrut s1Val s2) fun hs => do
          let goal := mkApp2 rRet (mkCases1 s1Val) (mkCases2 s2)
          mkLambdaFVars #[s2] (← mkForallFVars #[hs] goal)
      let mut innerAlts : Array Expr := #[]
      for j in [0 : ii2.ctors.length] do
        let pCtor := ii2.ctors[j]!
        let some (.ctorInfo pCi) := env.find? pCtor | throwError "missing ctor"
        let alt2 := args2[scrutIdx + 1 + j]!
        let pCtorTy := pCi.type.instantiateLevelParams pCi.levelParams us2.tail!
        let pCtorTy ← instantiateForall pCtorTy (args2.extract 0 nParams)
        let innerAlt ← forallTelescope pCtorTy fun f2s _ => do
          let s2Val := mkAppN (mkConst pCtor us2.tail!) (args2.extract 0 nParams ++ f2s)
          withLocalDeclD `hs (mkApp2 rScrut s1Val s2Val) fun hs => do
            if i != j then
              let goal := mkApp2 rRet (mkCases1 s1Val) (mkCases2 s2Val)
              let elim := mkApp2 (mkConst ``False.elim [.zero]) goal hs
              mkLambdaFVars (f2s.push hs) elim
            else
              -- Unpack hs into field witnesses
              let mut ctx' := ctx
              if f1s.size == 1 then
                ctx' := { ctx' with vars := ctx'.vars.push (f1s[0]!.fvarId!, f2s[0]!, hs) }
              else if f1s.size > 1 then
                for k in [0 : f1s.size] do
                  let hk ← mkAndProj hs k f1s.size
                  ctx' := { ctx' with vars := ctx'.vars.push (f1s[k]!.fvarId!, f2s[k]!, hk) }
              let body1 := alt1.beta f1s
              let body2 := alt2.beta f2s
              let proof ← paramExpr ctx' body1 body2
              mkLambdaFVars (f2s.push hs) proof
        innerAlts := innerAlts.push innerAlt
      withLocalDeclD `s2 sTy2 fun s2 => do
        let innerApp := mkAppN (mkConst cRec2 ([.zero] ++ us2.tail!)) (args2.extract 0 nParams ++ #[innerMotive, s2] ++ innerAlts)
        mkLambdaFVars (f1s.push s2) innerApp
    outerAlts := outerAlts.push outerAlt
  let outerApp := mkAppN (mkConst cRec1 ([.zero] ++ us1.tail!)) (args1.extract 0 nParams ++ #[outerMotive, scrut1] ++ outerAlts)
  return mkApp2 outerApp scrut2 hScrut

partial def paramHead (ctx : Ctx) (fn1 fn2 : Expr) : IsoM Expr := do
  match fn1, fn2 with
  | .fvar id1, .fvar _ =>
    let some (_, hR) := ctx.findVar? id1 | throwError "paramHead: unbound fvar {fn1}"
    return hR
  | .const c1 us1, .const c2 us2 =>
    -- 1. Check agreement axioms
    if let some fld := agreementField? c1 then
      return mkApp (mkConst fld) ctx.agree
    -- 2. Check Zeroizing.deref (definition of RelZeroizing!)
    if c1 == ``AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref then
      -- ∀ Z1 Z2 RZ i1 i2 hi z1 z2 hz, hz i1 i2 hi
      let u1 := us1[0]!
      let u2 := us2[0]!
      return ←
        withLocalDeclD `Z1 (mkSort (.succ u1)) fun z1T =>
        withLocalDeclD `Z2 (mkSort (.succ u2)) fun z2T => do
        let rTy ← mkArrow z1T (← mkArrow z2T (mkSort .zero))
        withLocalDeclD `RZ rTy fun rZ =>
        withLocalDeclD `i1 (mkApp (mkConst ``AspisV2Client.zeroize.Zeroize [u1]) z1T) fun i1 =>
        withLocalDeclD `i2 (mkApp (mkConst ``AspisV2Prover.zeroize.Zeroize [u2]) z2T) fun i2 => do
        let hiTy ← mkAppM ``RelZeroize #[rZ, i1, i2]
        withLocalDeclD `hi hiTy fun hi =>
        withLocalDeclD `z1 (mkApp (mkConst ``AspisV2Client.zeroize.Zeroizing [u1]) z1T) fun z1 =>
        withLocalDeclD `z2 (mkApp (mkConst ``_root_.zeroize.Zeroizing [u2]) z2T) fun z2 => do
        let hzTy ← mkAppM ``RelZeroizing #[rZ, z1, z2]
        withLocalDeclD `hz hzTy fun hz =>
        mkLambdaFVars #[z1T, z2T, rZ, i1, i2, hi, z1, z2, hz] (mkApp3 hz i1 i2 hi)
    -- 3. Check primitive lemmas table
    if let some lem := primRelLemma? c1 then
      let env ← getEnv
      let some ci := env.find? lem | throwError "missing prim lemma {lem}"
      let lvls := if ci.levelParams.length == us1.length + us2.length then
        (us1.zip us2).foldl (fun acc (a, b) => acc ++ [a, b]) []
      else us1
      return mkConst lem lvls
    -- 4. Check translated or known Std struct constructor
    let env ← getEnv
    if let some (.ctorInfo ci1) := env.find? c1 then
      if isClientDecl c1 || (stdStructFields? ci1.induct).isSome then
        let some (.ctorInfo ci2) := env.find? c2 | throwError "paramHead: RHS not ctor {c2}"
        if isClientDecl c1 && (stdStructFields? ci1.induct).isNone then
          let _ ← ensureIndRel ci1.induct ci2.induct
        -- Build constructor intro term on the fly
        let cTy := ci1.type.instantiateLevelParams ci1.levelParams us1
        let pTy := ci2.type.instantiateLevelParams ci2.levelParams us2
        let rec buildCtor (t1 t2 : Expr) (fProofs : Array Expr) (ctx' : Ctx) : IsoM Expr := do
          match t1, t2 with
          | .forallE n1 d1 b1 _, .forallE n2 d2 b2 _ =>
            if ← isTypeSort d1 then
              withLocalDeclD n1 d1 fun a1 =>
              withLocalDeclD n2 d2 fun a2 => do
              let rTy ← mkArrow a1 (← mkArrow a2 (mkSort .zero))
              withLocalDeclD `R rTy fun rA => do
              let ctx'' := { ctx' with vars := ctx'.vars.push (a1.fvarId!, a2, rA) }
              let body ← buildCtor (b1.instantiate1 a1) (b2.instantiate1 a2) fProofs ctx''
              mkLambdaFVars #[a1, a2, rA] body
            else
              withLocalDeclD n1 d1 fun x1 =>
              withLocalDeclD n2 d2 fun x2 => do
              let rD ← relType ctx' d1 d2
              withLocalDeclD `hx (mkApp2 rD x1 x2) fun hx => do
              let ctx'' := { ctx' with vars := ctx'.vars.push (x1.fvarId!, x2, hx) }
              let body ← buildCtor (b1.instantiate1 x1) (b2.instantiate1 x2) (fProofs.push hx) ctx''
              mkLambdaFVars #[x1, x2, hx] body
          | _, _ =>
            mkAndIntroChain fProofs
        return ← buildCtor cTy pTy #[] ctx
    -- 5. Check translated def (prove recursively!)
    if isClientDecl c1 then
      let thmName ← proveDecl c1
      return mkApp (mkConst thmName []) ctx.agree
    -- 6. Shared polymorphic Std def: unfold 1 step on both sides!
    if c1 == c2 then
      if let some (.defnInfo di) := env.find? c1 then
        let v1 := di.value.instantiateLevelParams di.levelParams us1
        let v2 := di.value.instantiateLevelParams di.levelParams us2
        return ← paramExpr ctx v1 v2
    throwError "paramHead: unhandled constant {c1} vs {c2}"
  | _, _ =>
    paramExpr ctx fn1 fn2

partial def paramExpr (ctx : Ctx) (e1 e2 : Expr) : IsoM Expr := do
  let e1 := e1.consumeMData
  let e2 := e2.consumeMData
  -- Decidable witnesses only carry the propositional equivalence of their Prop
  let ty1Check ← inferType e1
  if ty1Check.getAppFn.isConstOf ``Decidable then
    let ty2Check ← inferType e2
    return ← paramProp ctx ty1Check.getAppArgs[0]! ty2Check.getAppArgs[0]!
  -- Unfold .match_k helpers immediately
  if let .const c1 _ := e1.getAppFn then
    if ← isMatchAux c1 then
      let some e1' ← unfoldHeadOnce e1 | throwError "failed unfold match {c1}"
      let some e2' ← unfoldHeadOnce e2 | throwError "failed unfold match RHS"
      return ← paramExpr ctx e1' e2'
  -- FVar
  if let .fvar id1 := e1 then
    if let some (_, hR) := ctx.findVar? id1 then
      return hR
    throwError "paramExpr: unbound fvar {e1}"
  -- Literal
  if let .lit _ := e1 then
    return ← mkEqRefl e1
  -- Lambda
  if let (.lam n1 d1 b1 _, .lam n2 d2 b2 _) := (e1, e2) then
    if ← isTypeSort d1 then
      return ←
        withLocalDeclD n1 d1 fun a1 =>
        withLocalDeclD n2 d2 fun a2 => do
        let rTy ← mkArrow a1 (← mkArrow a2 (mkSort .zero))
        withLocalDeclD `R rTy fun rA => do
        let ctx' := { ctx with vars := ctx.vars.push (a1.fvarId!, a2, rA) }
        let body ← paramExpr ctx' (b1.instantiate1 a1) (b2.instantiate1 a2)
        mkLambdaFVars #[a1, a2, rA] body
    else if ← isPropSort d1 then
      return ←
        withLocalDeclD n1 d1 fun p1 =>
        withLocalDeclD n2 d2 fun p2 =>
        withLocalDeclD `hp (mkApp2 (mkConst ``Iff) p1 p2) fun hp => do
        let ctx' := { ctx with vars := ctx.vars.push (p1.fvarId!, p2, hp) }
        let body ← paramExpr ctx' (b1.instantiate1 p1) (b2.instantiate1 p2)
        mkLambdaFVars #[p1, p2, hp] body
    else if ← isProp d1 then
      return ←
        withLocalDeclD n1 d1 fun h1 =>
        withLocalDeclD n2 d2 fun h2 => do
        let ctx' := { ctx with propVars := ctx.propVars.push (h1.fvarId!, h2) }
        let body ← paramExpr ctx' (b1.instantiate1 h1) (b2.instantiate1 h2)
        mkLambdaFVars #[h1, h2] body
    else
      return ←
        withLocalDeclD n1 d1 fun x1 =>
        withLocalDeclD n2 d2 fun x2 => do
        let rD ← relType ctx d1 d2
        withLocalDeclD `hx (mkApp2 rD x1 x2) fun hx => do
        let ctx' := { ctx with vars := ctx.vars.push (x1.fvarId!, x2, hx) }
        let body ← paramExpr ctx' (b1.instantiate1 x1) (b2.instantiate1 x2)
        mkLambdaFVars #[x1, x2, hx] body
  -- LetE
  if let (.letE n1 d1 v1 b1 _, .letE n2 d2 v2 b2 _) := (e1, e2) then
    if ← isProp d1 then
      return ←
        withLetDecl n1 d1 v1 fun h1 =>
        withLetDecl n2 d2 v2 fun h2 => do
          let ctx' := { ctx with propVars := ctx.propVars.push (h1.fvarId!, h2) }
          let body ← paramExpr ctx' (b1.instantiate1 h1) (b2.instantiate1 h2)
          mkLetFVars #[h1, h2] body
    let vR ← paramExpr ctx v1 v2
    let rD ← relType ctx d1 d2
    return ←
      withLetDecl n1 d1 v1 fun x1 =>
      withLetDecl n2 d2 v2 fun x2 =>
      withLetDecl `hx (mkApp2 rD x1 x2) vR fun hx => do
        let ctx' := { ctx with vars := ctx.vars.push (x1.fvarId!, x2, hx) }
        let body ← paramExpr ctx' (b1.instantiate1 x1) (b2.instantiate1 x2)
        mkLetFVars #[x1, x2, hx] body
  -- Proj
  if let (.proj s1 idx1 st1, .proj _ _ st2) := (e1, e2) then
    let stR ← paramExpr ctx st1 st2
    if s1 == ``Prod then
      return ← if idx1 == 0 then mkAppM ``And.left #[stR] else mkAppM ``And.right #[stR]
    else if s1 == ``Subtype && idx1 == 0 then
      return stR
    else if let some nFields := stdStructFields? s1 then
      return ← mkAndProj stR idx1 nFields
    else if isClientDecl s1 then
      let env ← getEnv
      let some (.inductInfo ii) := env.find? s1 | throwError "proj: not ind {s1}"
      let some (.ctorInfo ci) := env.find? ii.ctors[0]! | throwError "proj: no ctor"
      let nFields := if s1 == ``AspisV2Client.f5w24_prover.SharedLoPoints then 3 else ci.numFields
      return ← mkAndProj stR idx1 nFields
    else
      -- Monomorphic Eq struct proj
      let rSt ← relType ctx (← inferType st1) (← inferType st2)
      if rSt.getAppFn.isConstOf ``Eq then
        let f ← withLocalDeclD `s (← inferType st1) fun s => mkLambdaFVars #[s] (Expr.proj s1 idx1 s)
        return ← mkCongrArg f stR
      throwError "paramExpr: unhandled proj {s1}.{idx1}"
  -- Application
  let fn1 := e1.getAppFn
  let fn2 := e2.getAppFn
  let args1 := e1.getAppArgs
  let args2 := e2.getAppArgs
  -- Special: Eq.ndrec_symm with constant motive (generated by Nat literal matches)
  if fn1.isConstOf ``Eq.ndrec_symm && fn2.isConstOf ``Eq.ndrec_symm && args1.size == 6 then
    let t1 ← inferType args1[3]!
    let t2 ← inferType args2[3]!
    let rT ← relType ctx t1 t2
    let hx ← paramExpr ctx args1[3]! args2[3]!
    let u ← getLevel args1[0]!
    let v ← getLevel args2[0]!
    let .succ w := (← getLevel t1).normalize | throwError "rel_Eq_ndrec_symm: non-Type t1"
    let .succ z := (← getLevel t2).normalize | throwError "rel_Eq_ndrec_symm: non-Type t2"
    return mkAppN (mkConst ``rel_Eq_ndrec_symm [u, v, w, z]) #[args1[0]!, args2[0]!,
      args1[1]!, args1[4]!, args2[1]!, args2[4]!,
      t1, t2, rT, args1[3]!, args2[3]!, hx,
      args1[5]!, args2[5]!]
  -- Special: ite / dite / Decidable.decide
  if fn1.isConstOf ``Decidable.decide && fn2.isConstOf ``Decidable.decide && args1.size == 2 then
    let hc ← paramProp ctx args1[0]! args2[0]!
    return ← mkAppOptM ``decide_eq_decide #[some args1[0]!, some args2[0]!, some args1[1]!, some args2[1]!]
      >>= fun eqIff => mkAppM ``Iff.mpr #[eqIff, hc]
  if fn1.isConstOf ``ite && fn2.isConstOf ``ite && args1.size == 5 then
    let rRet ← relType ctx args1[0]! args2[0]!
    let hc ← paramProp ctx args1[1]! args2[1]!
    let ht ← paramExpr ctx args1[3]! args2[3]!
    let he ← paramExpr ctx args1[4]! args2[4]!
    let .succ u := (← getLevel args1[0]!).normalize | throwError "rel_ite: non-Type"
    let .succ v := (← getLevel args2[0]!).normalize | throwError "rel_ite: non-Type"
    return mkAppN (mkConst ``rel_ite [u, v]) #[args1[0]!, args2[0]!, rRet,
      args1[1]!, args2[1]!, args1[2]!, args2[2]!, hc,
      args1[3]!, args2[3]!, ht, args1[4]!, args2[4]!, he]
  if fn1.isConstOf ``dite && fn2.isConstOf ``dite && args1.size == 5 then
    let rRet ← relType ctx args1[0]! args2[0]!
    let hc ← paramProp ctx args1[1]! args2[1]!
    let ht ←
      withLocalDeclD `h1 args1[1]! fun h1 =>
      withLocalDeclD `h2 args2[1]! fun h2 => do
        let ctx' := { ctx with propVars := ctx.propVars.push (h1.fvarId!, h2) }
        let b ← paramExpr ctx' (args1[3]!.beta #[h1]) (args2[3]!.beta #[h2])
        mkLambdaFVars #[h1, h2] b
    let he ←
      withLocalDeclD `h1 (mkApp (mkConst ``Not) args1[1]!) fun h1 =>
      withLocalDeclD `h2 (mkApp (mkConst ``Not) args2[1]!) fun h2 => do
        let ctx' := { ctx with propVars := ctx.propVars.push (h1.fvarId!, h2) }
        let b ← paramExpr ctx' (args1[4]!.beta #[h1]) (args2[4]!.beta #[h2])
        mkLambdaFVars #[h1, h2] b
    let .succ u := (← getLevel args1[0]!).normalize | throwError "rel_dite: non-Type"
    let .succ v := (← getLevel args2[0]!).normalize | throwError "rel_dite: non-Type"
    return mkAppN (mkConst ``rel_dite [u, v]) #[args1[0]!, args2[0]!, rRet,
      args1[1]!, args2[1]!, args1[2]!, args2[2]!, hc,
      args1[3]!, args2[3]!, ht, args1[4]!, args2[4]!, he]
  -- Special: casesOn
  if let (.const c1 _, .const c2 _) := (fn1, fn2) then
    if c1.getString! == "casesOn" && c2.getString! == "casesOn" then
      return ← paramCasesOn ctx e1 e2
  -- Special: Std.bind SUBTREE_LEAVES -> substitute concrete 256#usize so BlockDomainF5.new sees 256#usize
  if fn1.isConstOf ``Aeneas.Std.bind && fn2.isConstOf ``Aeneas.Std.bind && args1.size == 4 then
    if args1[2]!.isConstOf ``AspisV2Client.f5w24_prover.SUBTREE_LEAVES then
      let u256 := mkConst ``V2.ClientProof.Iso8.usize256
      let hk ← paramExpr ctx (args1[3]!.beta #[u256]) (args2[3]!.beta #[u256])
      let rB ← relType ctx args1[1]! args2[1]!
      return mkAppN (mkConst ``V2.ClientProof.Iso8.rel_bind_subtree_leaves)
        #[args1[1]!, args2[1]!, rB, args1[3]!, args2[3]!, hk]
    if args1[2]!.isConstOf ``AspisV2ClientPin8.f5w24_prover.SUBTREE_LEAVES then
      let u256 := mkConst ``V2.ClientProof.Iso8.usize256
      let hk ← paramExpr ctx (args1[3]!.beta #[u256]) (args2[3]!.beta #[u256])
      let rB ← relType ctx args1[1]! args2[1]!
      return mkAppN (mkConst ``V2.ClientProof.Iso8NK.rel_bind_subtree_leaves_nk)
        #[args1[1]!, args2[1]!, rB, args1[3]!, args2[3]!, hk]
  -- Special: aspis_core.r0.heap.filled (identical types by rfl; Point M31 via TryReserveAllocations)
  if let .const c1 _ := fn1 then
    if (c1 == ``AspisV2Client.aspis_core.r0.heap.filled || c1 == ``AspisV2ClientPin8.aspis_core.r0.heap.filled) && args1.size == 4 then
      let isNk := c1 == ``AspisV2ClientPin8.aspis_core.r0.heap.filled
      let tArg1 := args1[0]!
      let tArg2 := args2[0]!
      let rE ← relType ctx
        (mkConst ``AspisV2Client.aspis_core.r0.Error)
        (mkConst ``AspisV2Prover.aspis_core.r0.Error)
      let hc ← paramExpr ctx args1[1]! args2[1]!
      let hn ← paramExpr ctx args1[2]! args2[2]!
      let hv ← paramExpr ctx args1[3]! args2[3]!
      if ← withReducible (isDefEq tArg1 tArg2) then
        let rT ← relType ctx tArg1 tArg2
        let some hRefl ← mkRelRefl? rT | throwError "heap.filled same-type missing refl for {tArg1}"
        let hAlloc ← paramExpr ctx
          (mkConst ``AspisV2Client.aspis_core.r0.Error.Allocation)
          (mkConst ``AspisV2Prover.aspis_core.r0.Error.Allocation)
        return mkAppN (mkConst (if isNk then ``V2.ClientProof.Iso8NK.rel_heap_filled_same_nk else ``V2.ClientProof.Iso8.rel_heap_filled_same))
          #[tArg1, rT, hRefl, rE, hAlloc, args1[1]!, args2[1]!, hc, args1[2]!, args2[2]!, hn, args1[3]!, args2[3]!, hv]
      else
        let rP ← relType ctx tArg1 tArg2
        let some lp := ctx.lenProof? | throwError "heap.filled at distinct type {tArg1} missing lenProof?"
        return mkAppN (mkConst (if isNk then ``V2.ClientProof.Iso8NK.rel_heap_filled_point_nk else ``V2.ClientProof.Iso8.rel_heap_filled_point))
          #[ctx.agree, rP, rE, args1[1]!, args2[1]!, hc, args1[2]!, args2[2]!, hn, lp, args1[3]!, args2[3]!, hv]
  -- Special: commit_*_loop0 / .body (passes SharedLenValid proof right after the `n` before `v : Vec CM31`)
  if let .const c1 _ := fn1 then
    if isSharedLenLoop c1 then
      let thmName ← proveDecl c1
      let mut out := mkApp (mkConst thmName []) ctx.agree
      let mut inserted := false
      for i in [0 : args1.size] do
        let a1 := args1[i]!
        let a2 := args2[i]!
        let ta1 ← inferType a1
        let ha ← if ← isTypeSort ta1 then relType ctx a1 a2 else paramExpr ctx a1 a2
        out := mkApp3 out a1 a2 ha
        if !inserted && i + 1 < args1.size then
          let nextTy ← inferType args1[i + 1]!
          if isVecCM31 nextTy then
            let hValid : Expr ← do
              if let some lp := ctx.lenProof? then
                if ← isDefEq (← inferType lp) (mkApp (mkConst ``V2.ClientProof.Iso8.SharedLenValid) a1) then
                  pure lp
                else if let .proj ``AspisV2Client.f5w24_prover.SharedLoPoints 0 sh1 := a1 then
                  let .proj _ 0 sh2 := a2 | throwError "{c1}: expected SharedLoPoints.len on RHS"
                  mkAndProj (← paramExpr ctx sh1 sh2) 2 3
                else if a1.isAppOfArity ``AspisV2Client.f5w24_prover.SharedLoPoints.len 1 &&
                        a2.isAppOfArity ``AspisV2Prover.f5w24_prover.SharedLoPoints.len 1 then
                  mkAndProj (← paramExpr ctx a1.appArg! a2.appArg!) 2 3
                else throwError "{c1}: cannot prove SharedLenValid for {a1}"
              else if let .proj ``AspisV2Client.f5w24_prover.SharedLoPoints 0 sh1 := a1 then
                let .proj _ 0 sh2 := a2 | throwError "{c1}: expected SharedLoPoints.len on RHS"
                mkAndProj (← paramExpr ctx sh1 sh2) 2 3
              else if a1.isAppOfArity ``AspisV2Client.f5w24_prover.SharedLoPoints.len 1 &&
                      a2.isAppOfArity ``AspisV2Prover.f5w24_prover.SharedLoPoints.len 1 then
                mkAndProj (← paramExpr ctx a1.appArg! a2.appArg!) 2 3
              else throwError "{c1}: cannot prove SharedLenValid for {a1}"
            out := mkApp out hValid
            inserted := true
      return out
  -- Special: f5w24_prover.SharedLoPoints.mk (appends SharedLenValid proof for field 0)
  if let .const c1 _ := fn1 then
    if c1 == ``AspisV2Client.f5w24_prover.SharedLoPoints.mk && args1.size == 2 then
      let f0 ← paramExpr ctx args1[0]! args2[0]!
      let f1 ← paramExpr ctx args1[1]! args2[1]!
      let a1 := args1[0]!
      let a2 := args2[0]!
      let hValid : Expr ← do
        if let some lp := ctx.lenProof? then
          if ← isDefEq (← inferType lp) (mkApp (mkConst ``V2.ClientProof.Iso8.SharedLenValid) a1) then
            pure lp
          else if ← isDefEq a1 (mkConst ``V2.ClientProof.Iso8.usize256) then
            pure (mkConst ``V2.ClientProof.Iso8.sharedLenValid_256)
          else if ← isDefEq a1 (mkConst ``V2.ClientProof.Iso8.usize1024) then
            pure (mkConst ``V2.ClientProof.Iso8.sharedLenValid_1024)
          else if let .proj ``AspisV2Client.f5w24_prover.SharedLoPoints 0 sh1 := a1 then
            let .proj _ 0 sh2 := a2 | throwError "SharedLoPoints.mk expected SharedLoPoints.len on RHS"
            let hsh ← paramExpr ctx sh1 sh2
            mkAndProj hsh 2 3
          else if a1.isAppOfArity ``AspisV2Client.f5w24_prover.SharedLoPoints.len 1 &&
                  a2.isAppOfArity ``AspisV2Prover.f5w24_prover.SharedLoPoints.len 1 then
            let hsh ← paramExpr ctx a1.appArg! a2.appArg!
            mkAndProj hsh 2 3
          else
            throwError "SharedLoPoints.mk: cannot prove SharedLenValid for {a1}"
        else if ← isDefEq a1 (mkConst ``V2.ClientProof.Iso8.usize256) then
          pure (mkConst ``V2.ClientProof.Iso8.sharedLenValid_256)
        else if ← isDefEq a1 (mkConst ``V2.ClientProof.Iso8.usize1024) then
          pure (mkConst ``V2.ClientProof.Iso8.sharedLenValid_1024)
        else if let .proj ``AspisV2Client.f5w24_prover.SharedLoPoints 0 sh1 := a1 then
          let .proj _ 0 sh2 := a2 | throwError "SharedLoPoints.mk expected SharedLoPoints.len on RHS"
          let hsh ← paramExpr ctx sh1 sh2
          mkAndProj hsh 2 3
        else if a1.isAppOfArity ``AspisV2Client.f5w24_prover.SharedLoPoints.len 1 &&
                a2.isAppOfArity ``AspisV2Prover.f5w24_prover.SharedLoPoints.len 1 then
          let hsh ← paramExpr ctx a1.appArg! a2.appArg!
          mkAndProj hsh 2 3
        else
          throwError "SharedLoPoints.mk: cannot prove SharedLenValid for {a1}"
      return ← mkAndIntroChain #[f0, f1, hValid]
  -- Special: f5w24_prover.BlockDomainF5.new (passes SharedLenValid proof)
  if let .const c1 _ := fn1 then
    if (c1 == ``AspisV2Client.f5w24_prover.BlockDomainF5.new || c1 == ``AspisV2ClientPin8.f5w24_prover.BlockDomainF5.new) && args1.size == 1 then
      let thmName ← proveDecl c1
      let a1 := args1[0]!
      let a2 := args2[0]!
      let hn ← paramExpr ctx a1 a2
      let hValid : Expr ←
        if ← isDefEq a1 (mkConst ``V2.ClientProof.Iso8.usize256) then
          pure (mkConst ``V2.ClientProof.Iso8.sharedLenValid_256)
        else if ← isDefEq a1 (mkConst ``V2.ClientProof.Iso8.usize1024) then
          pure (mkConst ``V2.ClientProof.Iso8.sharedLenValid_1024)
        else if let .proj ``AspisV2Client.f5w24_prover.SharedLoPoints 0 sh1 := a1 then
          let .proj _ 0 sh2 := a2 | throwError "BlockDomainF5.new expected SharedLoPoints.len on RHS"
          let hsh ← paramExpr ctx sh1 sh2
          mkAndProj hsh 2 3
        else if a1.isAppOfArity ``AspisV2Client.f5w24_prover.SharedLoPoints.len 1 &&
                a2.isAppOfArity ``AspisV2Prover.f5w24_prover.SharedLoPoints.len 1 then
          let hsh ← paramExpr ctx a1.appArg! a2.appArg!
          mkAndProj hsh 2 3
        else
          throwError "BlockDomainF5.new: cannot prove SharedLenValid for {a1}"
      return mkAppN (mkConst thmName []) #[ctx.agree, a1, a2, hn, hValid]
  -- Unfold unified wrapper externals (BTreeSet.insert, Zeroizing.*, Zeroize.*) so LHS head becomes _root_.*
  if let .const c1 _ := fn1 then
    if isUnifiedWrapper c1 then
      if let some e1' ← unfoldHeadOnce e1 then
        return ← paramExpr ctx e1' e2
  -- Fast path: identical non-translated constant OR unified _root_.* abbrev external
  let isUnifiedHead : Bool ←
    match fn1, fn2 with
    | .const c1 _, .const _ _ =>
      if isUnifiedAbbrev c1 then
        withReducible (isDefEq fn1 fn2)
      else
        pure (fn1 == fn2 && !(isClientDecl c1 || (primRelLemma? c1).isSome))
    | _, _ => pure (fn1 == fn2)
  if isUnifiedHead then
    let t1 ← inferType e1
    let t2 ← inferType e2
    let rRet ← relType ctx t1 t2
    if ← withReducible (isDefEq e1 e2) then
      if (← mkRelRefl? rRet).isSome || rRet.getAppFn.isConstOf ``Eq then
        return ← liftEqToRel rRet e1 e2 (← mkEqRefl e1)
    -- Try congruence on arguments (using fn2 as canonical _root_.* head when fn1 is unified abbrev)
    let mut allEq := true
    let mut eqProofs : Array (Option Expr) := #[]
    for i in [0 : args1.size] do
      let a1 := args1[i]!
      let a2 := args2[i]!
      if ← withReducible (isDefEq a1 a2) then
        eqProofs := eqProofs.push none
      else if let some lem := dictEqLemma? a1 a2 then
        eqProofs := eqProofs.push (some (mkConst lem))
      else
        let ta1 ← inferType a1
        if ← isProp ta1 then
          eqProofs := eqProofs.push none
        else if ← isTypeSort ta1 then
          if ← isDefEq a1 a2 then eqProofs := eqProofs.push none
          else allEq := false
        else if ← isPropSort ta1 then
          allEq := false
        else if ta1.getAppFn.isConstOf ``AspisV2Prover.zeroize.Zeroize then
          if ← isDefEq a1 a2 then eqProofs := eqProofs.push none
          else allEq := false
        else
          let rA ← relType ctx ta1 (← inferType a2)
          if let some toEq ← mkEqOfRel? rA then
            let ha ← paramExpr ctx a1 a2
            eqProofs := eqProofs.push (some (mkApp3 toEq a1 a2 ha))
          else
            allEq := false
    if allEq then
      let mut curTy ← inferType fn2
      for i in [0 : args1.size] do
        let isDep := (← whnf curTy).bindingBody!.hasLooseBVars
        if eqProofs[i]!.isSome && isDep then
          allEq := false
          break
        curTy := (← whnf curTy).bindingBody!.instantiate1 args1[i]!
    if allEq then
      if (← mkRelRefl? rRet).isSome || rRet.getAppFn.isConstOf ``Eq then
        let mut acc? : Option Expr := none
        let mut cur := fn2
        for i in [0 : args1.size] do
          match eqProofs[i]! with
          | none =>
            match acc? with
            | none => cur := mkApp cur args1[i]!
            | some acc => acc? := some (← mkCongrFun acc args1[i]!)
          | some ha =>
            match acc? with
            | none => acc? := some (← mkCongrArg cur ha)
            | some acc => acc? := some (← mkCongr acc ha)
        let eqP ← match acc? with | none => mkEqRefl cur | some acc => pure acc
        return ← liftEqToRel rRet e1 e2 eqP
  -- General application: synthesize proof for head, then apply to each argument pair
  let mut acc ← paramHead ctx fn1 fn2
  let mut fnTy1 ← inferType fn1
  let mut fnTy2 ← inferType fn2
  for i in [0 : args1.size] do
    let a1 := args1[i]!
    let a2 := args2[i]!
    let d1 := (← whnf fnTy1).bindingDomain!
    if ← isTypeSort d1 then
      let rA ← relType ctx a1 a2
      acc := mkApp3 acc a1 a2 rA
    else if ← isPropSort d1 then
      let hp ← paramProp ctx a1 a2
      acc := mkApp3 acc a1 a2 hp
    else if ← isProp d1 then
      acc := mkApp2 acc a1 a2
    else
      let ha ← paramExpr ctx a1 a2
      acc := mkApp3 acc a1 a2 ha
    fnTy1 := (← whnf fnTy1).bindingBody!.instantiate1 a1
    fnTy2 := (← whnf fnTy2).bindingBody!.instantiate1 a2
  return acc

partial def proveDecl (cName : Name) : IsoM Name := do
  if let some tName := (← get).proved.find? cName then
    return tName
  let thmName := `V2.ClientProof.Iso8NK.GenThm8NK ++ cName
  if (← getEnv).contains thmName then
    modify fun st => { st with proved := st.proved.insert cName thmName }
    return thmName
  let some pName ← pairName cName | throwError "proveDecl: no pair for {cName}"
  let env ← getEnv
  let some ci1 := env.find? cName | throwError "proveDecl: missing {cName}"
  let some ci2 := env.find? pName | throwError "proveDecl: missing {pName}"
  let some val1 := ci1.value? (allowOpaque := true) | throwError "proveDecl: no value {cName}"
  let some val2 := ci2.value? (allowOpaque := true) | throwError "proveDecl: no value {pName}"
  let cLvls := ci1.levelParams.map fun _ => Level.zero
  let pLvls := ci2.levelParams.map fun _ => Level.zero
  let allLvlParams : List Name := []
  let ty1 := ci1.type.instantiateLevelParams ci1.levelParams cLvls
  let ty2 := ci2.type.instantiateLevelParams ci2.levelParams pLvls
  let v1 := val1.instantiateLevelParams ci1.levelParams cLvls
  let v2 := val2.instantiateLevelParams ci2.levelParams pLvls
  let (fullTy, fullProof) ← withLocalDeclD `agree (mkConst ``V2.ClientProof.TryReserveAllocations) fun agree => do
    if cName == ``AspisV2Client.f5w24_prover.SharedLoPoints.new ||
       cName == ``AspisV2Client.f5w24_prover.BlockDomainF5.new ||
       cName == ``AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new ||
       cName == ``AspisV2ClientPin8.f5w24_prover.BlockDomainF5.new then
      let .lam n1 d1 b1 _ := v1 | throwError "expected lam for {cName}"
      let .lam n2 d2 b2 _ := v2 | throwError "expected lam for {pName}"
      let .forallE _ _ r1 _ := ty1 | throwError "expected forall for {cName}"
      let .forallE _ _ r2 _ := ty2 | throwError "expected forall for {pName}"
      withLocalDeclD n1 d1 fun x1 =>
      withLocalDeclD n2 d2 fun x2 => do
      let hxTy ← mkEq x1 x2
      withLocalDeclD `hlenEq hxTy fun hx =>
      withLocalDeclD `hlenValid (mkApp (mkConst ``V2.ClientProof.Iso8.SharedLenValid) x1) fun hlv => do
      let ctx : Ctx := { agree := agree, vars := #[(x1.fvarId!, x2, hx)], lenProof? := some hlv }
      let rRet ← relType ctx (r1.instantiate1 x1) (r2.instantiate1 x2)
      let goal := mkApp2 rRet (mkApp (mkConst cName cLvls) x1) (mkApp (mkConst pName pLvls) x2)
      let proof ← try paramExpr ctx (b1.instantiate1 x1) (b2.instantiate1 x2)
        catch e => throwError "in {cName}: {e.toMessageData}"
      let fullTy ← mkForallFVars #[agree, x1, x2, hx, hlv] goal
      let fullProof ← mkLambdaFVars #[agree, x1, x2, hx, hlv] proof
      return (fullTy, fullProof)
    else if isSharedLenLoop cName then
      let rec peel (t1 t2 b1 b2 : Expr) (fvars : Array Expr) (ctx : Ctx) (lhs rhs : Expr) :
          IsoM (Expr × Expr) := do
        match b1, b2, t1, t2 with
        | .lam n1 _d1 bb1 _, .lam n2 _d2 bb2 _, .forallE _ td1 tr1 _, .forallE _ td2 tr2 _ =>
          if ← isTypeSort td1 then
            withLocalDeclD n1 td1 fun a1 =>
            withLocalDeclD n2 td2 fun a2 => do
            let rTy ← mkArrow a1 (← mkArrow a2 (mkSort .zero))
            withLocalDeclD `R rTy fun rA => do
            let fvars' := fvars.push a1 |>.push a2 |>.push rA
            let ctx' := { ctx with vars := ctx.vars.push (a1.fvarId!, a2, rA) }
            peel (tr1.instantiate1 a1) (tr2.instantiate1 a2) (bb1.instantiate1 a1) (bb2.instantiate1 a2)
              fvars' ctx' (mkApp lhs a1) (mkApp rhs a2)
          else
          withLocalDeclD n1 td1 fun x1 =>
          withLocalDeclD n2 td2 fun x2 => do
          let rD ← relType ctx td1 td2
          withLocalDeclD `hx (mkApp2 rD x1 x2) fun hx => do
          let fvars' := fvars.push x1 |>.push x2 |>.push hx
          let ctx' := { ctx with vars := ctx.vars.push (x1.fvarId!, x2, hx) }
          let lhs' := mkApp lhs x1
          let rhs' := mkApp rhs x2
          let nextT1 := tr1.instantiate1 x1
          let nextT2 := tr2.instantiate1 x2
          let nextB1 := bb1.instantiate1 x1
          let nextB2 := bb2.instantiate1 x2
          if ctx.lenProof?.isNone && nextT1.isForall && isVecCM31 nextT1.bindingDomain! then
            withLocalDeclD `hlenValid (mkApp (mkConst ``V2.ClientProof.Iso8.SharedLenValid) x1) fun hlv => do
            let ctx'' := { ctx' with lenProof? := some hlv }
            let fvars'' := fvars'.push hlv
            let rRest ← relType ctx'' nextT1 nextT2
            let goal := mkApp2 rRest lhs' rhs'
            let proof ← try paramExpr ctx'' nextB1 nextB2
              catch e => throwError "in {cName}: {e.toMessageData}"
            return (← mkForallFVars fvars'' goal, ← mkLambdaFVars fvars'' proof)
          else
            peel nextT1 nextT2 nextB1 nextB2 fvars' ctx' lhs' rhs'
        | _, _, _, _ => throwError "isSharedLenLoop {cName}: did not find (n, v : Vec CM31)"
      peel ty1 ty2 v1 v2 #[agree] { agree := agree } (mkConst cName cLvls) (mkConst pName pLvls)
    else
      let ctx : Ctx := { agree := agree }
      let rel ← relType ctx ty1 ty2
      let goal := mkApp2 rel (mkConst cName cLvls) (mkConst pName pLvls)
      let proof ← try paramExpr ctx v1 v2
        catch e => throwError "in {cName}: {e.toMessageData}"
      let fullTy ← mkForallFVars #[agree] goal
      let fullProof ← mkLambdaFVars #[agree] proof
      return (fullTy, fullProof)
  addDecl (.thmDecl ⟨⟨thmName, allLvlParams, fullTy⟩, fullProof, [thmName]⟩)
  modify fun st => { st with proved := st.proved.insert cName thmName }
  return thmName

end

end V2.ClientProof.Iso8NK.Engine
