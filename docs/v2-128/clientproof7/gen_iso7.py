"""Generate IsoEngine7.lean, IsoBatch7a.lean, IsoBatch7b.lean, and MonoIso7.lean
from clientproof6's relational parametricity engine, replacing the 35-field
`ClientProverAgreement` and `ZeroizingNewTransparent` with the 2-field
`CrossTypeParametricity` plus direct proofs on unified `AspisV2Client` externals."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
v2 = here.parent
c6 = v2 / "clientproof6"
out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("proof7/src")
out.mkdir(parents=True, exist_ok=True)

# ---------------------------------------------------------------------------
# 1. IsoEngine7.lean
# ---------------------------------------------------------------------------
eng = (c6 / "IsoEngine.lean").read_text()

# Header & namespaces
eng = eng.replace("import IsoPrims", "import IsoBase7", 1)
eng = eng.replace(
    "namespace V2.ClientProof.Iso.Engine\nopen Lean Meta Elab Command\nopen V2.ClientProof.Iso",
    "namespace V2.ClientProof.Iso7.Engine\nopen Lean Meta Elab Command\nopen V2.ClientProof.Iso V2.ClientProof.Iso7",
    1,
)
eng = eng.replace("end V2.ClientProof.Iso.Engine", "end V2.ClientProof.Iso7.Engine", 1)

# GenRel / GenThm names so proof7 is independent of proof6
eng = eng.replace("`V2.ClientProof.Iso.GenRel", "`V2.ClientProof.Iso7.GenRel7")
eng = eng.replace("`V2.ClientProof.Iso.GenThm", "`V2.ClientProof.Iso7.GenThm7")
eng = eng.replace("``ClientProverAgreement", "``CrossTypeParametricity")

# Replace agreementField? (only 2 cross-type opaque axioms remain!)
old_agree_start = eng.index("/-! ## Agreement Axiom Lookup Table -/")
old_agree_end = eng.index("/-! ## Primitive Lemma Lookup Table -/")
new_agree = """/-! ## Unified External Fast-Path & Minimal Cross-Type Parametricity Table -/

def isUnifiedWrapper (c : Name) : Bool :=
  [ ``AspisV2Client.alloc.collections.btree.set.BTreeSet.insert,
    ``AspisV2Client.zeroize.Zeroizing.new,
    ``AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    ``AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref,
    ``AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize,
    ``AspisV2Client.zeroize.Zeroize.Blanket.zeroize
  ].contains c

def isUnifiedAbbrev (c : Name) : Bool :=
  [ ``AspisV2Client.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default,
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
    some ``V2.ClientProof.Iso7.is_partial_bit_cell_fnMut_eq
  | .const ``AspisV2Client.Pair.Insts.CoreCmpOrd _,
    .const ``AspisV2Prover.Pair.Insts.CoreCmpOrd _ =>
    some ``V2.ClientProof.Iso7.pair_array_u8_ord_eq
  | .const ``AspisV2Client.Array.Insts.CoreCmpOrd _,
    .const ``AspisV2Prover.Array.Insts.CoreCmpOrd _ =>
    some ``V2.ClientProof.Iso7.array_u8_ord_eq
  | .const ``AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug _,
    .const ``AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug _ =>
    some ``V2.ClientProof.Iso7.m31_debug_eq
  | _, _ => none

def agreementField? (cName : Name) : Option Name :=
  match cName with
  | ``AspisV2Client.core.result.Result.is_err =>
    some ``V2.ClientProof.Iso7.param_result_is_err
  | _ => none

"""
eng = eng[:old_agree_start] + new_agree + eng[old_agree_end:]

# Add the 7 unconditionally discharged stdlib/monomorphic lemmas to primRelLemma?
eng = eng.replace(
    "  | ``Aeneas.Std.Result.ok => some ``V2.ClientProof.Iso.rel_Result_ok",
    """  | ``AspisV2Client.core.mem.drop => some ``V2.ClientProof.Iso7.rel_drop_proved
  | ``AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitTry.branch => some ``V2.ClientProof.Iso7.rel_option_branch
  | ``AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual => some ``V2.ClientProof.Iso7.rel_option_from_residual
  | ``AspisV2Client.Slice.Insts.CoreCmpPartialEqArray.ne => some ``V2.ClientProof.Iso7.rel_slice_ne_array
  | ``AspisV2Client.core.slice.Slice.as_chunks => some ``V2.ClientProof.Iso7.rel_slice_as_chunks
  | ``AspisV2Client.core.num.U32.reverse_bits => some ``V2.ClientProof.Iso7.rel_u32_reverse_bits
  | ``AspisV2Client.core.num.U8.reverse_bits => some ``V2.ClientProof.Iso7.rel_u8_reverse_bits
  | ``Aeneas.Std.Result.ok => some ``V2.ClientProof.Iso.rel_Result_ok""",
    1,
)

# Unified opaque types: TryReserveError, Zeroizing, BTreeSet are identical `_root_.*` types -> Eq!
old_opaque = """  | ``AspisV2Client.alloc.collections.TryReserveError =>
    return mkConst ``RelTryReserveError
  | ``AspisV2Client.zeroize.Zeroizing =>
    let r ← relType ctx args1[0]! args2[0]!
    return ← mkAppM ``RelZeroizing #[r]
  | ``AspisV2Client.alloc.collections.btree.set.BTreeSet =>
    let rT ← relType ctx args1[0]! args2[0]!
    let rA ← relType ctx args1[1]! args2[1]!
    return ← mkAppM ``RelBTree #[rT, rA]"""
new_opaque = """  | ``AspisV2Client.alloc.collections.TryReserveError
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
    return ← mkAppM ``RelBTree #[rT, rA]"""
assert old_opaque in eng, "old_opaque not found"
eng = eng.replace(old_opaque, new_opaque, 1)

# Generalize RelVec and add RelRange in mkEqOfRel?
old_relvec_eq = """  | .const ``RelVec _ =>
    if (← isDefEq args[0]! args[1]!) && args[2]!.getAppFn.isConstOf ``Eq then
      let vTy ← mkAppM ``Aeneas.Std.alloc.vec.Vec #[args[0]!]
      return some (←
        withLocalDeclD `v1 vTy fun v1 =>
        withLocalDeclD `v2 vTy fun v2 =>
        withLocalDeclD `h (mkApp2 rel v1 v2) fun h => do
        mkLambdaFVars #[v1, v2, h] (← mkAppM ``eq_of_relVec_eq #[h]))"""
new_relvec_eq = """  | .const ``RelVec _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkEqOfRel? args[2]! then
        return some (← mkAppOptM ``eq_of_relVec_sub #[some args[0]!, some args[2]!, some h])
  | .const ``RelRange _ =>
    if ← isDefEq args[0]! args[1]! then
      if let some h ← mkEqOfRel? args[2]! then
        return some (← mkAppOptM ``eq_of_relRange_sub #[some args[0]!, some args[2]!, some h])"""
assert old_relvec_eq in eng, "old_relvec_eq not found"
eng = eng.replace(old_relvec_eq, new_relvec_eq, 1)

# Handle unified wrapper unfolding + unified abbrev fast path + try_reserve_exact cross-type fallback
old_fast = """  -- Fast path: identical non-translated constant (or monomorphic Std function/value)
  if fn1 == fn2 && !(match fn1 with | .const c _ => isClientDecl c || (primRelLemma? c).isSome | _ => false) then
    let t1 ← inferType e1
    let t2 ← inferType e2
    let rRet ← relType ctx t1 t2
    if ← withReducible (isDefEq e1 e2) then
      if (← mkRelRefl? rRet).isSome || rRet.getAppFn.isConstOf ``Eq then
        return ← liftEqToRel rRet e1 e2 (← mkEqRefl e1)
    -- Try congruence on arguments
    let mut allEq := true
    let mut eqProofs : Array (Option Expr) := #[]
    for i in [0 : args1.size] do
      let a1 := args1[i]!
      let a2 := args2[i]!
      if ← withReducible (isDefEq a1 a2) then
        eqProofs := eqProofs.push none
      else
        let ta1 ← inferType a1
        if ← isProp ta1 then
          eqProofs := eqProofs.push none
        else if ← isTypeSort ta1 then
          allEq := false
        else if ← isPropSort ta1 then
          allEq := false
        else
          let rA ← relType ctx ta1 (← inferType a2)
          if let some toEq ← mkEqOfRel? rA then
            let ha ← paramExpr ctx a1 a2
            eqProofs := eqProofs.push (some (mkApp3 toEq a1 a2 ha))
          else
            allEq := false
    if allEq then
      let mut curTy ← inferType fn1
      for i in [0 : args1.size] do
        let isDep := (← whnf curTy).bindingBody!.hasLooseBVars
        if eqProofs[i]!.isSome && isDep then
          allEq := false
          break
        curTy := (← whnf curTy).bindingBody!.instantiate1 args1[i]!
    if allEq then
      if (← mkRelRefl? rRet).isSome || rRet.getAppFn.isConstOf ``Eq then
        let mut acc? : Option Expr := none
        let mut cur := fn1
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
        return ← liftEqToRel rRet e1 e2 eqP"""

new_fast = """  -- Unfold unified wrapper externals (BTreeSet.insert, Zeroizing.*, Zeroize.*) so LHS head becomes _root_.*
  if let .const c1 _ := fn1 then
    if isUnifiedWrapper c1 then
      if let some e1' ← unfoldHeadOnce e1 then
        return ← paramExpr ctx e1' e2
  -- Special: Vec.try_reserve_exact at distinct crate-local types (Point M31, PoolV1PairCopyRowLinkV1)
  if let .const c1 _ := fn1 then
    if c1 == ``AspisV2Client.alloc.vec.Vec.try_reserve_exact && args1.size == 4 then
      let tArg1 := args1[0]!
      let tArg2 := args2[0]!
      if !(← withReducible (isDefEq tArg1 tArg2)) then
        let rT ← relType ctx tArg1 tArg2
        let hv ← paramExpr ctx args1[2]! args2[2]!
        let hn ← paramExpr ctx args1[3]! args2[3]!
        return mkAppN (mkConst ``V2.ClientProof.Iso7.param_vec_try_reserve_exact)
          #[ctx.agree, tArg1, tArg2, rT, args1[2]!, args2[2]!, hv, args1[3]!, args2[3]!, hn]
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
        return ← liftEqToRel rRet e1 e2 eqP"""
assert old_fast in eng, "old_fast not found"
eng = eng.replace(old_fast, new_fast, 1)

(out / "IsoEngine7.lean").write_text(eng)

# ---------------------------------------------------------------------------
# 2. IsoBatch7a.lean
# ---------------------------------------------------------------------------
b1 = (c6 / "IsoBatch1.lean").read_text()
b1 = b1.replace("import IsoEngine", "import IsoEngine7", 1)
b1 = b1.replace("V2.ClientProof.Iso V2.ClientProof.Iso.Engine",
                "V2.ClientProof.Iso V2.ClientProof.Iso7 V2.ClientProof.Iso7.Engine")
b1 = b1.replace("namespace V2.ClientProof.Iso.GenThm", "namespace V2.ClientProof.Iso7.GenThm7")
b1 = b1.replace("end V2.ClientProof.Iso.GenThm", "end V2.ClientProof.Iso7.GenThm7")
b1 = b1.replace("V2.ClientProof.Iso.GenThm.", "V2.ClientProof.Iso7.GenThm7.")
b1 = b1.replace("V2.ClientProof.Iso.GenRel.", "V2.ClientProof.Iso7.GenRel7.")
b1 = b1.replace("GenThm.", "GenThm7.")
b1 = b1.replace("GenRel.", "GenRel7.")
b1 = b1.replace("ClientProverAgreement", "CrossTypeParametricity")
(out / "IsoBatch7a.lean").write_text(b1)

# ---------------------------------------------------------------------------
# 3. IsoBatch7b.lean
# ---------------------------------------------------------------------------
b2 = (c6 / "IsoBatch2.lean").read_text()
b2 = b2.replace("import IsoBatch1", "import IsoBatch7a", 1)
b2 = b2.replace("V2.ClientProof.Iso V2.ClientProof.Iso.Engine",
                "V2.ClientProof.Iso V2.ClientProof.Iso7 V2.ClientProof.Iso7.Engine")
b2 = b2.replace("namespace V2.ClientProof.Iso.GenThm", "namespace V2.ClientProof.Iso7.GenThm7")
b2 = b2.replace("end V2.ClientProof.Iso.GenThm", "end V2.ClientProof.Iso7.GenThm7")
b2 = b2.replace("V2.ClientProof.Iso.GenThm.", "V2.ClientProof.Iso7.GenThm7.")
b2 = b2.replace("V2.ClientProof.Iso.GenRel.", "V2.ClientProof.Iso7.GenRel7.")
b2 = b2.replace("GenThm.", "GenThm7.")
b2 = b2.replace("ClientProverAgreement", "CrossTypeParametricity")
(out / "IsoBatch7b.lean").write_text(b2)

# ---------------------------------------------------------------------------
# 4. MonoIso7.lean
# ---------------------------------------------------------------------------
mi = (c6 / "MonoIso.lean").read_text()
mi = mi.replace("import IsoBatch2\nimport WorkerEquivalence",
                "import IsoBatch7b\nimport WorkerEquivalence", 1)
mi = mi.replace("namespace V2.ClientProof.Iso\n",
                "namespace V2.ClientProof.Iso7\nopen V2.ClientProof.Iso\n", 1)
mi = mi.replace("end V2.ClientProof.Iso", "end V2.ClientProof.Iso7", 1)
mi = mi.replace("GenThm.", "GenThm7.")
mi = mi.replace("GenRel.", "GenRel7.")
mi = mi.replace("ClientProverAgreement", "CrossTypeParametricity")

# Replace rel_sameSecrets with rel_exactSecrets (zero hypotheses!)
old_sec = """theorem rel_sameSecrets (agree : CrossTypeParametricity) (x : Seeded.Inputs)
    (c : Seeded.CSecrets) (p : Seeded.PSecrets) (h : Seeded.sameSecrets x c p) :
    GenRel7.AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets c p := by
  rcases h with ⟨hmn1, hmn2, hf1, hf2, hl1, hl2⟩
  refine ⟨?_, ?_, ?_⟩
  · change RelArray Eq c.mask_nonce p.mask_nonce
    rw [hmn1, hmn2]; exact relArray_u8_refl _
  · intro i1 i2 _
    rw [agree.zeroizing_deref_irrel_c i1 _ c.field_mask_entropy,
        agree.zeroizing_deref_irrel_p i2 _ p.field_mask_entropy]
    change RelResult (RelArray Eq) (Seeded.readC c.field_mask_entropy) (Seeded.readP p.field_mask_entropy)
    rw [hf1, hf2]
    exact relResult_ok (relArray_u8_refl _)
  · intro i1 i2 _
    rw [agree.zeroizing_deref_irrel_c i1 _ c.leaf_salt_seed,
        agree.zeroizing_deref_irrel_p i2 _ p.leaf_salt_seed]
    change RelResult (RelArray Eq) (Seeded.readC c.leaf_salt_seed) (Seeded.readP p.leaf_salt_seed)
    rw [hl1, hl2]
    exact relResult_ok (relArray_u8_refl _)"""
new_sec = """theorem rel_exactSecrets (x : Seeded.Inputs)
    (c : Seeded.CSecrets) (p : Seeded.PSecrets) (h : Seeded.exactSecrets x c p) :
    GenRel7.AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets c p := by
  rcases h with ⟨hmn1, hmn2, hf, hl⟩
  refine ⟨?_, hf, hl⟩
  change RelArray Eq c.mask_nonce p.mask_nonce
  rw [hmn1, hmn2]; exact relArray_u8_refl _"""
assert old_sec in mi, "old_sec not found"
mi = mi.replace(old_sec, new_sec, 1)

# Replace the 3 agree.* calls in Step 11 (hBoxDebug, vec_into_boxed_slice, box_array_try_from)
old_step11 = """                          have hM31Clone := GenThm7.AspisV2Client.aspis_core.field.M31.Insts.CoreCloneClone agree
                          have hM31Debug := GenThm7.AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug agree
                          have hArrClone := rel_CloneArray _ _ Eq 1024#usize 1024#usize rfl _ _ hM31Clone
                          have hBoxDebug : RelDebug (RelSlice (RelArray Eq))
                              (AspisV2Client.Box.Insts.CoreFmtDebug alloc.alloc.Global
                                (AspisV2Client.Slice.Insts.CoreFmtDebug (Std.Array.Insts.CoreFmtDebug 1024#usize
                                  AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug)))
                              (AspisV2Prover.Box.Insts.CoreFmtDebug alloc.alloc.Global
                                (AspisV2Prover.Slice.Insts.CoreFmtDebug (Std.Array.Insts.CoreFmtDebug 1024#usize
                                  AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug))) :=
                            agree.box_fmt _ _ (RelSlice (RelArray Eq)) alloc.alloc.Global alloc.alloc.Global Eq
                              _ _ (agree.slice_fmt _ _ (RelArray Eq) _ _ (rel_Array_Debug _ _ Eq 1024#usize 1024#usize rfl _ _ hM31Debug))
                          have hZeroRow : RelArray Eq
                              (Std.Array.repeat 1024#usize AspisV2Client.aspis_core.field.M31.ZERO)
                              (Std.Array.repeat 1024#usize AspisV2Prover.aspis_core.field.M31.ZERO) :=
                            rel_Array_repeat _ _ Eq 1024#usize 1024#usize rfl _ _
                              (GenThm7.AspisV2Client.aspis_core.field.M31.ZERO agree)
                          apply relResult_bind
                            (rel_vec_from_elem _ _ (RelArray Eq) _ _ hArrClone _ _ hZeroRow 27#usize 27#usize rfl)
                          intro vc vp hvc
                          apply relResult_bind (agree.vec_into_boxed_slice _ _ (RelArray Eq) alloc.alloc.Global alloc.alloc.Global Eq vc vp hvc)
                          intro s21c s21p hs21
                          apply relResult_bind (agree.box_array_try_from _ _ (RelArray Eq) 27#usize 27#usize rfl s21c s21p hs21)
                          intro r11c r11p hr11
                          apply relResult_bind (rel_Result_unwrap _ _ _ _ _ _ _ _ hBoxDebug r11c r11p hr11)
                          intro br0c br0p hbr0
                          apply relResult_bind
                            (rel_vec_from_elem _ _ (RelArray Eq) _ _ hArrClone _ _ hZeroRow 27#usize 27#usize rfl)
                          intro v1c v1p hv1
                          apply relResult_bind (agree.vec_into_boxed_slice _ _ (RelArray Eq) alloc.alloc.Global alloc.alloc.Global Eq v1c v1p hv1)
                          intro s22c s22p hs22
                          apply relResult_bind (agree.box_array_try_from _ _ (RelArray Eq) 27#usize 27#usize rfl s22c s22p hs22)"""

new_step11 = """                          have hM31Clone := GenThm7.AspisV2Client.aspis_core.field.M31.Insts.CoreCloneClone agree
                          have hArrClone := rel_CloneArray _ _ Eq 1024#usize 1024#usize rfl _ _ hM31Clone
                          have hBoxDebug := rel_box_slice_array_m31_debug
                          have hZeroRow : RelArray Eq
                              (Std.Array.repeat 1024#usize AspisV2Client.aspis_core.field.M31.ZERO)
                              (Std.Array.repeat 1024#usize AspisV2Prover.aspis_core.field.M31.ZERO) :=
                            rel_Array_repeat _ _ Eq 1024#usize 1024#usize rfl _ _
                              (GenThm7.AspisV2Client.aspis_core.field.M31.ZERO agree)
                          apply relResult_bind
                            (rel_vec_from_elem _ _ (RelArray Eq) _ _ hArrClone _ _ hZeroRow 27#usize 27#usize rfl)
                          intro vc vp hvc
                          apply relResult_bind (rel_vec_into_boxed_slice_array_m31 vc vp hvc)
                          intro s21c s21p hs21
                          apply relResult_bind (rel_box_array_try_from_array_m31 s21c s21p hs21)
                          intro r11c r11p hr11
                          apply relResult_bind (rel_Result_unwrap _ _ _ _ _ _ _ _ hBoxDebug r11c r11p hr11)
                          intro br0c br0p hbr0
                          apply relResult_bind
                            (rel_vec_from_elem _ _ (RelArray Eq) _ _ hArrClone _ _ hZeroRow 27#usize 27#usize rfl)
                          intro v1c v1p hv1
                          apply relResult_bind (rel_vec_into_boxed_slice_array_m31 v1c v1p hv1)
                          intro s22c s22p hs22
                          apply relResult_bind (rel_box_array_try_from_array_m31 s22c s22p hs22)"""
assert old_step11 in mi, "old_step11 not found"
mi = mi.replace(old_step11, new_step11, 1)

# Replace reservedSuffix_of_agree with reservedSuffix7_of_param
old_end = """theorem reservedSuffix_of_agree (agree : CrossTypeParametricity)
    (H : MultiRho3.Hash) (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (hw : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (large : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (seed : Interval.Seed)
    (hcalls : Workspace.requiredCalls H s t seed) :
    Seeded.reservedSuffix H w s t lo hi seed := by
  intro v hv x hx _ c p hsame hc _
  obtain ⟨hlo, hiC, hhiC, hhi⟩ := sharedLo_from_new agree w hw lo hi large small
  have hreq : ∀ st b sa,
      ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c =
        .ok (.Ok (st, b, sa)) → Interval.reversals := by
    intro st b sa hok
    have hstart : ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
        (host H) (fast H) s t seed = .ok (.Ok (st, b, sa)) := by
      rw [Seeded.factorClient H s t seed v hv, hx, bind_ok, Seeded.resumeClient H s t v x c hc]
      exact hok
    exact hcalls st b sa hstart
  rw [Interval.Split.remainingEqMono_of_req H agree.drop_transparent w hw hiC hhiC s t v x c hreq]
  exact finish_eq_of_relResult _ _
    (monoEqProver agree H s t w.shared1024 hiC lo hi hlo hhi v x c p (rel_sameSecrets agree x c p hsame))

#print axioms reservedSuffix_of_agree"""

new_end = """theorem reservedSuffix7_of_param (param : CrossTypeParametricity)
    (H : MultiRho3.Hash) (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (hw : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (large : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (seed : Interval.Seed)
    (hcalls : Workspace.requiredCalls H s t seed) :
    Seeded.reservedSuffix7 H w s t lo hi seed := by
  intro v hv x hx _ c p hexact hc _
  obtain ⟨hlo, hiC, hhiC, hhi⟩ := sharedLo_from_new param w hw lo hi large small
  have hreq : ∀ st b sa,
      ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c =
        .ok (.Ok (st, b, sa)) → Interval.reversals := by
    intro st b sa hok
    have hstart : ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
        (host H) (fast H) s t seed = .ok (.Ok (st, b, sa)) := by
      rw [Seeded.factorClient H s t seed v hv, hx, bind_ok, Seeded.resumeClient H s t v x c hc]
      exact hok
    exact hcalls st b sa hstart
  rw [Interval.Split.remainingEqMono_of_req H drop_transparent_proved w hw hiC hhiC s t v x c hreq]
  exact finish_eq_of_relResult _ _
    (monoEqProver param H s t w.shared1024 hiC lo hi hlo hhi v x c p (rel_exactSecrets x c p hexact))

#print axioms reservedSuffix7_of_param"""
assert old_end in mi, "old_end not found"
mi = mi.replace(old_end, new_end, 1)

(out / "MonoIso7.lean").write_text(mi)
print("Generated IsoEngine7.lean, IsoBatch7a.lean, IsoBatch7b.lean, MonoIso7.lean")
