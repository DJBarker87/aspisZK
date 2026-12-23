"""Generate IsoEngine8.lean, IsoBatch8a.lean, IsoBatch8b.lean, and MonoIso8.lean.

Compared to clientproof7 (`gen_iso7.py`):
- Deletes `CrossTypeParametricity` completely.
- Discharges `core.result.Result.is_err` unconditionally via `Iso8.rel_result_is_err`
  (zero external axioms) using the faithful pattern-match definition in
  `AspisV2/FunsExternal.lean`.
- Discharges `core.num.U8.reverse_bits` and `core.num.U32.reverse_bits`
  unconditionally with zero external axioms and proves `BitReversalTotal`
  (`bitReversalTotal_proved`).
- Moves `alloc.vec.Vec.try_reserve_exact` at the only two distinct crate-local
  element types (`Point<M31>` at `n ∈ {256, 1024}`, and `PoolV1PairCopyRowLinkV1`
  at `len ≤ 127` reserving `72` additional elements) into `HonestDeviceAllocations8`
  (`TryReserveAllocations`).
"""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
v2 = here.parent
c6 = v2 / "clientproof6"
out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("proof8/src")
out.mkdir(parents=True, exist_ok=True)

# ---------------------------------------------------------------------------
# 1. IsoEngine8.lean
# ---------------------------------------------------------------------------
eng = (c6 / "IsoEngine.lean").read_text()

# Header & namespaces
eng = eng.replace("import IsoPrims", "import IsoBase8", 1)
eng = eng.replace(
    "namespace V2.ClientProof.Iso.Engine\nopen Lean Meta Elab Command\nopen V2.ClientProof.Iso",
    "namespace V2.ClientProof.Iso8.Engine\nopen Lean Meta Elab Command\nopen V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8",
    1,
)
eng = eng.replace("end V2.ClientProof.Iso.Engine", "end V2.ClientProof.Iso8.Engine", 1)

# GenRel8 / GenThm8 names & TryReserveAllocations
eng = eng.replace("`V2.ClientProof.Iso.GenRel", "`V2.ClientProof.Iso8.GenRel8")
eng = eng.replace("`V2.ClientProof.Iso.GenThm", "`V2.ClientProof.Iso8.GenThm8")
eng = eng.replace("``ClientProverAgreement", "``V2.ClientProof.TryReserveAllocations")

# Add lenProof? to Ctx
old_ctx = """structure Ctx where
  agree : Expr
  vars : Array (FVarId × Expr × Expr) := #[]     -- fvar1 ↦ (e2, eR)
  propVars : Array (FVarId × Expr) := #[]        -- h1 ↦ h2"""
new_ctx = """structure Ctx where
  agree : Expr
  vars : Array (FVarId × Expr × Expr) := #[]     -- fvar1 ↦ (e2, eR)
  propVars : Array (FVarId × Expr) := #[]        -- h1 ↦ h2
  lenProof? : Option Expr := none                -- proof that len1 = 256#usize ∨ len1 = 1024#usize"""
assert old_ctx in eng, "old_ctx not found"
eng = eng.replace(old_ctx, new_ctx, 1)

# Replace agreementField? (EMPTY — zero cross-type parametricity axioms remain!)
old_agree_start = eng.index("/-! ## Agreement Axiom Lookup Table -/")
old_agree_end = eng.index("/-! ## Primitive Lemma Lookup Table -/")
new_agree = """/-! ## Unified External Fast-Path (Zero CrossTypeParametricity) -/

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

"""
eng = eng[:old_agree_start] + new_agree + eng[old_agree_end:]

# Add all 8 unconditionally discharged zero-external-axiom stdlib lemmas (including Result.is_err!)
eng = eng.replace(
    "  | ``Aeneas.Std.Result.ok => some ``V2.ClientProof.Iso.rel_Result_ok",
    """  | ``AspisV2Client.core.mem.drop => some ``V2.ClientProof.Iso8.rel_drop_proved
  | ``AspisV2Client.core.result.Result.is_err => some ``V2.ClientProof.Iso8.rel_result_is_err
  | ``AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitTry.branch => some ``V2.ClientProof.Iso8.rel_option_branch
  | ``AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual => some ``V2.ClientProof.Iso8.rel_option_from_residual
  | ``AspisV2Client.Slice.Insts.CoreCmpPartialEqArray.ne => some ``V2.ClientProof.Iso8.rel_slice_ne_array
  | ``AspisV2Client.core.slice.Slice.as_chunks => some ``V2.ClientProof.Iso8.rel_slice_as_chunks
  | ``AspisV2Client.core.num.U32.reverse_bits => some ``V2.ClientProof.Iso8.rel_u32_reverse_bits
  | ``AspisV2Client.core.num.U8.reverse_bits => some ``V2.ClientProof.Iso8.rel_u8_reverse_bits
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

# SharedLoPoints carries its exact block-length invariant (len = 256#usize ∨ len = 1024#usize)
old_andchain = """        ct1 := b1.instantiate1 f1
        ct2 := b2.instantiate1 f2
      let body := mkAndChain props
      mkLambdaFVars #[x1, x2] body"""
new_andchain = """        ct1 := b1.instantiate1 f1
        ct2 := b2.instantiate1 f2
      if cInd == ``AspisV2Client.f5w24_prover.SharedLoPoints then
        let lenF := Expr.proj cInd 0 x1
        let eq256 ← mkEq lenF (mkApp2 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Aeneas.Std.Usize) (mkRawNatLit 256))
        let eq1024 ← mkEq lenF (mkApp2 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Aeneas.Std.Usize) (mkRawNatLit 1024))
        -- Use exact UScalar.ofNatCore / 256#usize, 1024#usize via elaborator-free literals:
        let u256 : Expr := mkApp (mkConst ``UScalar.mk) (mkApp2 (mkConst ``BitVec.ofNat) (mkApp (mkConst ``UScalarTy.numBits) (mkConst ``UScalarTy.Usize)) (mkRawNatLit 256))
        let u1024 : Expr := mkApp (mkConst ``UScalar.mk) (mkApp2 (mkConst ``BitVec.ofNat) (mkApp (mkConst ``UScalarTy.numBits) (mkConst ``UScalarTy.Usize)) (mkRawNatLit 1024))
        let _ := (eq256, eq1024)
        let cond := mkApp2 (mkConst ``Or) (← mkEq lenF u256) (← mkEq lenF u1024)
        props := props.push cond
      let body := mkAndChain props
      mkLambdaFVars #[x1, x2] body"""
# Wait: better to define a clean helper `def SharedLenValid (n : Usize) : Prop := n = 256#usize ∨ n = 1024#usize`!
new_andchain = """        ct1 := b1.instantiate1 f1
        ct2 := b2.instantiate1 f2
      if cInd == ``AspisV2Client.f5w24_prover.SharedLoPoints then
        let lenF := Expr.proj cInd 0 x1
        let cond := mkApp (mkConst ``V2.ClientProof.Iso8.SharedLenValid) lenF
        props := props.push cond
      let body := mkAndChain props
      mkLambdaFVars #[x1, x2] body"""
assert old_andchain in eng, "old_andchain not found"
eng = eng.replace(old_andchain, new_andchain, 1)

# Adjust Expr.proj for SharedLoPoints (3 conjuncts instead of 2)
old_proj = """    else if isClientDecl s1 then
      let env ← getEnv
      let some (.inductInfo ii) := env.find? s1 | throwError "proj: not ind {s1}"
      let some (.ctorInfo ci) := env.find? ii.ctors[0]! | throwError "proj: no ctor"
      return ← mkAndProj stR idx1 ci.numFields"""
new_proj = """    else if isClientDecl s1 then
      let env ← getEnv
      let some (.inductInfo ii) := env.find? s1 | throwError "proj: not ind {s1}"
      let some (.ctorInfo ci) := env.find? ii.ctors[0]! | throwError "proj: no ctor"
      let nFields := if s1 == ``AspisV2Client.f5w24_prover.SharedLoPoints then 3 else ci.numFields
      return ← mkAndProj stR idx1 nFields"""
assert old_proj in eng, "old_proj not found"
eng = eng.replace(old_proj, new_proj, 1)

# SharedLoPoints.mk handled in paramExpr with exact SharedLenValid proof
old_ctor_end = """          | _, _ =>
            mkAndIntroChain fProofs"""
new_ctor_end = """          | _, _ =>
            mkAndIntroChain fProofs"""
assert old_ctor_end in eng, "old_ctor_end not found"
eng = eng.replace(old_ctor_end, new_ctor_end, 1)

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

# Special handling in paramExpr:
# 1. Std.bind SUBTREE_LEAVES -> rel_bind_subtree_leaves (substitutes 256#usize!)
# 2. aspis_core.r0.heap.filled -> rel_heap_filled_same (identical T) or rel_heap_filled_point (Point M31)
# 3. f5w24_prover.BlockDomainF5.new -> passes SharedLenValid proof (from SharedLoPoints or 256#usize)
# 4. Unified wrappers & unified abbrevs fast path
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

new_fast = """  -- Special: Std.bind SUBTREE_LEAVES -> substitute concrete 256#usize so BlockDomainF5.new sees 256#usize
  if fn1.isConstOf ``Aeneas.Std.bind && fn2.isConstOf ``Aeneas.Std.bind && args1.size == 4 then
    if args1[2]!.isConstOf ``AspisV2Client.f5w24_prover.SUBTREE_LEAVES then
      let u256 := mkConst ``V2.ClientProof.Iso8.usize256
      let hk ← paramExpr ctx (args1[3]!.beta #[u256]) (args2[3]!.beta #[u256])
      let rB ← relType ctx args1[1]! args2[1]!
      return mkAppN (mkConst ``V2.ClientProof.Iso8.rel_bind_subtree_leaves)
        #[args1[1]!, args2[1]!, rB, args1[3]!, args2[3]!, hk]
  -- Special: aspis_core.r0.heap.filled (identical types by rfl; Point M31 via TryReserveAllocations)
  if let .const c1 _ := fn1 then
    if c1 == ``AspisV2Client.aspis_core.r0.heap.filled && args1.size == 4 then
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
        return mkAppN (mkConst ``V2.ClientProof.Iso8.rel_heap_filled_same)
          #[tArg1, rT, hRefl, rE, hAlloc, args1[1]!, args2[1]!, hc, args1[2]!, args2[2]!, hn, args1[3]!, args2[3]!, hv]
      else
        let rP ← relType ctx tArg1 tArg2
        let some lp := ctx.lenProof? | throwError "heap.filled at distinct type {tArg1} missing lenProof?"
        return mkAppN (mkConst ``V2.ClientProof.Iso8.rel_heap_filled_point)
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
    if c1 == ``AspisV2Client.f5w24_prover.BlockDomainF5.new && args1.size == 1 then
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
        return ← liftEqToRel rRet e1 e2 eqP"""
assert old_fast in eng, "old_fast not found"
eng = eng.replace(old_fast, new_fast, 1)

# In proveDecl: add SharedLenValid argument for SharedLoPoints.new and BlockDomainF5.new
old_provedecl = """  let (fullTy, fullProof) ← withLocalDeclD `agree (mkConst ``V2.ClientProof.TryReserveAllocations) fun agree => do
    let ctx : Ctx := { agree := agree }
    let rel ← relType ctx ty1 ty2
    let goal := mkApp2 rel (mkConst cName cLvls) (mkConst pName pLvls)
    let proof ← try paramExpr ctx v1 v2
      catch e => throwError "in {cName}: {e.toMessageData}"
    let fullTy ← mkForallFVars #[agree] goal
    let fullProof ← mkLambdaFVars #[agree] proof
    return (fullTy, fullProof)"""
new_provedecl = """  let (fullTy, fullProof) ← withLocalDeclD `agree (mkConst ``V2.ClientProof.TryReserveAllocations) fun agree => do
    if cName == ``AspisV2Client.f5w24_prover.SharedLoPoints.new ||
       cName == ``AspisV2Client.f5w24_prover.BlockDomainF5.new then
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
      return (fullTy, fullProof)"""
assert old_provedecl in eng, "old_provedecl not found"
eng = eng.replace(old_provedecl, new_provedecl, 1)

(out / "IsoEngine8.lean").write_text(eng)

# ---------------------------------------------------------------------------
# 2. IsoBatch8a.lean
# ---------------------------------------------------------------------------
b1 = (c6 / "IsoBatch1.lean").read_text()
b1 = b1.replace("import IsoEngine", "import IsoEngine8", 1)
b1 = b1.replace("V2.ClientProof.Iso V2.ClientProof.Iso.Engine",
                "V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8 V2.ClientProof.Iso8.Engine")
b1 = b1.replace("namespace V2.ClientProof.Iso.GenThm", "namespace V2.ClientProof.Iso8.GenThm8")
b1 = b1.replace("end V2.ClientProof.Iso.GenThm", "end V2.ClientProof.Iso8.GenThm8")
b1 = b1.replace("V2.ClientProof.Iso.GenThm.", "V2.ClientProof.Iso8.GenThm8.")
b1 = b1.replace("V2.ClientProof.Iso.GenRel.", "V2.ClientProof.Iso8.GenRel8.")
b1 = b1.replace("GenThm.", "GenThm8.")
b1 = b1.replace("GenRel.", "GenRel8.")
b1 = b1.replace("ClientProverAgreement", "TryReserveAllocations")

# Inject symbolic proof of `build_pool_v1_pair_forest_copy_row_schedule_v1` using
# `alloc_try_reserve_copy_links` (exact element type PoolV1PairCopyRowLinkV1, len ≤ 127, +72)
# BEFORE `derive_balanced_d` runs!
schedule_pre = """-- Pre-prove `build_pool_v1_pair_forest_copy_row_schedule_v1` subcalls, then discharge
-- its single `Vec::try_reserve_exact` call via `TryReserveAllocations.copy_links_{client,prover}`.
run_cmd liftTermElabM do
  let preRoots := [
    ``AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1,
    ``AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths,
    ``AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0,
    ``AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1,
    ``AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts
  ]
  let mut st : IsoState := {}
  for r in preRoots do
    let (thm, st') ← (proveDecl r).run st
    st := st'
    logInfo m!"PRE OK {thm}"

namespace V2.ClientProof.Iso8.ScheduleHelpers

private theorem admissible_eq_ok {B : Type} (v : B) (P : Prop) :
    Lean.Order.admissible (fun r : Result B => r = ok v → P) := by
  intro c hc hAll hEq
  unfold Result at c hc hAll hEq
  exact hAll _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc hEq) rfl

private theorem ok_bind_elim {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (Std.bind x f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | div =>
    rw [bind_div] at h
    have hm := congrArg Result.match h
    simp [Result.match.div, Result.match.ok] at hm
  | vis e k =>
    rw [bind_vis] at h
    have hm := congrArg Result.match h
    simp [Result.match.vis, Result.match.ok] at hm
  | ret a =>
    rw [bind_ok] at h
    exact ⟨a, rfl, h⟩

private theorem ok_cf_elim {α β : Type} {x : Result (ControlFlow α β)}
    {f : α → Result β} {b : β}
    (h : (Std.bind x (fun | .cont a => f a | .done r => ok r)) = ok b) :
    (∃ a, x = ok (.cont a) ∧ f a = ok b) ∨ x = ok (.done b) := by
  obtain ⟨cf, hcf, hf⟩ := ok_bind_elim h
  cases cf with
  | cont a => exact Or.inl ⟨a, hcf, hf⟩
  | done r =>
    have hr := Result.ok_injective hf
    subst hr
    exact Or.inr hcf

private theorem copy_schedule_v1_len_le_127 :
    ∀ val,
      AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 =
        ok (core.result.Result.Ok val) →
      val.val.length ≤ 127 := by
  intro val h
  unfold AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 at h
  have hloop : ∀ (iter : core.ops.range.Range Usize)
      (links : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1),
      AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1
        iter links = ok (core.result.Result.Ok val) → val.val.length ≤ 127 := by
    have hind := @loop.fixpoint_induct
      (core.ops.range.Range Usize × alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
      (core.result.Result (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
        AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
      (fun p => AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body p.1 p.2)
      (fun f => ∀ p, f p = ok (core.result.Result.Ok val) → val.val.length ≤ 127)
    intro iter links hl
    refine hind ?_ ?_ (iter, links) hl
    · exact Lean.Order.admissible_pi_apply
        (fun _ r => r = ok (core.result.Result.Ok val) → val.val.length ≤ 127)
        (fun _ => admissible_eq_ok (core.result.Result.Ok val) (val.val.length ≤ 127))
    · intro f ih p hp
      dsimp only at hp
      rcases ok_cf_elim hp with ⟨q, hbody, hfq⟩ | hbody
      · exact ih q hfq
      · unfold AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1_loop1.body at hbody
        obtain ⟨⟨opt, iter1⟩, _, hbody⟩ := ok_bind_elim hbody
        cases opt with
        | some level =>
          obtain ⟨o1, _, hbody⟩ := ok_bind_elim hbody
          cases o1 with
          | none =>
            have hc := ControlFlow.done.inj (Result.ok_injective hbody)
            cases hc
          | some row =>
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            cases Result.ok_injective hbody
        | none =>
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨o1, _, hbody⟩ := ok_bind_elim hbody
          cases o1 with
          | none =>
            have hc := ControlFlow.done.inj (Result.ok_injective hbody)
            cases hc
          | some row =>
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
            obtain ⟨links12, _, hbody⟩ := ok_bind_elim hbody
            by_cases hne : alloc.vec.Vec.len links12 ≠ AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1
            · have hb : (alloc.vec.Vec.len links12 != AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1) = true :=
                bne_iff_ne.mpr hne
              simp only [hb, ↓reduceIte] at hbody
              have hc := ControlFlow.done.inj (Result.ok_injective hbody)
              cases hc
            · push Not at hne
              have hb : (alloc.vec.Vec.len links12 != AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1) = false := by
                simp [hne]
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbody
              obtain ⟨r, _, hbody⟩ := ok_bind_elim hbody
              obtain ⟨cf, hcf, hbody⟩ := ok_bind_elim hbody
              cases r with
              | Ok _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                have hcf' := Result.ok_injective hcf
                subst hcf'
                have heq := core.result.Result.Ok.inj (ControlFlow.done.inj (Result.ok_injective hbody))
                subst heq
                have hval : links12.val.length = 127 := by
                  have hv := congrArg UScalar.val hne
                  unfold AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1 at hv
                  simpa [alloc.vec.Vec.len] using hv
                omega
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
                have hcf' := Result.ok_injective hcf
                subst hcf'
                obtain ⟨r1, hr1, hbody⟩ := ok_bind_elim hbody
                simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, bind_tc_ok] at hr1
                have hr1' := Result.ok_injective hr1
                subst hr1'
                have hc := ControlFlow.done.inj (Result.ok_injective hbody)
                cases hc
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  obtain ⟨_, _, h⟩ := ok_bind_elim h
  exact hloop _ _ h

private theorem vec_push_len {α : Type} (v v' : alloc.vec.Vec α) (x : α)
    (h : alloc.vec.Vec.push v x = ok v') : v'.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have heq := Result.ok_injective h; subst heq; simp
  · have hm := congrArg Result.match h
    simp [Result.fail, Result.match.vis, Result.match.ok] at hm

private theorem links_without_private_paths_len_le
    (s : Slice AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (out : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (h : AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths s = ok out) :
    out.val.length ≤ s.val.length := by
  have hloop : ∀ (links : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
      (idx : Usize),
      AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop s links idx = ok out →
      links.val.length ≤ idx.val → idx.val ≤ s.val.length → out.val.length ≤ s.val.length := by
    have hind := @loop.fixpoint_induct
      (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize)
      (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
      (fun p => AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body s p.1 p.2)
      (fun f => ∀ p, f p = ok out → p.1.val.length ≤ p.2.val → p.2.val ≤ s.val.length → out.val.length ≤ s.val.length)
    intro links idx hl h1 h2
    refine hind ?_ ?_ (links, idx) hl h1 h2
    · exact Lean.Order.admissible_pi_apply
        (fun (p : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize) r =>
          r = ok out → p.1.val.length ≤ p.2.val → p.2.val ≤ s.val.length → out.val.length ≤ s.val.length)
        (fun p => admissible_eq_ok out (p.1.val.length ≤ p.2.val → p.2.val ≤ s.val.length → out.val.length ≤ s.val.length))
    · intro f ih p hp hle1 hle2
      dsimp only at hp
      rcases ok_cf_elim hp with ⟨q, hbody, hfq⟩ | hbody
      · unfold AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body at hbody
        by_cases hlt : p.2 < Slice.len s
        · simp only [hlt, ↓reduceIte] at hbody
          obtain ⟨link, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨⟨kind, b⟩, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨links1, hlinks1, hbody⟩ := ok_bind_elim hbody
          obtain ⟨idx1, hidx1, hbody⟩ := ok_bind_elim hbody
          have hq := ControlFlow.cont.inj (Result.ok_injective hbody)
          subst hq
          have hidx1_val : idx1.val = p.2.val + 1 := by
            have heq := Result.ok_injective hidx1
            subst heq
            have hlt_v : p.2.val < s.val.length := hlt
            have hs_lt : s.val.length ≤ Usize.max := s.property
            have hlt2 : p.2.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
              have hmax : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
                rcases System.Platform.numBits_eq with hnb' | hnb' <;>
                  simp [Usize.max, Usize.numBits, UScalarTy.numBits, hnb']
              omega
            change (UScalar.wrapping_add p.2 1#usize).val = p.2.val + 1
            rw [UScalar.wrapping_add_val_eq]
            exact Nat.mod_eq_of_lt (by simpa [UScalar.size, Usize.size, Usize.numBits] using hlt2)
          have hlinks1_le : links1.val.length ≤ p.1.val.length + 1 := by
            cases b with
            | true =>
              simp only [↓reduceIte] at hlinks1
              have heq := Result.ok_injective hlinks1; subst heq; omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hlinks1
              have hp_len := vec_push_len p.1 links1 _ hlinks1
              omega
          have hlt_v : p.2.val < s.val.length := hlt
          exact ih (links1, idx1) hfq (by dsimp only; omega) (by dsimp only; omega)
        · simp only [hlt, ↓reduceIte] at hbody
          cases Result.ok_injective hbody
      · unfold AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths_loop.body at hbody
        by_cases hlt : p.2 < Slice.len s
        · simp only [hlt, ↓reduceIte] at hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
          cases Result.ok_injective hbody
        · simp only [hlt, ↓reduceIte] at hbody
          have heq := ControlFlow.done.inj (Result.ok_injective hbody)
          subst heq
          omega
  exact hloop (alloc.vec.Vec.new _) 0#usize h (by simp [alloc.vec.Vec.new]) (Nat.zero_le _)

private theorem vec_index_mut_preserves_len {α : Type}
    (v : alloc.vec.Vec α) (k : Usize) (x : α) (bk : α → alloc.vec.Vec α)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v k = ok (x, bk)) :
    ∀ y, (bk y).val.length = v.val.length := by
  intro y
  unfold alloc.vec.Vec.index_mut core.slice.index.SliceIndexUsizeSlice at h
  dsimp only [core.slice.index.SliceIndex.index_mut] at h
  obtain ⟨⟨el, s_bk⟩, him, hret⟩ := ok_bind_elim h
  unfold core.slice.index.Usize.index_mut Slice.index_mut_usize at him
  obtain ⟨_, _, hset⟩ := ok_bind_elim him
  have h1 := Result.ok_injective hset
  cases h1
  have h2 := Result.ok_injective hret
  cases h2
  simp [Slice.set, Slice.setAtNat, alloc.vec.Vec.val]

private theorem forest_schedule_loop0_len_eq
    (links out : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (idx : Usize)
    (h : AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0
      links idx = ok out) :
    out.val.length = links.val.length := by
  have hind := @loop.fixpoint_induct
    (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize)
    (alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (fun p => AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body p.1 p.2)
    (fun f => ∀ p, f p = ok out → out.val.length = p.1.val.length)
  refine hind ?_ ?_ (links, idx) h
  · exact Lean.Order.admissible_pi_apply
      (fun (p : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 × Usize) r =>
        r = ok out → out.val.length = p.1.val.length)
      (fun p => admissible_eq_ok out (out.val.length = p.1.val.length))
  · intro f ih p hp
    dsimp only at hp
    rcases ok_cf_elim hp with ⟨q, hbody, hfq⟩ | hbody
    · unfold AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body at hbody
      by_cases hlt : p.2 < alloc.vec.Vec.len p.1
      · simp only [hlt, ↓reduceIte] at hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨ls1, hls1, hbody⟩ := ok_bind_elim hbody
        have hlen1 : ls1.val.length = p.1.val.length := by
          split at hls1
          · obtain ⟨_, _, hls1⟩ := ok_bind_elim hls1
            obtain ⟨_, _, hls1⟩ := ok_bind_elim hls1
            obtain ⟨⟨x, bk⟩, hmut, hls1⟩ := ok_bind_elim hls1
            obtain ⟨_, _, hls1⟩ := ok_bind_elim hls1
            have heq := Result.ok_injective hls1; subst heq
            exact vec_index_mut_preserves_len p.1 p.2 x bk hmut _
          · have heq := Result.ok_injective hls1; subst heq; rfl
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨ls2, hls2, hbody⟩ := ok_bind_elim hbody
        have hlen2 : ls2.val.length = ls1.val.length := by
          split at hls2
          · obtain ⟨_, _, hls2⟩ := ok_bind_elim hls2
            obtain ⟨_, _, hls2⟩ := ok_bind_elim hls2
            obtain ⟨⟨x, bk⟩, hmut, hls2⟩ := ok_bind_elim hls2
            obtain ⟨_, _, hls2⟩ := ok_bind_elim hls2
            have heq := Result.ok_injective hls2; subst heq
            exact vec_index_mut_preserves_len ls1 p.2 x bk hmut _
          · have heq := Result.ok_injective hls2; subst heq; rfl
        obtain ⟨idx1, _, hbody⟩ := ok_bind_elim hbody
        have hq := ControlFlow.cont.inj (Result.ok_injective hbody)
        subst hq
        rw [ih (ls2, idx1) hfq, hlen2, hlen1]
      · simp only [hlt, ↓reduceIte] at hbody
        cases Result.ok_injective hbody
    · unfold AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0.body at hbody
      by_cases hlt : p.2 < alloc.vec.Vec.len p.1
      · simp only [hlt, ↓reduceIte] at hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        obtain ⟨_, _, hbody⟩ := ok_bind_elim hbody
        cases Result.ok_injective hbody
      · simp only [hlt, ↓reduceIte] at hbody
        have heq := ControlFlow.done.inj (Result.ok_injective hbody)
        subst heq; rfl

end V2.ClientProof.Iso8.ScheduleHelpers

namespace V2.ClientProof.Iso8.GenThm8

private theorem usize_wrapping_mul_3_24 : Std.Usize.wrapping_mul 3#usize 24#usize = 72#usize := by
  apply UScalar.val_eq_imp
  change (UScalar.wrapping_mul 3#usize 24#usize).val = (72#usize).val
  rw [UScalar.wrapping_mul_val_eq]
  rcases System.Platform.numBits_eq with hnb | hnb <;>
    simp [Usize.size, Usize.numBits, hnb]

theorem AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
    (halloc : TryReserveAllocations) :
    RelResult
      (RelCoreResult
        (RelVec GenRel8.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
        GenRel8.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
      _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
      _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 := by
  unfold _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
         _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1
  have hsched := GenThm8.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 halloc
  cases hc0 : _root_.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
  | div =>
    rw [hc0] at hsched
    cases hp0 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
    | div => simp [bind_div, RelResult, Result.match.div]
    | _ => rw [hp0] at hsched; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hsched
  | vis e k =>
    rw [hc0] at hsched
    cases hp0 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
    | vis e2 k2 =>
      rw [hp0] at hsched; simp only [RelResult, Result.match.vis] at hsched; subst hsched
      simp [bind_vis, RelResult, Result.match.vis]
    | _ => rw [hp0] at hsched; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hsched
  | ret r1 =>
    rw [hc0] at hsched
    cases hp0 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.build_pool_v1_pair_copy_row_schedule_v1 with
    | div => rw [hp0] at hsched; simp [RelResult, Result.match.div, Result.match.ok] at hsched
    | vis _ _ => rw [hp0] at hsched; simp [RelResult, Result.match.vis, Result.match.ok] at hsched
    | ret r2 =>
      rw [hp0] at hsched; simp only [RelResult, Result.match.ok] at hsched
      simp only [bind_ok]
      cases r1 with
      | Err e1 =>
        cases r2 with
        | Ok _ => exact False.elim hsched
        | Err e2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          exact relResult_ok hsched
      | Ok val1 =>
        cases r2 with
        | Err _ => exact False.elim hsched
        | Ok val2 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hval1_len : val1.val.length ≤ 127 := ScheduleHelpers.copy_schedule_v1_len_le_127 val1 hc0
          have hsched_slice : RelSlice GenRel8.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1
              (alloc.vec.Vec.deref val1) (alloc.vec.Vec.deref val2) := by
            simpa [RelCoreResult, RelVec, RelSlice, alloc.vec.Vec.deref] using hsched
          have hfilt := GenThm8.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths halloc
            (alloc.vec.Vec.deref val1) (alloc.vec.Vec.deref val2) hsched_slice
          cases hf1 : _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val1) with
          | div =>
            rw [hf1] at hfilt
            cases hf2 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val2) with
            | div => simp [bind_div, RelResult, Result.match.div]
            | _ => rw [hf2] at hfilt; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hfilt
          | vis _ _ =>
            rw [hf1] at hfilt
            cases hf2 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val2) with
            | vis _ _ =>
              rw [hf2] at hfilt; simp only [RelResult, Result.match.vis] at hfilt; subst hfilt
              simp [bind_vis, RelResult, Result.match.vis]
            | _ => rw [hf2] at hfilt; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hfilt
          | ret ls1 =>
            rw [hf1] at hfilt
            cases hf2 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.links_without_private_paths (alloc.vec.Vec.deref val2) with
            | div => rw [hf2] at hfilt; simp [RelResult, Result.match.div, Result.match.ok] at hfilt
            | vis _ _ => rw [hf2] at hfilt; simp [RelResult, Result.match.vis, Result.match.ok] at hfilt
            | ret ls2 =>
              rw [hf2] at hfilt; simp only [RelResult, Result.match.ok] at hfilt
              simp only [bind_ok]
              have hls1_len : ls1.val.length ≤ 127 :=
                le_trans (ScheduleHelpers.links_without_private_paths_len_le _ _ hf1) (by simpa [alloc.vec.Vec.deref] using hval1_len)
              have hlp0 := GenThm8.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0
                halloc ls1 ls2 hfilt 0#usize 0#usize rfl
              cases hl1 : _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls1 0#usize with
              | div =>
                rw [hl1] at hlp0
                cases hl2 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls2 0#usize with
                | div => simp [bind_div, RelResult, Result.match.div]
                | _ => rw [hl2] at hlp0; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hlp0
              | vis _ _ =>
                rw [hl1] at hlp0
                cases hl2 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls2 0#usize with
                | vis _ _ =>
                  rw [hl2] at hlp0; simp only [RelResult, Result.match.vis] at hlp0; subst hlp0
                  simp [bind_vis, RelResult, Result.match.vis]
                | _ => rw [hl2] at hlp0; simp [RelResult, Result.match.div, Result.match.ok, Result.match.vis] at hlp0
              | ret links1_c =>
                rw [hl1] at hlp0
                cases hl2 : _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop0 ls2 0#usize with
                | div => rw [hl2] at hlp0; simp [RelResult, Result.match.div, Result.match.ok] at hlp0
                | vis _ _ => rw [hl2] at hlp0; simp [RelResult, Result.match.vis, Result.match.ok] at hlp0
                | ret links1_p =>
                  rw [hl2] at hlp0; simp only [RelResult, Result.match.ok] at hlp0
                  simp only [bind_ok, lift]
                  have hlinks1_len : links1_c.val.length ≤ 127 := by
                    rw [ScheduleHelpers.forest_schedule_loop0_len_eq ls1 links1_c 0#usize hl1]; exact hls1_len
                  have h72_c : Std.Usize.wrapping_mul 3#usize
                      _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 72#usize := by
                    unfold _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
                    exact usize_wrapping_mul_3_24
                  have h72_p : Std.Usize.wrapping_mul 3#usize
                      _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1 = 72#usize := by
                    unfold _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1
                    exact usize_wrapping_mul_3_24
                  rw [h72_c, h72_p]
                  apply relResult_bind (alloc_try_reserve_copy_links halloc _ links1_c links1_p hlp0 hlinks1_len)
                  intro pr1 pr2 hpr
                  rcases pr1 with ⟨rc1, links2_c⟩
                  rcases pr2 with ⟨rc2, links2_p⟩
                  rcases hpr with ⟨hrc, hlinks2⟩
                  cases rc1 with
                  | Err _ => cases rc2 with | Ok _ => exact False.elim hrc | Err _ => exact relResult_ok trivial
                  | Ok _ =>
                    cases rc2 with
                    | Err _ => exact False.elim hrc
                    | Ok _ =>
                      apply relResult_bind
                        (GenThm8.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1
                          halloc links2_c links2_p hlinks2 none none trivial 0#usize 0#usize rfl)
                      intro p1 p2 hp
                      rcases p1 with ⟨links3_c, fail_c⟩
                      rcases p2 with ⟨links3_p, fail_p⟩
                      rcases hp with ⟨hlinks3, hfail⟩
                      cases fail_c with
                      | some ef1 =>
                        cases fail_p with
                        | none => exact False.elim hfail
                        | some ef2 => exact relResult_ok hfail
                      | none =>
                        cases fail_p with
                        | some _ => exact False.elim hfail
                        | none =>
                          have hlen_eq : alloc.vec.Vec.len links3_c = alloc.vec.Vec.len links3_p := by
                            apply UScalar.val_eq_imp
                            simpa [alloc.vec.Vec.len] using hlinks3.length_eq
                          have hconst : _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 =
                              _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 := by
                            unfold _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1
                                   _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1
                            rfl
                          have hbranch :
                              RelResult
                                (RelCoreResult
                                  (RelVec GenRel8.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
                                  GenRel8.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
                                (if (alloc.vec.Vec.len links3_c != _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true then
                                  ok (core.result.Result.Err _root_.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1.Shape)
                                else do
                                  let r2 ← _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts links3_c.deref
                                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
                                  match cf1 with
                                  | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok links3_c)
                                  | core.ops.control_flow.ControlFlow.Break residual =>
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                      (alloc.vec.Vec _root_.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
                                      (core.convert.FromSame _root_.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
                                      residual)
                                (if (alloc.vec.Vec.len links3_p != _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true then
                                  ok (core.result.Result.Err _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1.Shape)
                                else do
                                  let r2 ← _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts links3_p.deref
                                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
                                  match cf1 with
                                  | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok links3_p)
                                  | core.ops.control_flow.ControlFlow.Break residual =>
                                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                      (alloc.vec.Vec _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
                                      (core.convert.FromSame _root_.AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1)
                                      residual) := by
                            by_cases hne : alloc.vec.Vec.len links3_c ≠ _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1
                            · have hne_p : alloc.vec.Vec.len links3_p ≠ _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 := by
                                rw [← hlen_eq, ← hconst]; exact hne
                              have h1 : (alloc.vec.Vec.len links3_c != _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true :=
                                bne_iff_ne.mpr hne
                              have h2 : (alloc.vec.Vec.len links3_p != _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = true :=
                                bne_iff_ne.mpr hne_p
                              simp only [h1, h2, ↓reduceIte]
                              exact relResult_ok trivial
                            · push Not at hne
                              have heq_p : alloc.vec.Vec.len links3_p = _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1 := by
                                rw [← hlen_eq, ← hconst]; exact hne
                              have h1 : (alloc.vec.Vec.len links3_c != _root_.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = false := by
                                simp [hne]
                              have h2 : (alloc.vec.Vec.len links3_p != _root_.AspisV2Prover.aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_COPY_ROW_LINKS_V1) = false := by
                                simp [heq_p]
                              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
                              have hlinks3_slice : RelSlice GenRel8.AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1
                                  (alloc.vec.Vec.deref links3_c) (alloc.vec.Vec.deref links3_p) := by
                                simpa [RelVec, RelSlice, alloc.vec.Vec.deref] using hlinks3
                              apply relResult_bind
                                (GenThm8.AspisV2Client.aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts halloc
                                  (alloc.vec.Vec.deref links3_c) (alloc.vec.Vec.deref links3_p) hlinks3_slice)
                              intro ec1 ec2 hec
                              cases ec1 <;> cases ec2
                              · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                                exact relResult_ok hlinks3
                              · exact False.elim hec
                              · exact False.elim hec
                              · simp only [core.result.Result.Insts.CoreOpsTry.branch,
                                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                                  core.convert.FromSame.from, bind_ok, bind_tc_ok]
                                exact relResult_ok hec
                          exact hbranch

end V2.ClientProof.Iso8.GenThm8

"""
b1 = b1.replace("-- Phase 1a:", schedule_pre + "-- Phase 1a:", 1)
(out / "IsoBatch8a.lean").write_text(b1)

# ---------------------------------------------------------------------------
# 3. IsoBatch8b.lean
# ---------------------------------------------------------------------------
b2 = (c6 / "IsoBatch2.lean").read_text()
b2 = b2.replace("import IsoBatch1", "import IsoBatch8a", 1)
b2 = b2.replace("V2.ClientProof.Iso V2.ClientProof.Iso.Engine",
                "V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8 V2.ClientProof.Iso8.Engine")
b2 = b2.replace("namespace V2.ClientProof.Iso.GenThm", "namespace V2.ClientProof.Iso8.GenThm8")
b2 = b2.replace("end V2.ClientProof.Iso.GenThm", "end V2.ClientProof.Iso8.GenThm8")
b2 = b2.replace("V2.ClientProof.Iso.GenThm.", "V2.ClientProof.Iso8.GenThm8.")
b2 = b2.replace("V2.ClientProof.Iso.GenRel.", "V2.ClientProof.Iso8.GenRel8.")
b2 = b2.replace("GenThm.", "GenThm8.")
b2 = b2.replace("GenRel.", "GenRel8.")
b2 = b2.replace("ClientProverAgreement", "TryReserveAllocations")
(out / "IsoBatch8b.lean").write_text(b2)

# ---------------------------------------------------------------------------
# 4. MonoIso8.lean
# ---------------------------------------------------------------------------
mi = (c6 / "MonoIso.lean").read_text()
mi = mi.replace("import IsoBatch2\nimport WorkerEquivalence",
                "import IsoBatch8b\nimport WorkerEquivalence", 1)
mi = mi.replace("namespace V2.ClientProof.Iso\n",
                "namespace V2.ClientProof.Iso8\nopen V2.ClientProof V2.ClientProof.Iso\n", 1)
mi = mi.replace("end V2.ClientProof.Iso", "end V2.ClientProof.Iso8", 1)
mi = mi.replace("GenThm.", "GenThm8.")
mi = mi.replace("GenRel.", "GenRel8.")
mi = mi.replace("ClientProverAgreement", "TryReserveAllocations")

# Update sharedLo_from_new to pass sharedLenValid_1024 and sharedLenValid_256
mi = mi.replace(
    "have hrel := GenThm8.AspisV2Client.f5w24_prover.SharedLoPoints.new agree 1024#usize 1024#usize rfl",
    "have hrel := GenThm8.AspisV2Client.f5w24_prover.SharedLoPoints.new agree 1024#usize 1024#usize rfl sharedLenValid_1024",
    1,
)
mi = mi.replace(
    "have hrel := GenThm8.AspisV2Client.f5w24_prover.SharedLoPoints.new agree 256#usize 256#usize rfl",
    "have hrel := GenThm8.AspisV2Client.f5w24_prover.SharedLoPoints.new agree 256#usize 256#usize rfl sharedLenValid_256",
    1,
)

# Replace rel_sameSecrets with rel_exactSecrets (zero hypotheses!)
old_sec = """theorem rel_sameSecrets (agree : TryReserveAllocations) (x : Seeded.Inputs)
    (c : Seeded.CSecrets) (p : Seeded.PSecrets) (h : Seeded.sameSecrets x c p) :
    GenRel8.AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets c p := by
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
    GenRel8.AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets c p := by
  rcases h with ⟨hmn1, hmn2, hf, hl⟩
  refine ⟨?_, hf, hl⟩
  change RelArray Eq c.mask_nonce p.mask_nonce
  rw [hmn1, hmn2]; exact relArray_u8_refl _"""
assert old_sec in mi, "old_sec not found"
mi = mi.replace(old_sec, new_sec, 1)

# Replace the 3 agree.* calls in Step 11 (hBoxDebug, vec_into_boxed_slice, box_array_try_from)
old_step11 = """                          have hM31Clone := GenThm8.AspisV2Client.aspis_core.field.M31.Insts.CoreCloneClone agree
                          have hM31Debug := GenThm8.AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug agree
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
                              (GenThm8.AspisV2Client.aspis_core.field.M31.ZERO agree)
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

new_step11 = """                          have hM31Clone := GenThm8.AspisV2Client.aspis_core.field.M31.Insts.CoreCloneClone agree
                          have hArrClone := rel_CloneArray _ _ Eq 1024#usize 1024#usize rfl _ _ hM31Clone
                          have hBoxDebug := rel_box_slice_array_m31_debug
                          have hZeroRow : RelArray Eq
                              (Std.Array.repeat 1024#usize AspisV2Client.aspis_core.field.M31.ZERO)
                              (Std.Array.repeat 1024#usize AspisV2Prover.aspis_core.field.M31.ZERO) :=
                            rel_Array_repeat _ _ Eq 1024#usize 1024#usize rfl _ _
                              (GenThm8.AspisV2Client.aspis_core.field.M31.ZERO agree)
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

# Replace reservedSuffix_of_agree with reservedSuffix8_of_alloc (no CrossTypeParametricity, no BitReversalTotal!)
old_end = """theorem reservedSuffix_of_agree (agree : TryReserveAllocations)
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

new_end = """theorem reservedSuffix8_of_alloc
    (H : MultiRho3.Hash) (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (alloc : HonestDeviceAllocations8 w lo hi)
    (seed : Interval.Seed) :
    Seeded.reservedSuffix7 H w s t lo hi seed := by
  intro v _ x _ _ c p hexact _ _
  obtain ⟨hlo, hiC, hhiC, hhi⟩ := sharedLo_from_new alloc.try_reserve w alloc.worker_scratch lo hi
    alloc.shared_lo_1024 alloc.shared_lo_256
  have hreq : ∀ st b sa,
      ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c =
        .ok (.Ok (st, b, sa)) → Interval.reversals :=
    fun _ _ _ _ => bitReversalTotal_proved
  rw [Interval.Split.remainingEqMono_of_req H drop_transparent_proved w alloc.worker_scratch hiC hhiC s t v x c hreq]
  exact finish_eq_of_relResult _ _
    (monoEqProver alloc.try_reserve H s t w.shared1024 hiC lo hi hlo hhi v x c p (rel_exactSecrets x c p hexact))

#print axioms reservedSuffix8_of_alloc"""
assert old_end in mi, "old_end not found"
mi = mi.replace(old_end, new_end, 1)

(out / "MonoIso8.lean").write_text(mi)
print("Generated IsoEngine8.lean, IsoBatch8a.lean, IsoBatch8b.lean, MonoIso8.lean")
