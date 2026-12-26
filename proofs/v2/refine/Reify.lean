import ExecutionTotal

/- Recover the big-step program from the elaborated constants in the environment.
All names in the operational namespace mirror the emitted names. -/
namespace V2.Refine.Reflection
open Lean Meta Elab Command AspisV2

def mirror (n : Name) := n.replacePrefix `AspisV2 `V2.Refine.Code

def digestProjection (n : Name) :=
  n == ``aspis_core.digest.Digest32.digest || n == ``aspis_core.digest.Digest32.digest_into

/-- Check the transitive dependencies of all fragments treated as silent.
The concrete dictionary itself is a value, including in the error mappers.
Applying either of its digest fields requires a separate rule. -/
partial def checkSilent (e : Expr) : StateT NameSet MetaM Unit := do
  for n in e.getUsedConstants do
    if n == ``solana_sha256_hasher.hashv || digestProjection n then
      throwError "unhandled effect: {n}"
    if !(`AspisV2).isPrefixOf n || (← get).contains n then continue
    modify (·.insert n)
    if let some v := (← getConstInfo n).value? then
      try checkSilent v
      catch ex => throwError "{n} depends on {ex.toMessageData}"

def codeTy (t : Expr) : MetaM Expr := do
  unless t.isAppOfArity ``Aeneas.Std.Result 1 do throwError "expected Result, got {t}"
  return mkApp (mkConst ``Program) t.appArg!

def levelTwo (fn : Expr) (i : Nat) :=
  mkConst fn.constName! (fn.constLevels!.set i (.succ (.succ .zero)))

partial def reify (e ty : Expr) : StateT NameSet MetaM Expr := do
  let e := e.consumeMData
  match e with
  | .lam n t b bi =>
    return .lam n t (← reify b (ty.liftLooseBVars 0 1)) bi
  | .letE n t v b nd =>
    checkSilent v
    return .letE n t v (← reify b (ty.liftLooseBVars 0 1)) nd
  | _ => pure ()
  let fn := e.getAppFn
  let some n := fn.constName? | throwError "unexpected head {fn}"
  let a := e.getAppArgs
  if n == ``Aeneas.Std.bind then
    return mkApp4 (mkConst ``Program.seq) a[0]! a[1]! (← reify a[2]! a[0]!) (← reify a[3]! ty)
  if n == ``Aeneas.Std.loop then
    checkSilent a[3]!
    let step := mkApp2 (mkConst ``Aeneas.Std.ControlFlow [0,0]) a[0]! a[1]!
    return mkApp4 (mkConst ``Program.iter) a[0]! a[1]! (← reify a[2]! step) a[3]!
  if n == ``Aeneas.Std.uncurry then
    let tail := a.extract 4 a.size
    for arg in tail do checkSilent arg
    return mkAppN (mkApp4 (levelTwo fn 2) a[0]! a[1]! (← codeTy a[2]!) (← reify a[3]! ty)) tail
  if n == ``ite || n == ``dite then
    checkSilent a[1]!
    checkSilent a[2]!
    return mkApp5 (levelTwo fn 0) (← codeTy a[0]!) a[1]! a[2]! (← reify a[3]! ty) (← reify a[4]! ty)
  if let some info ← getMatcherInfo? n then
    let some pos := info.uElimPos? | throwError "fixed universe: {n}"
    let k := info.numParams
    let .lam x t b bi := a[k]! | throwError "motive: {n}"
    let mut args := a.set! k (.lam x t (← codeTy b) bi)
    for i in [:a.size] do
      if i > k + info.numDiscrs then
        args := args.set! i (← reify a[i]! ty)
      else checkSilent a[i]!
    return mkAppN (levelTwo fn pos) args
  if digestProjection n || ((`AspisV2).isPrefixOf n && (← getEnv).contains (mirror n)) then
    unless a[0]! == mkConst ``SolanaDigest && a[1]! == mkConst ``sha do
      throwError "unexpected dictionary for {n}"
    for arg in a.extract 2 a.size do checkSilent arg
    if digestProjection n then return mkApp (mkConst ``Program.digest) a[3]!
    return mkAppN (mkConst (mirror n)) (a.extract 2 a.size)
  checkSilent e
  return mkApp2 (mkConst ``Program.silent) ty e

/-- Verify the concrete fields directly, before any beta or delta reductions
could conceal an extra invocation. -/
def checkMethods : MetaM Unit := do
  let dict := (← getConstInfoDefn ``sha).value
  let inst := (← getConstInfoDefn dict.constName!).value
  unless inst.isAppOfArity ``aspis_core.digest.Digest32.mk 4 do throwError "digest dictionary"
  for i in [2,3] do
    let method := (← getConstInfoDefn inst.getAppArgs[i]!.constName!).value
    lambdaTelescope method fun xs body => do
      unless xs.size == i && body.isAppOfArity ``Aeneas.Std.bind 4 &&
          body.getAppArgs[2]! == mkApp (mkConst ``solana_sha256_hasher.hashv) xs[1]! &&
          body.appArg!.isLambda &&
          body.appArg!.bindingBody! == mkApp (mkConst ``solana_hash.Hash.to_bytes) (.bvar 0) do
        throwError "unexpected digest method {i}"

elab "reflect_execution " id:ident : command => liftTermElabM do
  checkMethods
  let n ← resolveGlobalConstNoOverload id
  let ci ← getConstInfoDefn n
  let e := (ci.value.instantiateLevelParams ci.levelParams [0]).bindingBody!.instantiate1 (mkConst ``SolanaDigest)
  let e := e.bindingBody!.instantiate1 (mkConst ``sha)
  lambdaTelescope e fun xs body => do
    let ty ← inferType body
    let result ← codeTy ty
    let (b,_) ← (reify body ty.appArg!).run {}
    let val ← mkLambdaFVars xs b
    let declTy ← mkForallFVars xs result
    addDecl (.defnDecl {
      «name» := mirror n, type := declTy, value := val, levelParams := [],
      hints := .regular 1, safety := .safe})

end V2.Refine.Reflection
