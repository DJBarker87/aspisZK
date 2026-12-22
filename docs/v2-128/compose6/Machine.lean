import AspisV2Pool.Funs
import AspisV2.Funs
open Aeneas Aeneas.Std
namespace V2.Compose.Codec

theorem sequence {α β : Type} {x : Result α} {y : α} (f : α → Result β)
    (h : x = .ok y) : Aeneas.Std.bind x f = f y := by
  rw [h, bind_ok]

theorem add (x y z : Usize) (h : x.val + y.val = z.val) :
    Usize.wrapping_add x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq,h,Nat.mod_eq_of_lt (UScalar.hSize _)]

theorem mul (x y z : Usize) (h : x.val * y.val = z.val) :
    Usize.wrapping_mul x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_mul_val_eq,h,Nat.mod_eq_of_lt (UScalar.hSize _)]

open Lean Meta Elab Tactic

private def codecHead (e : Expr) (rules : List (Name × Expr × Expr)) : MetaM Expr :=
  whnfHeadPred e (fun t => do
    let n := t.getAppFn.constName?.getD .anonymous
    return ! [ ``Aeneas.Std.bind, ``Aeneas.Std.loop, ``Aeneas.Std.Result.ok, ``Aeneas.Std.lift ].contains n &&
    !rules.any (·.1 == n))

private def scalar (x : Expr) : MetaM Nat := do
  let v ← whnf (← mkAppM ``UScalar.val #[x])
  let some n := v.rawNatLit? | throwError "expected small offset, got {v}"
  return n

private def numeral (n : Nat) : MetaM Expr := do
  let f := mkApp2 (mkConst ``UScalar.ofNat) (mkConst ``UScalarTy.Usize) (mkRawNatLit n)
  let .forallE _ p _ _ ← inferType f | failure
  return mkApp f (← mkDecideProof p)

private def matchesArg (a b : Expr) : MetaM Bool := do
  if a == b then return true
  match Lean.Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok t => return t
  | .error _ => isDefEq a b

private partial def compute (rules : List (Name × Expr × Expr)) (term : Expr) (fuel : Nat) :
    MetaM (Expr × Expr) := do
  if fuel == 0 then throwError "split computation at {term.getAppFn}"
  let e ← codecHead term rules
  let opName := e.getAppFn.constName?.getD .anonymous
  let args := e.getAppArgs
  for (n,l,p) in rules do
    if opName == n && args.size == l.getAppNumArgs &&
        (← (args.zip l.getAppArgs).reverse.allM fun (a,b) => isDefEq a b) then
      let some (_,_,r) := (← inferType p).eq? | failure
      if r.isAppOf ``Aeneas.Std.Result.ok then return (r.appArg!,p)
      let (y,q) ← compute rules r (fuel - 1)
      return (y,← mkEqTrans p q)
  if opName == ``Aeneas.Std.Result.ok then
    return (e.appArg!,← mkEqRefl e)
  if opName == ``Aeneas.Std.lift then
    let a := e.appArg!
    if a.isAppOf ``Usize.wrapping_add || a.isAppOf ``Usize.wrapping_mul then
      let x := a.appFn!.appArg!
      let y := a.appArg!
      let plus := a.isAppOf ``Usize.wrapping_add
      let i ← scalar x
      let j ← scalar y
      let n := if plus then i+j else i*j
      let z ← numeral n
      let eq := mkApp4 (mkConst (if plus then ``add else ``mul)) x y z (← mkEqRefl (mkRawNatLit n))
      return (z, ← mkCongrArg e.appFn! eq)
    return (a,← mkEqRefl e)
  if opName == ``Aeneas.Std.bind then
    let (y,p) ← compute rules args[2]! (fuel - 1)
    let f := args[3]!
    let q := mkApp6 (mkConst ``sequence) args[0]! args[1]! args[2]! y f p
    let (z,r) ← compute rules (mkApp f y) (fuel - 1)
    return (z, ← mkEqTrans q r)
  if opName == ``Aeneas.Std.loop then
    let eq := mkAppN (mkConst ``Aeneas.Std.loop.eq_def e.getAppFn.constLevels!) args
    let some (_,_,r) := (← inferType eq).eq? | failure
    let (z,p) ← compute rules r (fuel - 1)
    return (z, ← mkEqTrans eq p)
  if opName == ``Bool.rec then throwError "branch {args[3]!}"
  throwError "stopped at {opName} in {term.getAppFn.constName?} with {args.size} arguments"

elab "runCodec" "[" facts:term,* "]" : tactic => withMainContext do
  let mut rules := []
  for fact in facts.getElems do
    let p ← instantiateMVars (← elabTerm fact none)
    let some (_,l,_) := (← inferType p).eq? | throwError "expected equality"
    rules := (l.getAppFn.constName?.getD .anonymous,l,p) :: rules
  let some (_,l,r) := (← getMainTarget).eq? | throwError "expected result"
  withTransparency .all do
    let (y,p) ← compute rules l 400
    unless ← matchesArg y r.appArg! do throwError "unexpected result {y}"
    (← getMainGoal).assign p
    replaceMainGoal []
end V2.Compose.Codec

