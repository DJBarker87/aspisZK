import AspisPinnedTerminalCopyShape
import Lean

/-! A kernel-checked composer for independently proved terminal arithmetic
cells. It only exposes structural field operations; every arithmetic result
comes from a named theorem. Checkpoints keep each invocation small. -/
open Lean Meta Elab Term Tactic Command
namespace AspisRefine.TerminalCertificate

initialize cells : SimplePersistentEnvExtension (String × Name) (Std.HashMap String Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s (k,n) => s.insert k n
    addImportedFn := fun ss => Id.run do
      let mut s := {}
      for es in ss do
        for (k,n) in es do s := s.insert k n
      return s }
initialize facts : SimplePersistentEnvExtension (Expr × Name) (Std.HashMap Expr Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s (k,n) => s.insert k n
    addImportedFn := fun ss => Id.run do
      let mut s := {}
      for es in ss do
        for (k,n) in es do s := s.insert k n
      return s }

elab "terminal_cell " n:ident " cell_key " k:str : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  modifyEnv fun env => cells.addEntry env (k.getString,declName)
elab "terminal_fact " n:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let ci ← liftCoreM <| getConstInfo declName
  let some (_,lhs,_) := ci.type.eq? | throwError "expected equality theorem"
  modifyEnv fun env => facts.addEntry env (lhs,declName)

/-- Reduce only the structural context. Arithmetic and literal words are
kept opaque by the caller's local reducibility attributes. -/
def shape (e : Expr) : MetaM Expr := withTransparency .default <| whnf e

def operation (v : Expr) : MetaM (String × Array Expr) := do
  let f := v.getAppFn
  let args := v.getAppArgs
  match f with
  | .proj ``Add 0 _ => return ("+",args)
  | .proj ``Mul 0 _ => return ("*",args)
  | .proj ``Sub 0 _ => return ("-",args)
  | .proj ``Neg 0 _ => return ("neg",args)
  | _ =>
    if f.isConstOf ``npowRec then
      let n ← reduce args[args.size-2]!
      return ("pow",#[args[args.size-1]!,n])
    return ("",#[])

syntax "terminal_subterm% " term:max " via " "[" num,* "]" : term
elab_rules : term
  | `(terminal_subterm% $root via [$steps:num,*]) => do
      let mut e ← elabTerm root none
      synthesizeSyntheticMVarsNoPostponing
      e ← instantiateMVars e
      for step in steps.getElems do
        let (_,children) ← operation (← shape e)
        let k := step.getNat
        unless k < children.size do throwError "invalid structural subterm path"
        e := children[k]!
      return e

private def cutKey (v : Expr) : MetaM (Option String) := do
  let f := v.getAppFn
  let head := f.constName?.getD .anonymous
  unless [``R0P.g2High, ``R0P.g2Low, ``R0P.copyPatternValuesLiteral,
      ``R0P.SemSource.laneAt].contains head do return none
  let cutLabel := if head == ``R0P.g2High then "high" else if head == ``R0P.g2Low then "low"
    else if head == ``R0P.SemSource.laneAt then "lane" else "pattern"
  let args := v.getAppArgs
  let k ← reduce (mkProj ``Fin 0 args[args.size-1]!)
  return some (cutLabel ++ ";" ++ toString k.natLit!)

private def literal (v : Expr) : MetaM Expr := do
  if v.isAppOfArity ``AspisRefine.PinnedArithmetic.word 8 then
    let args ← v.getAppArgs.mapM fun a => reduce a
    return mkAppN (Lean.mkConst ``AspisRefine.PinnedArithmetic.word) args
  unless v.getAppFn.isConstOf ``QuadraticAlgebra.mk do
    throwError "uncertified terminal leaf: {v}"
  let mut digits := #[]
  for a in [mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 0 v)),
    mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 0 v)),
    mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 0 v)),
    mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 0 v)),
    mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 1 v)),
    mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 1 v)),
    mkProj ``QuadraticAlgebra 0 (mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 1 v)),
    mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 1 (mkProj ``QuadraticAlgebra 1 v))] do
    let d ← withTransparency .all <| reduce (← mkAppM ``ZMod.val #[a])
    let .lit (.natVal _) := d | throwError "nonliteral coordinate"
    digits := digits.push d
  return mkAppN (Lean.mkConst ``AspisRefine.PinnedArithmetic.word) digits

private def digitsKey (v : Expr) : MetaM String := do
  unless v.isAppOfArity ``AspisRefine.PinnedArithmetic.word 8 do
    throwError "expected canonical terminal word"
  let ds ← v.getAppArgs.toList.mapM fun a => do
    let a ← reduce a
    let .lit (.natVal n) := a | throwError "nonliteral word digit {a}"
    return toString n
  return String.intercalate "," ds

private def proofAt (lhs rhs p : Expr) : MetaM Expr := do
  let t ← mkEq lhs rhs
  return mkApp2 (Lean.mkConst ``id [Level.zero]) t p

abbrev Cache := Std.HashMap Expr (Expr × Expr)
private partial def certify (e : Expr) : StateT Cache MetaM (Expr × Expr) := do
  if let some r := (← get)[e]? then return r
  if let some declName := (facts.getState (← getEnv)).get? e then
    let p := Lean.mkConst declName
    let some (_,_,rhs) := (← inferType p).eq? | throwError "invalid terminal fact"
    modify fun s => s.insert e (rhs,p)
    return (rhs,p)
  if e.getAppFn.isConstOf ``R0P.copyResidual then
    let args := e.getAppArgs
    let boundary ← mkAppM ``AspisRefine.PinnedArithmetic.terminal_copy_residual_shape
      #[args[args.size-3]!,args[args.size-2]!,args[args.size-1]!]
    let some (_,_,body) := (← inferType boundary).eq? | throwError "invalid symbolic copy boundary"
    let (value,checked) ← certify body
    let joined ← mkEqTrans boundary checked
    let joined ← proofAt e value joined
    modify fun s => s.insert e (value,joined)
    return (value,joined)
  let v ← shape e
  if let some r := (← get)[v]? then
    let p ← proofAt e r.1 r.2
    modify fun s => s.insert e (r.1,p)
    return (r.1,p)
  if let some cut := ← cutKey v then
    let some declName := (cells.getState (← getEnv)).get? cut
      | throwError "missing named terminal component {cut}"
    let p := Lean.mkConst declName
    let some (_,_,rhs) := (← inferType p).eq? | throwError "invalid component equality"
    let p ← proofAt e rhs p
    modify fun s => (s.insert e (rhs,p)).insert v (rhs,p)
    return (rhs,p)
  let (op,args) ← operation v
  let result ← if op == "" then do
      let w ← literal v
      let p ← proofAt e w (← mkEqRefl w)
      pure (w,p)
    else do
      let mut vals := #[]
      let mut proofs := #[]
      let childCount := if op == "pow" then 1 else args.size
      for i in [:childCount] do
        let (w,p) ← certify args[i]!
        vals := vals.push w
        proofs := proofs.push p
      let mut cellKey := op
      for w in vals do cellKey := cellKey ++ ";" ++ (← digitsKey w)
      if op == "pow" then cellKey := cellKey ++ ";" ++ toString args[1]!.natLit!
      let some declName := (cells.getState (← getEnv)).get? cellKey
        | throwError "missing named terminal cell {cellKey}; source {e}"
      let cell := Lean.mkConst declName
      let some (_,_,rhs) := (← inferType cell).eq? | throwError "invalid cell theorem"
      let joined ← if op == "pow" then do
          let ty ← inferType args[0]!
          withLocalDeclD `x ty fun x => do
            let p ← mkAppM ``HPow.hPow #[x,args[1]!]
            mkCongrArg (← mkLambdaFVars #[x] p) proofs[0]!
        else if op == "neg" then mkCongrArg v.getAppFn proofs[0]!
        else mkAppM ``congrArg₂ #[v.getAppFn,proofs[0]!,proofs[1]!]
      let p ← mkEqTrans joined cell
      let p ← proofAt e rhs p
      pure (rhs,p)
  modify fun s => (s.insert e result).insert v result
  return result

elab "terminal_certificate" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  let some (_,lhs,rhs) := target.eq? | throwError "expected a terminal equality"
  let (r,_) ← (certify lhs).run {}
  unless ← isDefEq r.1 rhs do throwError "terminal certificate has a different result"
  goal.assign (← proofAt lhs rhs r.2)
  replaceMainGoal []
end AspisRefine.TerminalCertificate
