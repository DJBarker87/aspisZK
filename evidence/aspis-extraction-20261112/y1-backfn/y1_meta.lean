/-
Y1, gate (ix) companion: a Lean metaprogram over ELABORATED terms (Lean 4.36.0-rc2, the Aeneas library of the pin).
Not a proof; it reads declarations and prints facts about them.

Instantiated by y1_meta.sh, which replaces the two markers below:
  the import marker (a module of a compiled emission, or nothing for the library alone),
  the prefix marker (the name prefix whose definitions are walked: `Aeneas.Std` or the emission namespace).

Modes (both run):
  T lines  the type of every non-theorem constant under `Aeneas.Std` (library signatures for the text gate),
           one line each, printed with full names: T <name> <kind> <type>. Written only when Y1_DUMP=1.
  U lines  every binder in the value of a definition under the prefix that is NOT used in its scope and whose type
           is a function type, or a product with a function-type component (an Aeneas backward function or a
           tuple that carries one): U <definition> <lam|let> <binder> <back|callable> <type>. `back`: some function
           component has a final codomain that is not `Result _` (a backward function); `callable`: all return
           `Result _` (a Rust callable as a Lean function, not a give-back). A lambda whose body is a type (a match
           motive) is not reported.
           The Aeneas `do` elaborator turns `let (a, b) ← e` into `Std.bind e (Std.uncurry fun a b => ..)`, so a `_`
           component is a lambda binder here, and an unused one is exactly a dropped component.
  N lines  counts: definitions walked, binders seen, binders with a function component.
-/
import Aeneas
-- @@IMPORT@@
open Lean Meta

namespace Y1Meta

def setPP (o : Options) : Options :=
  let o := o.setBool `pp.fullNames true
  let o := o.set `pp.width (100000000 : Nat)
  let o := o.setBool `pp.proofs false
  let o := o.setBool `pp.universes false
  o

def fmt (e : Expr) : MetaM String := do
  let f ← withOptions setPP (ppExpr e)
  return (toString f).replace "\n" " "

/-- `t` is a function type that is not a proposition, or a product with such a component. -/
partial def funComp (t : Expr) : MetaM Bool := do
  let t := (← instantiateMVars t).consumeMData
  if t.isForall then
    return !(← isProp t)
  else if t.isAppOfArity ``Prod 2 then
    return (← funComp t.appFn!.appArg!) || (← funComp t.appArg!)
  else
    let t' ← whnfR t
    if t' != t && (t'.isForall || t'.isAppOfArity ``Prod 2) then funComp t' else return false

/-- How a function-component type is classified: `back` when some function component has a final codomain that is
not `Result _` (a pure backward function), `callable` when every function component returns `Result _`. -/
partial def backComp (t : Expr) : MetaM Bool := do
  let t := (← instantiateMVars t).consumeMData
  if t.isForall then
    if ← isProp t then return false
    forallTelescopeReducing t fun _ c => do
      let c ← whnfR c
      return !(c.isAppOf ``Aeneas.Std.Result)
  else if t.isAppOfArity ``Prod 2 then
    return (← backComp t.appFn!.appArg!) || (← backComp t.appArg!)
  else
    let t' ← whnfR t
    if t' != t && (t'.isForall || t'.isAppOfArity ``Prod 2) then backComp t' else return false

structure St where
  out : Array String := #[]
  binders : Nat := 0
  funBinders : Nat := 0

partial def visit (decl : Name) (st : IO.Ref St) (e : Expr) : MetaM Unit := do
  match e with
  | .lam n t b bi =>
    let fc ← funComp t
    st.modify fun s => { s with binders := s.binders + 1, funBinders := s.funBinders + (if fc then 1 else 0) }
    withLocalDecl n bi t fun x => do
      let body := b.instantiate1 x
      -- a lambda whose body is a type (a match motive, a type family) is not a computation: not reported
      let isFam ← try isType body catch _ => pure false
      if fc && !b.hasLooseBVar 0 && !isFam then
        let ts ← fmt t
        let kind := if (← backComp t) then "back" else "callable"
        st.modify fun s => { s with out := s.out.push s!"U\t{decl}\tlam\t{n}\t{kind}\t{ts}" }
      visit decl st body
  | .letE n t v b _ =>
    visit decl st v
    let fc ← funComp t
    st.modify fun s => { s with binders := s.binders + 1, funBinders := s.funBinders + (if fc then 1 else 0) }
    if fc && !b.hasLooseBVar 0 then
      let ts ← fmt t
      let kind := if (← backComp t) then "back" else "callable"
      st.modify fun s => { s with out := s.out.push s!"U\t{decl}\tlet\t{n}\t{kind}\t{ts}" }
    withLetDecl n t v fun x => visit decl st (b.instantiate1 x)
  | .app .. =>
    e.withApp fun f args => do
      visit decl st f
      for a in args do visit decl st a
  | .mdata _ b => visit decl st b
  | .proj _ _ b => visit decl st b
  | _ => pure ()

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot" | .thmInfo _ => "thm"

def run (pfx : Name) : MetaM Unit := do
  let outPath := (← IO.getEnv "Y1_OUT").getD "y1-meta.tsv"
  let dump := (← IO.getEnv "Y1_DUMP").getD "0" == "1"
  let env ← getEnv
  let all := env.constants.toList
  let h ← IO.FS.Handle.mk outPath .write
  let mut nT := 0
  if dump then
    for (n, ci) in all do
      if (`Aeneas.Std).isPrefixOf n && !n.isInternal then
        match ci with
        | .thmInfo _ => pure ()
        | _ =>
          let ts ← try fmt ci.type catch _ => pure "<pp failed>"
          h.putStrLn s!"T\t{n}\t{kindOf ci}\t{ts}"
          nT := nT + 1
  let st ← IO.mkRef ({} : St)
  let mut nD := 0
  let mut nNoValue := 0
  for (n, ci) in all do
    if pfx.isPrefixOf n && !n.isInternal then
      match ci with
      | .defnInfo v =>
        nD := nD + 1
        try visit n st v.value
        catch ex => h.putStrLn s!"E\t{n}\t{(← ex.toMessageData.toString).replace "\n" " "}"
      | .thmInfo _ => pure ()
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => nNoValue := nNoValue + 1
  let s ← st.get
  for l in s.out do h.putStrLn l
  h.putStrLn s!"N\tprefix {pfx}\ttype lines {nT}\tdefinitions walked {nD}\tnon-definition constants (axiom/opaque/quot) {nNoValue}\tbinders {s.binders}\tbinders with a function component {s.funBinders}\tunused function-component binders {s.out.size}"
  h.flush

end Y1Meta

#eval Y1Meta.run `@@PREFIX@@
