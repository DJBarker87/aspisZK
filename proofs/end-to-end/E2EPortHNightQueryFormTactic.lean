import E2EPortHNightQueryForm
import AspisX1.Funs

/-!
# E2EPortHNightQueryFormTactic — the walk tactic for `QF` goals on emitted code

`night_qf_walk [l₁, …]` proves a goal `QF B (fun O => <unfolded emitted body with instance dig O>)`
bind by bind, from the generic rules of `E2EPortHNightQueryForm` and the `QF` lemmas `lᵢ` of the callees:

* the whole remaining computation is oracle-free → `qf_pure`;
* `let x ← m; k` with `m` oracle-free → `qf_bind_free`;
* `m` a digest call → `qf_bind_sub` with cost 1;
* `m` a callee with a `QF` lemma `lᵢ` → `qf_bind_sub` with that lemma's cost;
* `m` an oracle-parametric term whose value does not depend on the oracle (closure instances,
  `map_err` callbacks that only thread the instance) → `qf_of_indep` by `rfl`;
* `if`/`match` on oracle-free data → `qf_ite` / `split`;
* tail calls → `qf_mono` with the callee lemma.

Budgets are explicit numerals; every side condition is a closed `≤` on numerals (`omega`).
-/

set_option autoImplicit false

namespace AspisE2E.PortH.Night.QueryForm
open AspisX1

open Lean Elab Tactic Meta in
/-- Body of the goal `QF B (fun O => body)`. -/
def qfBody? (t : Expr) : MetaM (Option Expr) := do
  let t ← instantiateMVars t
  unless t.isApp do return none
  match t.appArg!.consumeMData with
  | .lam _ _ b _ => return some b.consumeMData
  | _ => return none

open Lean Elab Tactic Meta in
/-- Head name of an application: a constant, or the projection function of a primitive
projection. -/
def qfHeadName (e : Expr) : MetaM (Option Name) := do
  match e.consumeMData.getAppFn with
  | .const n _ => return some n
  | .proj s i _ =>
    let fields := getStructureFields (← getEnv) s
    if h : i < fields.size then return some (s ++ fields[i]) else return none
  | _ => return none

open Lean Elab Tactic Meta in
/-- Head of the first computation of a bind body, or of a non-bind body. -/
def qfBindHead? (b : Expr) : Option Expr :=
  if b.isAppOfArity ``Bind.bind 6 then some (b.getArg! 4)
  else if b.isAppOfArity ``Aeneas.Std.bind 4 then some (b.getArg! 2)
  else none

open Lean Elab Tactic Meta in
def qfHeads (b : Expr) : MetaM (Option Name × Option Name) := do
  match qfBindHead? b with
  | some m => return (← qfHeadName m, none)
  | none => return (none, ← qfHeadName b)

open Lean Elab Tactic Meta in
/-- Head constant of the body in a lemma's conclusion `QF B (fun O => body)`. -/
def qfLemmaHead? (c : Name) : MetaM (Option Name) := do
  let info ← getConstInfo c
  forallTelescope info.type fun _ concl => do
    let some b ← qfBody? concl | return none
    qfHeadName b

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal is `QF B (fun O => e)` with `e` not mentioning `O` (syntactic check). -/
elab "night_qf_guard_free" : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  if b.hasLooseBVars then throwError "qf: oracle-dependent"

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal is `QF B (fun O => m >>= k)` with `m` not mentioning `O`. -/
elab "night_qf_guard_bind_free" : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let some m := qfBindHead? b | throwError "qf: not a bind"
  if m.hasLooseBVars then throwError "qf: oracle-dependent head"

open Lean Elab Tactic Meta in
/-- Bind whose first computation has head constant `n`. -/
elab "night_qf_guard_bind_const" n:ident : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let (h, _) ← qfHeads b
  unless h == some c do throwError "qf: head mismatch"

open Lean Elab Tactic Meta in
/-- Non-bind body with head constant `n`. -/
elab "night_qf_guard_tail_const" n:ident : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let (_, h) ← qfHeads b
  unless h == some c do throwError "qf: head mismatch"

open Lean Elab Tactic Meta in
/-- Bind whose first computation has the head of lemma `l`'s conclusion. -/
elab "night_qf_guard_bind_lemma" l:ident : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let c ← realizeGlobalConstNoOverloadWithInfo l
  let some lh ← qfLemmaHead? c | throwError "qf: lemma head"
  let (h, _) ← qfHeads b
  unless h == some lh do throwError "qf: head mismatch"

open Lean Elab Tactic Meta in
/-- Non-bind body with the head of lemma `l`'s conclusion. -/
elab "night_qf_guard_tail_lemma" l:ident : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let c ← realizeGlobalConstNoOverloadWithInfo l
  let some lh ← qfLemmaHead? c | throwError "qf: lemma head"
  let (_, h) ← qfHeads b
  unless h == some lh do throwError "qf: head mismatch"

open Lean Elab Tactic Meta in
/-- First computation of a bind is a call covered by one of the lemmas `ls`. -/
elab "night_qf_bind_lemmas" "[" ls:ident,* "]" : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let (h, _) ← qfHeads b
  if h.isNone then throwError "qf: not a bind"
  for l in ls.getElems do
    let c ← realizeGlobalConstNoOverloadWithInfo l
    let some lh ← qfLemmaHead? c | continue
    if h == some lh then
      evalTactic (← `(tactic| (refine qf_bind_sub (by apply $l) (by omega) ?_; intro _)))
      return
  throwError "qf: no bind lemma"

open Lean Elab Tactic Meta in
/-- Tail call covered by one of the lemmas `ls`. -/
elab "night_qf_tail_lemmas" "[" ls:ident,* "]" : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let (_, h) ← qfHeads b
  if h.isNone then throwError "qf: no head"
  for l in ls.getElems do
    let c ← realizeGlobalConstNoOverloadWithInfo l
    let some lh ← qfLemmaHead? c | continue
    if h == some lh then
      evalTactic (← `(tactic| (refine qf_mono (by apply $l) (by omega))))
      return
  throwError "qf: no tail lemma"

open Lean Elab Tactic Meta in
/-- The body (or the first computation of a bind body) is a `match` on a local variable:
case-split that variable (structure eta for tuples, constructors otherwise). -/
elab "night_qf_cases_discr" : tactic => do
  let some b ← qfBody? (← getMainTarget) | throwError "qf: not a QF goal"
  let cands := match qfBindHead? b with
    | some m => #[b, m.consumeMData]
    | none => #[b]
  for e in cands do
    if e.isAppOfArity ``Aeneas.Std.uncurry 5 then
      let d := (e.getArg! 4).consumeMData
      if d.isFVar then
        liftMetaTactic fun g => do
          let gs ← g.cases d.fvarId!
          return gs.toList.map (·.mvarId)
        return
    if let some app ← matchMatcherApp? e then
      for d in app.discrs do
        let d := d.consumeMData
        if d.isFVar then
          liftMetaTactic fun g => do
            let gs ← g.cases d.fvarId!
            return gs.toList.map (·.mvarId)
          return
  throwError "qf: no match on a local variable"

open Lean Elab Tactic Meta in
/-- Reduce `uncurry f (a, b)` to `f a b` anywhere in the goal (a definitional `change`). -/
elab "night_qf_uncurry_pair" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  let t' := t.replace fun e =>
    if e.isAppOfArity ``Aeneas.Std.uncurry 5 && (e.getArg! 4).isAppOfArity ``Prod.mk 4 then
      some ((e.getArg! 3).beta #[(e.getArg! 4).getArg! 2, (e.getArg! 4).getArg! 3])
    else none
  if t' == t then throwError "qf: no uncurry pair"
  liftMetaTactic1 fun g => g.replaceTargetDefEq t'

syntax "night_qf_step" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| night_qf_step [$ls,*]) => `(tactic| first
      | (night_qf_guard_free; exact qf_pure _ _)
      | (night_qf_guard_bind_free; refine qf_bind_free _ ?_; intro _)
      | (night_qf_guard_bind_const aspis_core.digest.Digest32.digest;
          refine qf_bind_sub (qf_digest 1 (le_refl 1) _ _) (by omega) ?_; intro _)
      | (night_qf_guard_bind_const aspis_core.digest.Digest32.digest_into;
          refine qf_bind_sub (qf_digest_into 1 (le_refl 1) _ _ _) (by omega) ?_; intro _)
      | night_qf_bind_lemmas [$ls,*]
      | (night_qf_guard_tail_const ite; refine qf_ite _ ?_ ?_)
      | (night_qf_guard_tail_const dite; refine qf_dite _ ?_ ?_ <;> intro _)
      | (simp only [Aeneas.Std.bind_assoc_eq, Aeneas.Std.bind_assoc])
      | split
      | night_qf_cases_discr
      | night_qf_uncurry_pair
      | (dsimp only)
      | night_qf_tail_lemmas [$ls,*]
      | (night_qf_guard_tail_const aspis_core.digest.Digest32.digest;
          exact qf_mono (qf_digest 1 (le_refl 1) _ _) (by omega))
      | (night_qf_guard_tail_const aspis_core.digest.Digest32.digest_into;
          exact qf_mono (qf_digest_into 1 (le_refl 1) _ _ _) (by omega))
      | (refine qf_bind_sub (qf_of_indep 0 _ (fun _ _ => rfl)) (Nat.zero_le _) ?_; intro _)
      | exact qf_of_indep _ _ (fun _ _ => rfl))

syntax "night_qf_walk" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| night_qf_walk [$ls,*]) => `(tactic| repeat' (night_qf_step [$ls,*]))

end AspisE2E.PortH.Night.QueryForm
