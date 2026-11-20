import AspisWithdrawSourceSteps24

namespace AspisRefine.BorrowFix24
open Lean Meta Elab Tactic
open Aeneas Aeneas.Std AspisX2

elab "source_clone_step24" row:ident : tactic => withMainContext do
  for decl in ← getLCtx do
    let t := decl.type
    if t.isAppOf ``Eq then
      let args := t.getAppArgs
      let lhs := args[1]!
      let rhs := args[2]!
      if lhs.isAppOf ``solana_account_info.AccountInfo.Insts.CoreCloneClone.clone &&
          rhs.isAppOf ``Aeneas.Std.Result.ok then
        let info := lhs.getAppArgs.back!
        let out := rhs.getAppArgs.back!
        if out.isFVar then
          let os ← Term.exprToSyntax out
          evalTactic (← `(tactic| cases ($os)))
          return
        if out.isAppOf ``Prod.mk then
          let ps := out.getAppArgs
          let copy := ps[2]!
          if copy.isFVar && copy != info then
            let is ← Term.exprToSyntax info
            let cs ← Term.exprToSyntax copy
            let bs ← Term.exprToSyntax ps[3]!
            let hs ← Term.exprToSyntax decl.toExpr
            evalTactic (← `(tactic| (have cloneEq := $row:ident $is $cs $bs $hs; subst $cs; clear $hs)))
            return
  throwError "no remaining clone value"

macro "source_clones24" row:ident : tactic => `(tactic| repeat' source_clone_step24 $row)

end AspisRefine.BorrowFix24
