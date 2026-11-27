import AspisWithdrawSourceSteps24

namespace AspisRefine.BorrowFix24
open Lean Meta Elab Tactic
open Aeneas Aeneas.Std AspisX2

theorem clone_projection24 (row : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (info : solana_account_info.AccountInfo)
    (out : solana_account_info.AccountInfo × (solana_account_info.AccountInfo → Unit))
    (observed : solana_account_info.AccountInfo.Insts.CoreCloneClone.clone info = .ok out) :
    out.1 = info := by
  rcases out with ⟨copy,back⟩
  exact row info copy back observed

#print axioms clone_projection24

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
        let is ← Term.exprToSyntax info
        let os ← Term.exprToSyntax out
        let hs ← Term.exprToSyntax decl.toExpr
        evalTactic (← `(tactic| (have cloneEq := clone_projection24 $row:ident $is $os $hs; clear $hs; simp only [cloneEq] at *)))
        return
  throwError "no remaining clone value"

macro "source_clones24" row:ident : tactic => `(tactic| repeat' source_clone_step24 $row)

end AspisRefine.BorrowFix24
