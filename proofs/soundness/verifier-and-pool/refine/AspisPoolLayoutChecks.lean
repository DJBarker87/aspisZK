import AspisPoolAccountDisjoint

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

open Lean Meta Elab Tactic in
elab "source_match_expression" h:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getFVarId h).getDecl).type
  let some app ← matchMatcherApp? t.getAppArgs[1]! true | throwError "no matcher"
  let d ← Term.exprToSyntax app.discrs[0]!
  evalTactic (← `(tactic| (generalize hmatch : $d = matched at $h:ident; cases matched)))

macro "layout_steps" h:ident : tactic => `(tactic|
  repeat' first
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_try $h
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | source_match_expression $h
  | contradiction)

private theorem small_layout_add (x y : Usize) (h : x.val + y.val ≤ 32) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  have hs : 32 < Usize.size := by scalar_tac
  exact Nat.mod_eq_of_lt (by simpa using (show x.val + y.val < Usize.size by omega))

/-- The successful layout builder really executes the whole-slice uniqueness
check. Index arithmetic is source derived and width generic. -/
theorem spend_layout_checks
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal hasFee is_native : Bool) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hasFee is_native hints =
      .ok (.Ok layout)) :
    processor.require_unique_accounts accounts = .ok (.Ok ()) ∧
    (layout.marker_index.val = 4 ∨ layout.marker_index.val = 5) ∧
    layout.payer_index.val = layout.marker_index.val + 1 ∧
    layout.token_start.val = layout.marker_index.val + 7 ∧
    (match layout.page with
      | .Rollover n _ => n = 4#usize ∧ layout.marker_index.val = 5
      | _ => layout.marker_index.val = 4) := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at h
  simp only [lift,bind_ok] at h
  layout_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    refine ⟨by assumption, ?_⟩
    refine ⟨by simp, small_layout_add _ _ (by simp), small_layout_add _ _ (by simp), by simp⟩

#print axioms spend_layout_checks
end AspisRefine.Pool
