import AspisAdapterAuthentication
import AspisAdapterEntry

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal

theorem array_eq_of_ne_not_true {n : Usize} (a b : Array U8 n) (x : Bool)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok x)
    (hx : ¬ x = true) : a = b := by
  have he : x = false := by cases x <;> simp_all
  subst x
  exact array_eq_of_ne_false a b h

/-- The statement validator checks both pool and deployment against common data. -/
theorem statement_deployment_checked (s : PoolV1PairForestTerminalStatementV1)
    (h : validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ())) :
    ∃ c, PoolV1PairForestTerminalStatementV1.common s = .ok c ∧
      (statementPayout s).pool = c.master_account ∧
      (statementPayout s).deployment = c.lane_transition.live_snapshot.deployment_domain := by
  cases s with
  | PrivateTransfer c p =>
    unfold validate_pool_v1_pair_forest_terminal_statement_v1 at h
    simp only [PoolV1PairForestTerminalStatementV1.common, statement_public_common, bind_ok] at h
    accepted_steps h
    all_goals
      refine ⟨c,rfl,?_,?_⟩
      · change p.pool = c.master_account
        solve_by_elim [array_eq_of_ne_not_true]
      · change p.deployment_domain = c.lane_transition.live_snapshot.deployment_domain
        solve_by_elim [array_eq_of_ne_not_true]
  | Withdrawal c p =>
    unfold validate_pool_v1_pair_forest_terminal_statement_v1 at h
    simp only [PoolV1PairForestTerminalStatementV1.common, statement_public_common, bind_ok] at h
    accepted_steps h
    all_goals
      refine ⟨c,rfl,?_,?_⟩
      · change p.pool = c.master_account
        solve_by_elim [array_eq_of_ne_not_true]
      · change p.deployment_domain = c.lane_transition.live_snapshot.deployment_domain
        solve_by_elim [array_eq_of_ne_not_true]
#print axioms statement_deployment_checked
#print axioms array_eq_of_ne_not_true
end AspisRefine.Adapter
