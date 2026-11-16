import BindValidatedPublic
import AspisJoinInterface
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1

/-- Discharges exactly the hypothesis form consumed by acceptance_join.
The sole caller domain is PublicPre; all serializer/parser domains are proved. -/
theorem public_endpoint (pub : Public) : PublicEndpoint pub := by
  rintro ⟨s,hv,hp⟩
  cases s with
  | PrivateTransfer c p =>
    simp only [pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hp
    cases Result.ok_injective hp
    exact Semantic.BindValidation.validated_transfer c p hv
  | Withdrawal c p =>
    simp only [pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hp
    cases Result.ok_injective hp
    exact Semantic.BindValidation.validated_withdrawal c p hv

#check @public_endpoint
#print PublicPre
#print PublicEndpoint
#print axioms public_endpoint
end AspisRefine.Join
