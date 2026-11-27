import AspisX2.Funs
import AspisPayoutModel

/-! Pool-only environment: no AspisX1 native objects. The payout model's
request-codec obligation is AspisPayout.payout_bound, p1 (AspisPayoutModel:253).
This module is an import smoke test; it claims no refinement. -/
#check AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
#check AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
#check AspisPayout.Request
#check AspisPayout.payout_bound
