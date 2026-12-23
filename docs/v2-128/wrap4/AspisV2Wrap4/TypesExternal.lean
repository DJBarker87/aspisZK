-- Hand-wired external types for AspisV2Wrap4 (zero new axioms).
-- Every declaration lives in `namespace AspisV2Wrap4` so it never collides with
-- `AspisV2`, `AspisV2Prover`, `AspisV2Pool`, `AspisV2Client`, `AspisV2Wrap2`, or `AspisV2Wrap3`.
module
public import Aeneas
public import AspisV2Prover.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace AspisV2Wrap4

/-- [aspis_statement::pool_v1::f5w24_trace::Trace24] — re-exported from pinned V2-PIN-5 AspisV2Prover. -/
abbrev aspis_statement.pool_v1.f5w24_trace.Trace24 : Type :=
  _root_.AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24

/-- [getrandom#2::error::Error] — mapped to pinned V2-PIN-5 AspisV2Prover getrandom.error.Error. -/
abbrev getrandom_2.error.Error : Type :=
  _root_.getrandom.error.Error

end AspisV2Wrap4
