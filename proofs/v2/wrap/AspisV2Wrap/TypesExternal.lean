-- Hand-wired external types for AspisV2Wrap (mirroring V1 WrapD/TypesExternal.lean).
-- Re-exports pinned V2-PIN-5 AspisV2Prover types with zero new axioms.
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

namespace AspisV2Wrap

/-- [aspis_statement::pool_v1::f5w24_trace::Trace24] — re-exported from pinned V2-PIN-5 AspisV2Prover. -/
abbrev aspis_statement.pool_v1.f5w24_trace.Trace24 : Type :=
  _root_.AspisV2Prover.aspis_statement.pool_v1.f5w24_trace.Trace24

/-- [getrandom#2::error::Error] — Charon assigns disambiguator #2 in v2-browser-wallet vs unnumbered in AspisV2Prover. -/
abbrev getrandom_2.error.Error : Type :=
  _root_.getrandom.error.Error

end AspisV2Wrap
