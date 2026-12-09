-- [aspis_wallet]: external types for `WrapD`, wired to pinned `client-quick` `ProverAspis`.
-- ZERO opaque type axioms remain (atomic counter and progress sink removed).
-- Placed in `namespace WrapD` so `WrapD` has its own isolated namespace with zero clashes
-- against `WrapAspis` or any existing module.
module
public import Aeneas
public import ProverAspis.Types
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
set_option maxRecDepth 16384

namespace WrapD

-- Cross-disambiguator re-export: `getrandom 0.3.4` is disambiguated as `#2` in `aspis-wallet`
-- and as `#1` in `ProverAspis` (`client-quick`).
abbrev getrandom_2.error.Error : Type :=
  _root_.getrandom_1.error.Error

abbrev aspis_prover.state_only_entropy.StateOnlyAttemptEntropyError : Type :=
  ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptEntropyError

abbrev aspis_prover.state_only_entropy.StateOnlyAttemptSecrets : Type :=
  ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets

abbrev aspis_r1_cost_probe.prover.MaskedFixtureAudit : Type :=
  ProverAspis.prover.MaskedFixtureAudit

abbrev aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifierTransportErrorV1 : Type :=
  ProverAspis.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifierTransportErrorV1

abbrev aspis_statement.state_only_trace.StateOnlyTraceFoundation : Type :=
  ProverAspis.aspis_statement.state_only_trace.StateOnlyTraceFoundation

abbrev aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1 : Type :=
  ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1

abbrev aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1 : Type :=
  ProverAspis.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1

abbrev aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestTraceV1 : Type :=
  ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestTraceV1

abbrev aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1 : Type :=
  ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1

abbrev aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1 : Type :=
  ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1

abbrev aspis_core.field.wide_exact.WideExact : Type :=
  ProverAspis.aspis_core.field.wide_exact.WideExact

abbrev aspis_core.field.QM31 : Type :=
  ProverAspis.aspis_core.field.QM31

end WrapD
