import CompilerRowClient28g
/- FOCUSED ATTACHMENT (suffix 32), to be re-keyed by the coherent replay on the new emission.
   The two declarations below are copied byte for byte from the emission of record of the client pin move
   (Types.lean lines 1892-1906 and Funs.lean lines 76908-76938 of wallet-bind-20261123/union-a3/raw/ProverAspis,
   relative to the build user's offload directory); the only change is the host prefix of the `Source:` comment line.
   tools/attach32.py check diffs this copy against the host file.  Nothing here is hand-written Lean. -/
noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
namespace ProverAspis

/-- [aspis_statement::pool_v1::pair_forest_terminal::PoolV1PairForestTerminalPaymentV1]
    Source: 'OFFLOADS/wallet-bind-20261123/src-roots-a3/crates/aspis-statement/src/pool_v1/pair_forest_terminal.rs', lines 71:0-71:42
    Name pattern: [aspis_statement::pool_v1::pair_forest_terminal::PoolV1PairForestTerminalPaymentV1]
    Visibility: public -/
@[discriminant isize, rust_type
  "aspis_statement::pool_v1::pair_forest_terminal::PoolV1PairForestTerminalPaymentV1"]
inductive aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1
  where
| PrivateTransfer :
  aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1 →
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1
| Withdrawal :
  aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1 →
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1


/-- [aspis_r1_cost_probe::publication_binding::prove_payment_for_publication_os]:
    Source: 'src/publication_binding.rs', lines 12:0-23:1
    Visibility: public -/
def publication_binding.prove_payment_for_publication_os
  (payment :
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
  (compiled :
  aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
  (directory : std.path.PathBuf) (keys : Array (Array Std.U8 32#usize) 8#usize)
  :
  Result (core.result.Result RealR1_client.publication.Publication
    (RealR1_client.publication.DurablePublicationError core.io.error.Error
    core.io.error.ErrorKind))
  := do
  let «public» ←
    match payment with
    |
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer
      p =>
      ok
        (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Transfer
        p compiled.public_statement)
    |
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal
      p =>
      ok
        (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.Withdrawal
        p compiled.public_statement)
  RealR1_client.publication.prove_for_publication_os «public» compiled
    directory keys


end ProverAspis
