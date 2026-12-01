# aspis-statement

> The verifier entry point described on this page belongs to an earlier version of Aspis. The current verifier is the `candidate::one_tx` route, which `programs/r1-cost-probe` calls, and it is described in the [README at the top of the repository](../../README.md).

The shielded-spend relation and its public statement encoding: the
`AtomicPaymentStatementV3` binding, spend semantics (commitments,
nullifiers, value limit), the Poseidon2 permutation, the generated terminal
evaluators, and the complete proof verifier
(`state_only_spend::verify_atomic_state_only_spend_v3_with_inverse`) that
the on-chain program calls. Host-only modules (trace, constraints, LogUp
construction) build and check the same relation off-chain.

Concept-to-file index: [docs/code-map.md](../../docs/code-map.md).
