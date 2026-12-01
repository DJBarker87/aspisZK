# aspis-prover

> This page describes the prover and the release tooling of an earlier version of Aspis and is kept as a record. The current prover is in `crates/aspis-r1-cost-probe` and is described in the [README at the top of the repository](../../README.md).

Host-only prover and security calculators: the production proof builder,
grinding (CPU here, Metal GPU miner under `tools/`), the GoodSpend
predicate, the hiding rank certificates, and the soundness/hiding ledger
calculator (`examples/spend_soundness_epro_ledger.rs`).

`fixtures/` holds the release-certified proof and statement;
`tests/spend_release_kat.rs` verifies them end-to-end through the production
verifier and is run by CI.

Concept-to-file index: [docs/code-map.md](../../docs/code-map.md).
