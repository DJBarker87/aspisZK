# Aspis documentation

This directory indexes the technical documentation for Aspis, a hash-based private payment pool on Solana. The root [README.md](../README.md) introduces the protocol, current benchmarks, post-quantum Edgenet deployment and live program addresses.

- [RELAYERS.md](RELAYERS.md) explains Automatic relayer selection, withdrawals to 0 SOL addresses, destination-paid fees, the public devnet and ML-DSA-44 Edgenet gateways and one-command Kora operator setup.
- [COVERAGE.md](COVERAGE.md) indexes every Lean 4 theorem, integration test suite, 1 January 2027 runtime measurement and remaining obligation.
- [TRUST.md](../TRUST.md) states the cryptographic assumptions, Solana runtime contracts, memory reservations and compiler boundary.
- [Checking Aspis](../REVIEWERS.md) lists the 1 January 2027 binary and translation digests, clean-room Lean 4 replay commands, `#print axioms` checks and headline theorem signatures.
- [proofs/v2/README.md](../proofs/v2/README.md) maps the Lean 4 proof packages, repository manifests and LiteSVM, devnet and post-quantum Edgenet records (aliased here as `docs/v2-128`).
- [V1.md](V1.md) points to the preserved first version of Aspis under git tag [`v1`](https://github.com/DJBarker87/aspisZK/tree/v1).
