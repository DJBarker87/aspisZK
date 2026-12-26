# Aspis

Private payments on Solana with Circle STARK proofs verified natively on chain.

Aspis is a shielded pool for SOL and SPL tokens. A Solana program verifies a 65,372-byte Circle STARK over M31 and settles the payment in the same transaction. The [Lean proofs](proofs/v2/CLOSEOUT7.md) cover custody, soundness and wallet privacy under the stated execution and randomness assumptions.

| | |
| :--- | :--- |
| **One transaction** | After staging the proof and afterstate, the largest of 32 signed payments in the [PIN-7 matrices](proofs/v2/V2-PIN-7.md#signed-litesvm-measurements) cost 1,267,599 CU including settlement. A [wider search](proofs/v2/VAULTBUMP.md#search-over-proofs) reached 1,278,289 CU. |
| **Proof** | Circle STARK over M31 (`p = 2^31 - 1`) with challenges in the quintic extension `F` and the decic extension `G`, 30 columns over `2^23` circle points in `2^21` fibres, 21 queries, 65,372 bytes; SHA-256 for Fiat-Shamir and the Merkle commitments, width-24 Poseidon2 inside the payment statement |
| **Proving time** | 3.0 to 3.5 s in headless Chromium with 8 threads and 5.8 to 5.9 s natively in the command-line wallet, measured on the devnet runs ([record](proofs/v2/DEVNET6.md)) |
| **Soundness** | For one submission without prior queries, the probability of an unauthorised spend without an extracted witness is below 2⁻¹³³ under the [oracle log condition](proofs/v2/CLOSEOUT7.md#counting-the-verifier-calls), without grinding. |
| **Privacy** | Statistical distance below `620901/10^45 + 2^-211 < 2^-130.24` between the real wallet's published proofs and a simulator given only public payment data, proved on the translated Rust prover and wallet ([privacy](proofs/v2/ZK128.md), [Lean](proofs/v2/clientproof10/RealWalletCoupling10.lean#L144-L162)) |
| **Pool** | Vault custody, fund and note conservation and nullifier uniqueness for native SOL and legacy SPL pools, starting from a real pool initialisation run through the translated pool code ([Lean](proofs/v2/funds12/ComposedSoundness.lean#L138-L163)); deposit and output salts that rule out duplicate notes; a payment expiry slot checked before any state change |
| **Wallet** | Browser wallet in WebAssembly, command-line wallet, relayer, checkpoint keeper and SPL deposit cosigner; notes encrypted to the recipient with X-Wing (X25519 with ML-KEM-768); the default expiry window of a payment is 900 slots, and a payment that no single note covers is sent as several ordinary payments once you have approved the plan the wallet shows |
| **Lean** | [PIN-7 replay](proofs/v2/PIN7CLOSE.md) and [axiom baseline](proofs/v2/auditfix/axioms-pin6.tsv) |
| **Documentation** | [Reviewer guide](REVIEWERS.md) · [Trust boundary](TRUST.md) · [Coverage](docs/COVERAGE.md) · [Soundness of the two folds](proofs/v2/PROOF128.md) · [Privacy of the payment proof](proofs/v2/ZK128.md) |

## How a payment works

A note is a commitment, computed with Poseidon2, to an owner key, an amount, an asset and a salt, and the pool stores note commitments in eight Merkle lanes. To spend a note the wallet proves, without revealing the note, that its commitment lies under a checkpointed pool root, that the spender knows the note's secret key, that the input amount equals the payment plus the relayer fee plus the change, and that the published nullifier is the Poseidon2 hash of the secret key and the note's salt. The pool records each nullifier in a marker account and rejects a second spend with the same nullifier. The statement also fixes the recipient, the fee and an expiry slot, and the bytes of all three enter the Fiat-Shamir transcript, so a relayer that changes any of them makes the proof fail.

The verifier does its arithmetic in M31, where every element fits in a 32-bit word. Because `2^31` leaves remainder 1 modulo `p`, a 62-bit product `h · 2^31 + l` is congruent to `h + l`, so a product is reduced with a shift, an addition and at most one subtraction of `p`. The multiplicative group of M31 has order `2^31 - 2 = 2 · (2^30 - 1)` and so no large subgroup of power-of-two order, whereas the circle `x^2 + y^2 = 1` over M31 has `2^31` points and contains evaluation domains of every power-of-two size up to `2^31`.

## Devnet measurements on PIN-6

The four PIN-6 programs were deployed to Solana devnet on 24 December 2026: the verifier [`8xXgAmw…Q2NnLSV`](https://explorer.solana.com/address/8xXgAmwNjJm6oqWvzGf9mD9tNRko7yXuvvyxsQ2NnLSV?cluster=devnet), the pool [`G21L5oc…MqNS3Rt`](https://explorer.solana.com/address/G21L5ochZzvYjKVsKzfZtEjNFeRsvAp96btu7MqNS3Rt?cluster=devnet), the registry [`E8nfoB5…n1NHL1z`](https://explorer.solana.com/address/E8nfoB5sfQFtsMBFJm4hvLjsyWZJDez4XB8Urn1NHL1z?cluster=devnet) and the proof upload program [`BHqdDLP…72u4fB5q`](https://explorer.solana.com/address/BHqdDLPZoMv9MN31MqfWEZ3P3gCJGzSrHyaN72u4fB5q?cluster=devnet). Every combination of asset (SOL and SPL), payment (private transfer and withdrawal) and relayer fee settled in one transaction, with a peak of 1,257,403 compute units on an [SPL withdrawal with fee](https://explorer.solana.com/tx/3SAusxpBQZ6TMX3GK3kbyohHqj2x6iKoyaKyvxE9aPNskyw3RckVaUHkmgz55RLxAGwBwJrGWYe76c7vFtkCf9tL?cluster=devnet). Replays, wrong destinations, altered proofs, altered expiry slots and expired payments were all rejected on chain with every protected account unchanged. The [deployment record](proofs/v2/DEVNET6.md) lists every transaction, including runs of the command-line and browser wallets. The same programs also ran on Anza's post-quantum Edgenet, where 8 of 8 payments settled with the recipient's note delivered and decrypted, peaking at 1,258,077 compute units ([record](proofs/v2/EDGENET6.md)).

## Quick start

In a git checkout of this repository, check that the Rust sources, the client code and the recorded evidence match the release pin:

```sh
bash proofs/v2/pin_check_main.sh .
bash proofs/v2/pin20/pin_check20.sh .
```

The first command compares the Rust files with the [main manifest](proofs/v2/relocate/main-files.sha256) and checks the master codec, Pool and wallet changes against the PIN-7 hashes. The second checks client R13 and the default expiry of 900 slots.

```sh
bash build/programs/build-v2-programs.sh WORKDIR .
```

`bash build/programs/build-v2-client.sh WORKDIR bins cli litesvm lib-test service-test wasm` builds and tests the wallets, the services and the WebAssembly module.

The full Lean replay compiles every headline from empty object directories; the recorded run took 2 hours 5 minutes 47 seconds with each module capped at 8 GB of memory, and the command and its inputs are in the [reviewer guide](REVIEWERS.md#replaying-the-lean-proofs).

## Repository layout

- `programs/` holds the on-chain verifier, the shielded pool, the verifier registry and the proof upload program.
- `crates/` holds the Circle STARK prover and verifier, the payment statement and M31 extension-field arithmetic.
- `v2-browser-wallet/` holds the WebAssembly browser wallet, its web page and the `wallet_v2` command, and `v2-wallet-service/` holds the relayer, the SPL deposit cosigner, the setup tool and the checkpoint keeper.
- `cli-wallet/` holds the command-line wallet with its encrypted store, `indexer/` a standalone indexer of finalised pool transactions, and `tools/litesvm-rpc/` the LiteSVM server that the signed test suites send transactions to.
- `crates/aspis-v2-hardening/` holds the relayer and wallet hardening modules, and `crates/aspis-wallet/` the wallet library.
- `build/programs/` holds `build-v2-programs.sh`, which builds the four programs and compares them with the pinned hashes, and `build-v2-client.sh`, which builds and tests the wallets and services.
- `proofs/v2/` holds the Lean proofs, the Charon and Aeneas translations, the pin records, the signed LiteSVM, devnet and Edgenet evidence and the replay scripts; `docs/v2-128` is a link to it, because recorded hashes embed that path. [`proofs/v2/RELOCATE.md`](proofs/v2/RELOCATE.md) describes how this tree is derived from the development branch.
- `programs/aspis-verifier/`, `xtask/`, `history/` and part of `crates/` belong to the first version and are kept because the workspace and some included files name them.

## The first version

The first version of Aspis, which verified 55,815-byte proofs with 22 queries at a 100-bit soundness level, remains available under the git tag [`v1`](https://github.com/DJBarker87/aspisZK/tree/v1) together with its proofs, devnet and mainnet records and documentation.

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
