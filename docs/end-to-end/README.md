# End-to-end soundness for native SOL

Two machine-checked Lean 4 theorems compose the on-chain verifier, the on-chain pool program, the browser prover, and the browser payment wrapper into a single soundness result for native SOL payments. The theorems target the frozen Rust source at commit `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79`, translated into Lean 4 by Charon and Aeneas.

## What is proved

The unaided funds theorem (`AspisE2E.TheoremA.theoremA5`) covers an attacker who interacts with the pool and the verifier without observing any honest wallet proofs. Across any campaign starting from a cleanly initialised pool master and native SOL vault, every committed nullifier recorded for each pool master is unique, every tracked native SOL vault keeps pool ownership and its rent-exempt lamport floor, and every accepted verifier call binds the pool and registry program identifiers checked by the verifier. For an attacker who makes at most `Q` SHA-256 oracle queries, submits at most `k` verifier calls, and incurs total Poseidon2 budget `Q_P` including the extractor's lookups, the probability of draining a tracked native SOL vault without a valid spend witness or breaking UTXO conservation or tree-root history is at most `exactSoundCost Q k + 3 · Q_P^2 / (2 · (2^31 - 1)^8)`. At `Q = 2^64` and `k = 2^20`, this bound is below `8.25 × 10^-13`, which gives `104.14` bits of classical attack-work security.

The unified multi-user theorem (`AspisE2E.TheoremB6.theoremB6_unified`, together with its concrete in-memory nonce-store instance `AspisE2E.TheoremB6.theoremB6_inMemory`) places honest wallets and the attacker in one adaptive campaign with one shared SHA-256 oracle, one campaign ledger, and one probability space. Up to `2^20` users run the translated browser payment wrapper up to `2^20` times, and the attacker inspects every published proof, copies or modifies proofs, submits arbitrary single-instruction transactions, and adaptively chooses which scheduled payment each honest wallet proves next. The theorem bounds the joint probability that either an unaided conservation failure occurs or the pool accepts a payment that steals an unspent honest note or redirects an honest spend. At `Q = 2^64`, `2^20` honest wallet calls, `2^20` verifier submissions, `2^20` users, and `2^64` HKDF computation time and oracle queries, the proved joint failure probability is below `1.70 × 10^-12`, which gives `103.10` bits of classical attack-work security while keeping the union bound between the funds and theft events intact.

Two companion modules (`E2ETheoremA5ConditionalNonVacuity` and `E2ETheoremB6ConditionalNonVacuity`) construct concrete campaigns that satisfy the hypotheses of `theoremA5` and `theoremB6_inMemory`, showing that the theorem hypotheses are not vacuous relative to the opaque external functions and the explicit withdrawal-execution witness. A numerical bound module (`E2ETheoremB6Release`) checks the `104.14`-bit and `103.10`-bit release inequalities in Lean, and `E2EExtractionEventProbe` compares the funds and theft extraction events directly.

## Scope and open work

These theorems cover soundness for native SOL vaults only. End-to-end custody for SPL token vaults and end-to-end adaptive multi-user privacy are in progress and sit outside this closure.

Four boundaries lie outside the proved statements. First, the campaign transaction model covers single-instruction transactions with non-pool cross-program invocation subtrees and excludes atomic multi-instruction transactions that interleave several pool or foreign instructions. Second, Lean verifies the Charon and Aeneas translations of the Rust source rather than compiled Solana sBPF bytecode, so equivalence between the Rust source and the deployed ELF binaries, together with binding the opaque program identifiers to deployed binary bytes, sits inside the trusted toolchain boundary. Third, the pinned `1b85fbcc301` source precedes the duplicate-salt fix, so an attacker can create a duplicate-salt deposit that misleads a recipient about receiving a spendable payment without being able to steal funds from the pool. Fourth, the non-vacuity payout exhibit takes an explicit witness that a valid withdrawal executes to completion, paired with the archived devnet settlement trace in [review/devnet.json](../../review/devnet.json).

## Assumptions and adopted runtime rows

Both headline theorems rely on three groups of explicitly stated trust boundaries, documented in full in [SOUND-LEDGER.md](SOUND-LEDGER.md) and audited in [AUDIT-FINAL-2.md](AUDIT-FINAL-2.md):

- **Cryptographic assumptions.** SHA-256 is modelled as a random oracle. The theorems assume bounded collision resistance for Poseidon2 tree compression, note commitments, and nullifier keys (`proofs/end-to-end/E2EAdopted20261213.lean` and `proofs/end-to-end/E2ECampaignConservation.lean`), key-recovery hardness of Poseidon2 key derivation in the random-oracle model (`proofs/end-to-end/E2EWitnessHardnessN1.lean`), and HKDF-SHA256 pseudorandom-function key independence across users (`proofs/end-to-end/E2EHKDFKeyIndependence.lean`).
- **Adopted Solana runtime, SDK, and Rust library rows.** Untranslated Solana runtime calls, SDK helpers, and Rust standard-library functions are specified by owner-adopted contract hypotheses (listed with their Lean definitions in `proofs/end-to-end/E2EAdopted20261213.lean`, `proofs/end-to-end/E2EAdoptedRows20261219.lean`, and [TRUST.md](../../TRUST.md)). The Solana validator is trusted to execute the pool and verifier programs in agreement with their Lean translations.
- **Explicit non-adopted allocation premise on `theoremB6_*`.** Both `theoremB6_unified` and `theoremB6_inMemory` carry one explicit non-adopted premise (`HonestProverAllocSucceeds`, defined in `proofs/end-to-end/E2ETheoremB6Alloc.lean`) stating that the honest client device's heap allocator succeeds on the finite buffer sizes requested by the browser prover, from `816` bytes up to one `16` MiB buffer. `theoremA5` carries zero non-adopted premises.

## How to check and replay

To verify all source hashes and the full import graph of both the base theorems and the end-to-end soundness closure without installing Lean, run the repository review script from the checkout root:

```sh
./review.sh --sources
```

To check the Lean translations against the frozen Rust source at `1b85fbcc301`, prepare the pinned Charon and Aeneas binaries described in [build/proofs/emission/TOOLS.md](../../build/proofs/emission/TOOLS.md) and run the end-to-end emission check in a memory-capped scope:

```sh
ASPIS_TOOLS_BIN=/path/to/tools/bin \
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  bash build/proofs/emission/verify-e2e.sh "$PWD" "$(mktemp -d)"
```

`verify-e2e.sh` exports the pinned `1b85fbcc301` source tree via `export-hvzk.sh`, re-emits `AspisX1`, `AspisX2`, `ProverAspis`, and `WrapD` (using the unchanged `page-wrapper/emit.sh`, which checks the pinned translator binary hashes), and runs `verify-hvzk.py` to confirm all 18 files in [HVZK-SHA256SUMS](../../build/proofs/emission/HVZK-SHA256SUMS) (`14` generated, `2` checked shared externals, and `2` hand-authored zero-axiom wrapper bridge files).

To replay the Lean proofs from source on a prepared Linux build host with Lean `4.36.0-rc2` and the pinned base libraries in `ASPIS_BASE_PATH`, follow the instructions in [review/README.md](../../review/README.md#lean):

```sh
./review.sh --rebuild /path/to/new-objects-dir
```

The landing replay receipts, conservative byte-identity comparison for the seven shared base modules, and full `#print axioms` audit are recorded in [LANDING-20261220.md](LANDING-20261220.md).

## Where the statements live

| Item | Module | File |
|---|---|---|
| Unaided native SOL funds theorem | `E2ETheoremA5` | [E2ETheoremA5.lean](../../proofs/end-to-end/E2ETheoremA5.lean) |
| Multi-user unified soundness theorem | `E2ETheoremB6` | [E2ETheoremB6.lean](../../proofs/end-to-end/E2ETheoremB6.lean) |
| Release bit-security inequalities | `E2ETheoremB6Release` | [E2ETheoremB6Release.lean](../../proofs/end-to-end/E2ETheoremB6Release.lean) |
| Extraction event comparison | `E2EExtractionEventProbe` | [E2EExtractionEventProbe.lean](../../proofs/end-to-end/E2EExtractionEventProbe.lean) |
| Conditional non-vacuity (`theoremA5`) | `E2ETheoremA5ConditionalNonVacuity` | [E2ETheoremA5ConditionalNonVacuity.lean](../../proofs/end-to-end/E2ETheoremA5ConditionalNonVacuity.lean) |
| Conditional non-vacuity (`theoremB6`) | `E2ETheoremB6ConditionalNonVacuity` | [E2ETheoremB6ConditionalNonVacuity.lean](../../proofs/end-to-end/E2ETheoremB6ConditionalNonVacuity.lean) |
| End-to-end module manifest | `SELECTION-E2E-20261220.tsv` | [SELECTION-E2E-20261220.tsv](../../build/proofs/selection/SELECTION-E2E-20261220.tsv) |
| Premise ledger | `SOUND-LEDGER.md` | [SOUND-LEDGER.md](SOUND-LEDGER.md) |
| Independent release audit | `AUDIT-FINAL-2.md` | [AUDIT-FINAL-2.md](AUDIT-FINAL-2.md) |
| Landing replay and statement-identity record | `LANDING-20261220.md` | [LANDING-20261220.md](LANDING-20261220.md) |
