# End-to-end soundness for native SOL and legacy SPL tokens

Machine-checked Lean 4 theorems compose the on-chain verifier, the on-chain pool program, the browser prover, and the browser payment wrapper into end-to-end soundness results for native SOL pools and legacy SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) pools. All theorems target the frozen Rust source at commit `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79`, translated into Lean 4 by Charon and Aeneas.

## What is proved

The unaided funds theorems (`AspisE2E.TheoremA.theoremA5` for native SOL, and `AspisE2E.Spl.theoremA5_SPL` together with `AspisE2E.Spl.theoremA5_SPL_from_as8i_genesis` for legacy SPL tokens) cover an attacker who interacts with the pool and the verifier without observing any honest wallet proofs. Across any campaign starting from a cleanly initialised pool master and vault, every committed nullifier recorded for each pool master is unique, every tracked native SOL vault keeps pool ownership and its rent-exempt lamport floor while every tracked legacy SPL token vault keeps `Tokenkeg` ownership, clean non-native custody configuration, and a safe PDA authority owner, and every accepted verifier call binds the pool and registry program identifiers checked by the verifier. For an attacker who makes at most `Q` SHA-256 oracle queries, submits at most `k` verifier calls, and incurs total Poseidon2 budget `Q_P` including the extractor's lookups, the probability of draining a tracked vault without a valid spend witness or breaking UTXO conservation or tree-root history is at most `exactSoundCost Q k + 3 · Q_P^2 / (2 · (2^31 - 1)^8)`. At `Q = 2^64` and `k = 2^20`, this bound is below `8.25 × 10^-13`, which gives `104.14` bits of classical attack-work security.

The unified multi-user theorems (`AspisE2E.TheoremB6.theoremB6_unified` and `theoremB6_inMemory` for native SOL, and `AspisE2E.Spl.theoremB6_SPL_unified`, `theoremB6_SPL_inMemory`, `theoremB6_SPL_unified_from_as8i_genesis`, and `theoremB6_SPL_inMemory_from_as8i_genesis` for legacy SPL tokens) place honest wallets and the attacker in one adaptive campaign with one shared SHA-256 oracle, one campaign ledger, and one probability space. Up to `2^20` users run the translated browser payment wrapper up to `2^20` times, and the attacker inspects every published proof, copies or modifies proofs, submits arbitrary single-instruction transactions, and adaptively chooses which scheduled payment each honest wallet proves next. Each theorem bounds the joint probability that either an unaided conservation failure occurs or the pool accepts a payment that steals an unspent honest note or redirects an honest spend. At `Q = 2^64`, `2^20` honest wallet calls, `2^20` verifier submissions, `2^20` users, and `2^64` HKDF computation time and oracle queries, the proved joint failure probability is below `1.70 × 10^-12`, which gives `103.10` bits of classical attack-work security while keeping the union bound between the funds and theft events intact. The `*_from_as8i_genesis` SPL theorems prove the vault specification and initial vault shape directly from pinned pool initialisation (`AS8I`) rather than assuming them at campaign start.

Four companion modules (`E2ETheoremA5ConditionalNonVacuity` and `E2ETheoremB6ConditionalNonVacuity` for native SOL; `E2ESplNonVacuity` and `E2ESplB6NonVacuity` for legacy SPL tokens) construct concrete campaigns that satisfy the hypotheses of `theoremA5`, `theoremB6_inMemory`, `theoremA5_SPL_from_as8i_genesis`, and `theoremB6_SPL_inMemory_from_as8i_genesis`, showing that the theorem hypotheses are not vacuous relative to the opaque external functions and the explicit withdrawal-execution witness. `E2ESplNonVacuity` also proves unconditionally that the five adopted SPL runtime rows are jointly satisfiable on a concrete call root. A numerical bound module (`E2ETheoremB6Release`) checks the `104.14`-bit and `103.10`-bit release inequalities in Lean, and `E2EExtractionEventProbe` compares the funds and theft extraction events directly.

## Scope and open work

These theorems cover soundness for native SOL vaults and legacy SPL Token (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) vaults. Token-2022 accounts and extensions fail closed in the pool program and lie outside this closure, and end-to-end adaptive multi-user privacy sits outside this closure.

Four boundaries lie outside the proved statements. First, the campaign transaction model covers single-instruction transactions with non-pool cross-program invocation subtrees and excludes atomic multi-instruction transactions that interleave several pool or foreign instructions. Second, Lean verifies the Charon and Aeneas translations of the Rust source rather than compiled Solana sBPF bytecode, so equivalence between the Rust source and the deployed ELF binaries, together with binding the opaque program identifiers to deployed binary bytes, sits inside the trusted toolchain boundary. Third, the pinned `1b85fbcc301` source precedes the duplicate-salt fix, so an attacker can create a duplicate-salt deposit that misleads a recipient about receiving a spendable payment without being able to steal funds from the pool. Fourth, the non-vacuity payout exhibits take an explicit witness that a valid withdrawal executes to completion, paired with the archived devnet settlement trace in [review/devnet.json](../../review/devnet.json). For the genesis-derived SPL theorems (`*_from_as8i_genesis`), four pre-genesis deployment conditions on the vault authority address remain explicit hypotheses because pool initialisation does not pass the vault authority as an account parameter, and adopting non-pool SPL custody (`NonPoolSplTokenCustodyRow`) includes 256-bit SHA-256 non-collision against cross-program PDAs and `create_with_seed` addresses (`SPL3-S1` and `SPL3-S2` in [AUDIT-SPL-3.md](AUDIT-SPL-3.md)).

## Assumptions and adopted runtime rows

Both the native-SOL and legacy SPL headline theorems rely on three groups of explicitly stated trust boundaries, documented in full in [SOUND-LEDGER.md](SOUND-LEDGER.md), [SPL.md](SPL.md), [SPL-ROWS-PROPOSED.md](SPL-ROWS-PROPOSED.md), [AUDIT-FINAL-2.md](AUDIT-FINAL-2.md), and [AUDIT-SPL-3.md](AUDIT-SPL-3.md):

- **Cryptographic assumptions.** SHA-256 is modelled as a random oracle. The theorems assume bounded collision resistance for Poseidon2 tree compression, note commitments, and nullifier keys (`proofs/end-to-end/E2EAdopted20261213.lean` and `proofs/end-to-end/E2ECampaignConservation.lean`), key-recovery hardness of Poseidon2 key derivation in the random-oracle model (`proofs/end-to-end/E2EWitnessHardnessN1.lean`), and HKDF-SHA256 pseudorandom-function key independence across users (`proofs/end-to-end/E2EHKDFKeyIndependence.lean`).
- **Adopted Solana runtime, legacy SPL Token, SDK, and Rust library rows.** Untranslated Solana runtime calls, legacy `Tokenkeg` CPI boundaries (`SPL-R1` through `SPL-R5`, adopted 20 December 2026 in `proofs/end-to-end/E2ESplRows.lean`), SDK helpers, and Rust standard-library functions are specified by owner-adopted contract hypotheses (listed with their Lean definitions in `proofs/end-to-end/E2EAdopted20261213.lean`, `proofs/end-to-end/E2EAdoptedRows20261219.lean`, `proofs/end-to-end/E2ESplRows.lean`, and [TRUST.md](../../TRUST.md)). The Solana validator is trusted to execute the pool, verifier, and legacy SPL Token programs in agreement with their specifications.
- **Explicit non-adopted allocation premise on `theoremB6_*` and `theoremB6_SPL_*`.** The multi-user theorems carry one explicit non-adopted premise (`HonestProverAllocSucceeds`, defined in `proofs/end-to-end/E2ETheoremB6Alloc.lean`) stating that the honest client device's heap allocator succeeds on the finite buffer sizes requested by the browser prover, from `816` bytes up to one `16` MiB buffer. `theoremA5` and `theoremA5_SPL*` carry zero non-adopted premises.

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

The landing replay receipts, conservative byte-identity comparison for the seven shared base modules, and full `#print axioms` audit are recorded in [LANDING-20261220.md](LANDING-20261220.md) (native SOL) and [LANDING-SPL-20261220.md](LANDING-SPL-20261220.md) (legacy SPL tokens).

## Where the statements live

| Item | Module | File |
|---|---|---|
| Unaided native SOL funds theorem | `E2ETheoremA5` | [E2ETheoremA5.lean](../../proofs/end-to-end/E2ETheoremA5.lean) |
| Multi-user unified soundness theorem (native SOL) | `E2ETheoremB6` | [E2ETheoremB6.lean](../../proofs/end-to-end/E2ETheoremB6.lean) |
| Unaided legacy SPL token funds theorems | `E2ESplTheoremA5` | [E2ESplTheoremA5.lean](../../proofs/end-to-end/E2ESplTheoremA5.lean) |
| Multi-user unified soundness theorems (legacy SPL) | `E2ESplTheoremB6` | [E2ESplTheoremB6.lean](../../proofs/end-to-end/E2ESplTheoremB6.lean) |
| Adopted legacy SPL runtime rows (`SPL-R1`–`SPL-R5`) | `E2ESplRows` | [E2ESplRows.lean](../../proofs/end-to-end/E2ESplRows.lean) |
| Release bit-security inequalities | `E2ETheoremB6Release` | [E2ETheoremB6Release.lean](../../proofs/end-to-end/E2ETheoremB6Release.lean) |
| Extraction event comparison | `E2EExtractionEventProbe` | [E2EExtractionEventProbe.lean](../../proofs/end-to-end/E2EExtractionEventProbe.lean) |
| Conditional non-vacuity (`theoremA5`) | `E2ETheoremA5ConditionalNonVacuity` | [E2ETheoremA5ConditionalNonVacuity.lean](../../proofs/end-to-end/E2ETheoremA5ConditionalNonVacuity.lean) |
| Conditional non-vacuity (`theoremB6`) | `E2ETheoremB6ConditionalNonVacuity` | [E2ETheoremB6ConditionalNonVacuity.lean](../../proofs/end-to-end/E2ETheoremB6ConditionalNonVacuity.lean) |
| Conditional & joint non-vacuity (`theoremA5_SPL*`, `SPL-R1`–`SPL-R5`) | `E2ESplNonVacuity` | [E2ESplNonVacuity.lean](../../proofs/end-to-end/E2ESplNonVacuity.lean) |
| Conditional non-vacuity (`theoremB6_SPL*`) | `E2ESplB6NonVacuity` | [E2ESplB6NonVacuity.lean](../../proofs/end-to-end/E2ESplB6NonVacuity.lean) |
| Native-SOL end-to-end module manifest | `SELECTION-E2E-20261220.tsv` | [SELECTION-E2E-20261220.tsv](../../build/proofs/selection/SELECTION-E2E-20261220.tsv) |
| Legacy SPL end-to-end module manifest | `SELECTION-E2E-SPL-20261220.tsv` | [SELECTION-E2E-SPL-20261220.tsv](../../build/proofs/selection/SELECTION-E2E-SPL-20261220.tsv) |
| Premise ledger | `SOUND-LEDGER.md` | [SOUND-LEDGER.md](SOUND-LEDGER.md) |
| Legacy SPL soundness overview and adopted rows | `SPL.md`, `SPL-ROWS-PROPOSED.md` | [SPL.md](SPL.md), [SPL-ROWS-PROPOSED.md](SPL-ROWS-PROPOSED.md) |
| Independent release audits | `AUDIT-FINAL-2.md`, `AUDIT-SPL-3.md` | [AUDIT-FINAL-2.md](AUDIT-FINAL-2.md), [AUDIT-SPL-3.md](AUDIT-SPL-3.md) |
| Landing replay and statement-identity records | `LANDING-20261220.md`, `LANDING-SPL-20261220.md` | [LANDING-20261220.md](LANDING-20261220.md), [LANDING-SPL-20261220.md](LANDING-SPL-20261220.md) |
