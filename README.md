# Aspis

Aspis is a private payment pool on Solana that hides senders, recipients, amounts and balances for SOL and SPL tokens. Each spend is authorised by a full 128-bit hash-based Circle STARK proof, verified natively on chain and settled atomically in a single transaction without a trusted setup or a SNARK wrapper. Both a WebAssembly browser wallet and a command-line wallet run live today, backed by 3,255 machine-checked Lean 4 modules covering the mathematics and the translated Rust code.

## By the numbers

| Property | Figure | Source |
| :--- | :--- | :--- |
| **Static compute ceiling** | **1,225,810 CU** (analytical worst case; limit 1,400,000 CU) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md#compute-ceiling-and-signed-litesvm-measurements) |
| **Adversarial LiteSVM peak** | **1,194,118 CU** (traced worst-case inputs) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md#compute-ceiling-and-signed-litesvm-measurements) |
| **Live devnet peak** | **1,172,966 CU** (command-line wallet) | [DEVNET9.md](proofs/v2/DEVNET9.md#5-cli-wallet-matrix-and-watch-only-checks-v2-pin-9-client-r16-cli_wallet_v2) |
| **Live Edgenet peak** | **1,174,120 CU** (post-quantum ML-DSA-44) | [EDGENET9.md](proofs/v2/EDGENET9.md#2-eight-payment-matrix-watch-only-fvk-checks-and-wire-audit) |
| **Per-proof soundness** | **Below 2^-133** (random-oracle model, no grinding) | [CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md) |
| **Wallet privacy** | **Below 2^-130.24** (distance from simulation) | [WalletCodeNK.lean](proofs/v2/nkrefine/WalletCodeNK.lean#L117) |
| **Honest completeness** | **Below 4.21 × 10^-9** (failure from any reachable state) | [COMPLETE9.md](proofs/v2/COMPLETE9.md) |
| **Proof size** | **65,372 bytes** (staged before settlement) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md) |
| **Browser proving time** | **3.39 seconds** (WebAssembly on Edgenet) | [EDGENET9.md](proofs/v2/EDGENET9.md#3-browser-webassembly-ml-dsa-44-wallet-in-headless-chromium) |
| **Browser payment time** | **8.42 seconds** (end to end on Edgenet) | [EDGENET9.md](proofs/v2/EDGENET9.md#3-browser-webassembly-ml-dsa-44-wallet-in-headless-chromium) |
| **Lean 4 verification** | **3,255 compiled modules** (zero `sorry` in clean replay) | [REPLAY9.md](proofs/v2/REPLAY9.md#measured-replay-results) |

## Post-quantum privacy for Solana

<!-- ANNOUNCEMENT -->

Solana is moving account authentication to post-quantum ML-DSA-44 signatures under SIMD-0759, with Anza's Edgenet live today and mainnet asset security targeted for early 2027. Pairing-based SNARK privacy protocols such as Groth16 rely on elliptic curves that break under a quantum computer. Aspis builds its spend proofs solely from hashes and encrypts notes with X-Wing (X25519 paired with ML-KEM-768), so the privacy layer is already post-quantum.

Aspis already runs on Edgenet under an ML-DSA-44 upgrade authority, with 204 of 204 audited transactions signed exclusively with ML-DSA-44 and peaking at 1,174,120 CU ([SPL withdrawal with fee](https://explorer.solana.com/tx/d4d9ada78b6e87c2d521ef83a6eb7ee78dd9cdfaef5721be4663933eb25d6bfb?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com); [EDGENET9.md](proofs/v2/EDGENET9.md), [EDGENETPQ.md](proofs/v2/EDGENETPQ.md)). In Chromium, the WebAssembly wallet proves a 0.150 SOL transfer on 8 threads in 3.39 seconds and settles in one ML-DSA-44 transaction in 8.42 seconds ([`50e1ae34…`](https://explorer.solana.com/tx/50e1ae347900d0797db478c83f800808ee9436781d0743d83629dfd955311a56?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com), 1,157,427 CU), while all 13 ML-DSA-44 negative checks fail with state unchanged.

## How Aspis works

Depositing SOL or an SPL token records a Poseidon2 note commitment in the pool's Merkle trees. To spend a note, the wallet computes a Circle STARK proof over M31 (`p = 2^31 - 1`) on the circle `x^2 + y^2 = 1` of `2^31` points. On sBPF v3, reducing a 64-bit product modulo `2^31 - 1` compiles to one `mod64` instruction, shrinking the verifier binary to 857,224 bytes and bounding every admitted proof at 1,225,810 CU.

Each settled spend writes a permanent nullifier account to prevent double-spending. Separating the spending secret from the nullifier key lets wallets export watch-only full viewing keys (`aspisfvk2:`) that decrypt incoming notes and detect outgoing spends without spend authority, alongside incoming viewing keys (`aspisivk2:`).

Before settlement, 19 upload transactions on devnet (16 on Edgenet's 8,192-byte v2 packets) stage the 65,372-byte proof and 848-byte afterstate, and one atomic transaction verifies the proof and updates the pool. Users submit from their own key, any third-party relayer, or Solana's Kora v3.1.0 fee payer ([RELAYFACTS.md](proofs/v2/RELAYFACTS.md)). The recipient, amount, fee and expiry slot enter the Fiat-Shamir transcript, so a relayer never holds user funds and cannot redirect a payment.

## Verified in Lean 4

Charon and Aeneas translate the Rust verifier, pool, prover, wallet client and key tree into Lean 4. Across 3,251 closure and 4 audit modules (replayed in 6,958.47 seconds at 6.82 GiB peak memory with zero `sorry`; [REPLAY9.md](proofs/v2/REPLAY9.md#measured-replay-results)), Lean proves code-level theorems for native SOL and legacy SPL pools. Proximity uses BCH+25 Theorem 4.6 ported from [ArkLib](https://github.com/Verified-zkEVM/ArkLib) ([ARKLIB.md](proofs/v2/ARKLIB.md)), proving per-proof soundness below `2^-133` without grinding or coding conjectures ([CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md)).

Lean also bounds wallet privacy below `2^-130.24` (`2^-142.98` per single payment; [NKMODEL.md](proofs/v2/NKMODEL.md#certified-rank-minors-and-proved-wallet-and-browser-privacy)) and honest spend failure below `4.21 × 10^-9` ([COMPLETE9.md](proofs/v2/COMPLETE9.md)), and verifies vault custody, note conservation, nullifier uniqueness, redirect resistance, viewing-key spend detection and non-spendability, unique note salts ([FGRED.md](proofs/v2/FGRED.md)) and slot expiry. All assumptions appear as explicit hypotheses across 236 audited declarations ([axioms-pin9.tsv](proofs/v2/replay/axioms-pin9.tsv), 86 `#print axioms` names: 3 standard Lean axioms and 83 Aeneas externals); see [TRUST.md](TRUST.md) and [docs/COVERAGE.md](docs/COVERAGE.md).

## Live deployments

| Cluster | Pool | Verifier | Registry | Upload / Carrier |
| :--- | :--- | :--- | :--- | :--- |
| **Solana devnet** | [`HCPGQSt…uK7q8ZQ4`](https://explorer.solana.com/address/HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4?cluster=devnet) | [`Co3qeU1…WAtSuKS4`](https://explorer.solana.com/address/Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4?cluster=devnet) | [`7DSdKPa…4LFJfip`](https://explorer.solana.com/address/7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip?cluster=devnet) | [`6PYiup2…VYZx7Kk`](https://explorer.solana.com/address/6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk?cluster=devnet) |
| **Edgenet (ML-DSA-44)** | [`A1QBiZM…19a8yZcg`](https://explorer.solana.com/address/A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | [`J9VGSXv…Q6neXk4T`](https://explorer.solana.com/address/J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | [`68yiDoL…kkUZ2jxU`](https://explorer.solana.com/address/68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | [`HdF6Srq…ENNrFhoo`](https://explorer.solana.com/address/HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) / [`BnhsW8p…6F2Tdrh1`](https://explorer.solana.com/address/BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

On devnet, all eight SOL and SPL payment combinations settled in one transaction each, peaking at 1,171,875 CU in the matrix ([SPL withdrawal with fee](https://explorer.solana.com/tx/WuJzK5KZUMoWD1FykCGutjQxT7DLmtM2F4zKtNS5GoPaz4JoaJeDJesh7p1aiJsZYdYWq9Q8pcoWvKYggEMXpmX?cluster=devnet)), 1,172,966 CU in the CLI and 1,170,249 CU in the browser. Thirteen forged split-key proofs failed on chain, including viewing-key spend attempts on [SOL](https://explorer.solana.com/tx/4tuyEMFtsnqMyKTdGgYRodGfkF9TbUoz6kMBnRaoJknriFEiGbtBTQf1zBNnswyeD3z6D8Bv2t82BngTfmnvY3GF?cluster=devnet) and [SPL](https://explorer.solana.com/tx/3q667ahgYwcEBFzxpJKrgtPUwYWChTg8x4YLYQ1f8nmLHYnt32YPedn3HaAQAcgVtJdvLqCRAMsrLsvcA9zZk72U?cluster=devnet) ([DEVNET9.md](proofs/v2/DEVNET9.md)). Transfers also settled without a relayer from the CLI ([`5mGpxVrA…`](https://explorer.solana.com/tx/5mGpxVrABDi3ECE2K8M8KpQcgVKZFUEatih1fcSaq1TgEr9SQLCM7chNa4N5MAf914AC1vXGGybgAuugChGNoBnK?cluster=devnet), 1,151,549 CU) and browser ([`3FoGYfjp…`](https://explorer.solana.com/tx/3FoGYfjpieUG3Vg5z9HWCU1LNCamy7tvHtZ8CjhCKrtKySRpRjPDv9eJfsaPGtPL4CdnUXYFkLknLCTmwu1U32XV?cluster=devnet), 1,154,969 CU), via two third-party relayers, and via Kora v3.1.0 ([`5SvAGK8j…`](https://explorer.solana.com/tx/5SvAGK8jpRyCcGEtQXe2Ue6pTtyQcN9e5pxmbTcLqQcnL45zXtNQ97YhrVrwJVJ8EtmNDcL8iwA5X7iQNwdWUxfe?cluster=devnet), 1,149,968 CU; [RELAYFACTS.md](proofs/v2/RELAYFACTS.md)).

## Reproduce and read further

```sh
bash proofs/v2/pin_check_main.sh .
python3 -B proofs/v2/replay/check_main.py
bash build/programs/build-v2-programs.sh WORKDIR .
bash build/programs/build-v2-client.sh WORKDIR bins cli litesvm lib-test service-test wasm
```

On-chain programs are in `programs/`, core crates in `crates/`, wallets and services in `v2-browser-wallet/`, `v2-wallet-service/`, `cli-wallet/` and `indexer/`, and Lean proofs in [proofs/v2/](proofs/v2/README.md). See [REVIEWERS.md](REVIEWERS.md) for hashes, replay commands and theorems, [TRUST.md](TRUST.md) for assumptions, and [docs/COVERAGE.md](docs/COVERAGE.md) for coverage. Aspis V1 (55,815-byte proofs, 22 queries, 100-bit soundness) is preserved at git tag [`v1`](https://github.com/DJBarker87/aspisZK/tree/v1) ([docs/V1.md](docs/V1.md)). I teach mathematics and built Aspis as a solo research project with AI-assisted engineering ([CITATION.cff](CITATION.cff), [MIT](LICENSE-MIT) / [Apache-2.0](LICENSE-APACHE)).
