# Aspis

On 30 December 2026, the NSA, CISA and NIST warned that elliptic-curve pairing-based cryptography, the basis of most zk-SNARK privacy systems, "should be mitigated immediately". Aspis is a private payment pool on Solana that hides senders, recipients, amounts and balances for SOL and SPL tokens using only hashes, verifying a full 128-bit Circle STARK proof natively on chain and settling atomically in one transaction without a trusted setup or SNARK wrapper. The full payment flow already runs live on Solana's post-quantum Edgenet with every account and upgrade authority using ML-DSA-44, backed by browser and CLI wallets and 3,255 Lean 4 modules.

## By the numbers

| Property | Figure | Source |
|:---|:---|:---|
| **Static compute ceiling** | **1,225,810 CU** (analytical; Solana limit 1,400,000 CU) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md#compute-ceiling-and-signed-litesvm-measurements) |
| **Adversarial LiteSVM peak** | **1,194,118 CU** (measured worst case) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md#compute-ceiling-and-signed-litesvm-measurements) |
| **Live devnet peak** | **1,172,966 CU** (measured, CLI wallet) | [DEVNET9.md](proofs/v2/DEVNET9.md#5-cli-wallet-matrix-and-watch-only-checks-v2-pin-9-client-r16-cli_wallet_v2) |
| **Live Edgenet peak** | **1,174,120 CU** (measured, ML-DSA-44) | [EDGENET9.md](proofs/v2/EDGENET9.md#2-eight-payment-matrix-watch-only-fvk-checks-and-wire-audit) |
| **Per-proof soundness** | **Below 2^-133** (proved, random oracle, no grinding) | [CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md) |
| **Wallet privacy** | **Below 2^-130.24** (proved simulation distance) | [WalletCodeNK.lean](proofs/v2/nkrefine/WalletCodeNK.lean#L117) |
| **Honest completeness** | **Below 4.21 × 10^-9** (proved reachable-state failure) | [COMPLETE9.md](proofs/v2/COMPLETE9.md) |
| **Proof size** | **65,372 bytes** (staged before settlement) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md) |
| **Browser proving time** | **3.39 seconds** (measured, Edgenet WebAssembly) | [EDGENET9.md](proofs/v2/EDGENET9.md#3-browser-webassembly-ml-dsa-44-wallet-in-headless-chromium) |
| **Browser payment time** | **8.42 seconds** (measured, Edgenet end to end) | [EDGENET9.md](proofs/v2/EDGENET9.md#3-browser-webassembly-ml-dsa-44-wallet-in-headless-chromium) |
| **Lean 4 verification** | **3,255 compiled modules** (measured replay, zero `sorry`) | [REPLAY9.md](proofs/v2/REPLAY9.md#measured-replay-results) |

## Post-quantum privacy for Solana

Aspis runs the full private payment flow today on Solana's post-quantum Edgenet, covering deposits, proof staging, native STARK verification and atomic settlement across 204 of 204 ML-DSA-44 transactions at a 1,174,120 CU peak ([SOL deposit](https://explorer.solana.com/tx/357eca8c5d9be953829051b86d2e1c6331e1e8facbae2f846e196602e72f5dc3?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com), [SPL withdrawal](https://explorer.solana.com/tx/d4d9ada78b6e87c2d521ef83a6eb7ee78dd9cdfaef5721be4663933eb25d6bfb?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com); [EDGENET9.md](proofs/v2/EDGENET9.md), [EDGENETPQ.md](proofs/v2/EDGENETPQ.md)). Every key on Edgenet is post-quantum, including the ML-DSA-44 upgrade authority governing all five active programs ([`EpK5o1nH…`](https://explorer.solana.com/address/EpK5o1nH1Luf2RQ31mmbjS5HwJ36cSJBmxTaZGqGMJns?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)). In Chromium, the WebAssembly wallet deposits 0.500 SOL ([`26ecb0f2…`](https://explorer.solana.com/tx/26ecb0f20683865cc606dcc370707b424f1f17c18def4ec0ccf0b98577837775?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)), proves a 0.150 SOL transfer on 8 threads in 3.39 seconds, and settles in one ML-DSA-44 transaction in 8.42 seconds ([`50e1ae34…`](https://explorer.solana.com/tx/50e1ae347900d0797db478c83f800808ee9436781d0743d83629dfd955311a56?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com), 1,157,427 CU), while all 13 ML-DSA-44 negative checks reject with state unchanged.

On 30 December 2026, the NSA, CISA, NIST, ODNI and ONCD issued the [USG Follow-Up Joint Statement on Post-Quantum Cryptography](https://www.cisa.gov/news-events/news/usg-follow-joint-statement-post-quantum-cryptography), citing new mathematical findings by frontier labs to list elliptic-curve pairing-based cryptography among algorithms that "are the most vulnerable and should be mitigated immediately" and placing Ed25519 and P-256 on an accelerated migration timeline. Pairing-based zk-SNARKs (Groth16, PLONK with KZG) depend on elliptic-curve pairings, whereas Aspis builds proofs solely from hashes (Circle STARK over Mersenne-31, Poseidon2, SHA-256), with no pairings and no elliptic curves. As Solana rolls out SIMD-0759 toward early-2027 mainnet asset security, Aspis replaces Ed25519 with ML-DSA-44 on Edgenet today and encrypts notes with X-Wing (ML-KEM-768 with X25519), a hybrid that stays secure while either part holds.

## How Aspis works

Deposits record Poseidon2 note commitments in the pool's Merkle trees. Spends prove membership, split-key ownership and conservation with a Circle STARK over M31 (`p = 2^31 - 1`) on the `2^31`-point circle `x^2 + y^2 = 1`. On sBPF v3, 64-bit reduction modulo `2^31 - 1` compiles to one `mod64` instruction, shrinking the verifier to 857,224 bytes and bounding every admitted proof at 1,225,810 CU.

Settled spends write permanent nullifier accounts to block double-spending. Splitting the spending secret from the nullifier key enables watch-only full viewing keys (`aspisfvk2:`) that decrypt notes and track spends without spend power, plus incoming viewing keys (`aspisivk2:`). Nineteen upload transactions on devnet (16 on Edgenet's 8,192-byte v2 packets) stage the 65,372-byte proof and 848-byte afterstate before one atomic transaction verifies and settles. Users submit directly, via any relayer, or via Kora v3.1.0 ([RELAYFACTS.md](proofs/v2/RELAYFACTS.md)), with recipient, amount, fee and expiry bound in Fiat-Shamir so relayers never custody funds or redirect payments.

## Verified in Lean 4

Charon and Aeneas translate the Rust verifier, pool, prover, wallet client and key tree into Lean 4, replaying 3,251 closure and 4 audit modules in 6,958.47 seconds at 6.82 GiB peak memory with zero `sorry` ([REPLAY9.md](proofs/v2/REPLAY9.md#measured-replay-results)). Porting BCH+25 Theorem 4.6 from [ArkLib](https://github.com/Verified-zkEVM/ArkLib) ([ARKLIB.md](proofs/v2/ARKLIB.md)) proves per-proof soundness below `2^-133` without grinding or coding conjectures ([CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md)).

Code-level theorems on native SOL and legacy SPL pools bound wallet privacy below `2^-130.24` (`2^-142.98` single payment; [NKMODEL.md](proofs/v2/NKMODEL.md#certified-rank-minors-and-proved-wallet-and-browser-privacy)) and honest spend failure below `4.21 × 10^-9` ([COMPLETE9.md](proofs/v2/COMPLETE9.md)), and verify custody, conservation, nullifier uniqueness, redirect resistance, viewing-key tracking and non-spendability, unique salts ([FGRED.md](proofs/v2/FGRED.md)) and slot expiry. All hypotheses are explicit across 236 audited declarations ([axioms-pin9.tsv](proofs/v2/replay/axioms-pin9.tsv), 86 `#print axioms` names comprising 3 standard Lean axioms and 83 Aeneas externals); see [TRUST.md](TRUST.md) and [docs/COVERAGE.md](docs/COVERAGE.md).

## Live deployments

| Cluster | Pool | Verifier | Registry | Upload / Carrier |
|:---|:---|:---|:---|:---|
| **Solana devnet** | [`HCPGQSt…uK7q8ZQ4`](https://explorer.solana.com/address/HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4?cluster=devnet) | [`Co3qeU1…WAtSuKS4`](https://explorer.solana.com/address/Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4?cluster=devnet) | [`7DSdKPa…4LFJfip`](https://explorer.solana.com/address/7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip?cluster=devnet) | [`6PYiup2…VYZx7Kk`](https://explorer.solana.com/address/6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk?cluster=devnet) |
| **Edgenet (ML-DSA-44)** | [`A1QBiZM…19a8yZcg`](https://explorer.solana.com/address/A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | [`J9VGSXv…Q6neXk4T`](https://explorer.solana.com/address/J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | [`68yiDoL…kkUZ2jxU`](https://explorer.solana.com/address/68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) | [`HdF6Srq…ENNrFhoo`](https://explorer.solana.com/address/HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) / [`BnhsW8p…6F2Tdrh1`](https://explorer.solana.com/address/BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) |

On devnet, all eight SOL and bump-241 SPL payment combinations settled in one transaction each, peaking at 1,171,875 CU in the matrix ([SPL withdrawal](https://explorer.solana.com/tx/WuJzK5KZUMoWD1FykCGutjQxT7DLmtM2F4zKtNS5GoPaz4JoaJeDJesh7p1aiJsZYdYWq9Q8pcoWvKYggEMXpmX?cluster=devnet)), 1,172,966 CU in the CLI and 1,170,249 CU in the browser. Thirteen forged split-key proofs failed on chain, including viewing-key spend attempts on [SOL](https://explorer.solana.com/tx/4tuyEMFtsnqMyKTdGgYRodGfkF9TbUoz6kMBnRaoJknriFEiGbtBTQf1zBNnswyeD3z6D8Bv2t82BngTfmnvY3GF?cluster=devnet) and [SPL](https://explorer.solana.com/tx/3q667ahgYwcEBFzxpJKrgtPUwYWChTg8x4YLYQ1f8nmLHYnt32YPedn3HaAQAcgVtJdvLqCRAMsrLsvcA9zZk72U?cluster=devnet) ([DEVNET9.md](proofs/v2/DEVNET9.md)). Self-submitted transfers settled from the CLI ([`5mGpxVrA…`](https://explorer.solana.com/tx/5mGpxVrABDi3ECE2K8M8KpQcgVKZFUEatih1fcSaq1TgEr9SQLCM7chNa4N5MAf914AC1vXGGybgAuugChGNoBnK?cluster=devnet), 1,151,549 CU) and browser ([`3FoGYfjp…`](https://explorer.solana.com/tx/3FoGYfjpieUG3Vg5z9HWCU1LNCamy7tvHtZ8CjhCKrtKySRpRjPDv9eJfsaPGtPL4CdnUXYFkLknLCTmwu1U32XV?cluster=devnet), 1,154,969 CU), alongside two third-party relayers and Kora v3.1.0 ([`5SvAGK8j…`](https://explorer.solana.com/tx/5SvAGK8jpRyCcGEtQXe2Ue6pTtyQcN9e5pxmbTcLqQcnL45zXtNQ97YhrVrwJVJ8EtmNDcL8iwA5X7iQNwdWUxfe?cluster=devnet), 1,149,968 CU; [RELAYFACTS.md](proofs/v2/RELAYFACTS.md)).

## Reproduce and read further

```sh
bash proofs/v2/pin_check_main.sh .
python3 -B proofs/v2/replay/check_main.py
bash build/programs/build-v2-programs.sh WORKDIR .
bash build/programs/build-v2-client.sh WORKDIR bins cli litesvm lib-test service-test wasm
```

On-chain programs are in `programs/`, core crates in `crates/`, wallets and services in `v2-browser-wallet/`, `v2-wallet-service/`, `cli-wallet/` and `indexer/`, and Lean proofs in [proofs/v2/](proofs/v2/README.md). See [REVIEWERS.md](REVIEWERS.md) for hashes, replay commands and theorems, [TRUST.md](TRUST.md) for assumptions, and [docs/COVERAGE.md](docs/COVERAGE.md) for coverage. Aspis V1 (55,815-byte proofs, 22 queries, 100-bit soundness) is preserved at tag [`v1`](https://github.com/DJBarker87/aspisZK/tree/v1) ([docs/V1.md](docs/V1.md)). I teach mathematics and built Aspis as a solo research project with AI-assisted engineering ([CITATION.cff](CITATION.cff), [MIT](LICENSE-MIT) / [Apache-2.0](LICENSE-APACHE)).
