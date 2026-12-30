# Aspis

Private payments on Solana, verified natively on chain in a single transaction.

Aspis is a shielded payment pool for SOL and SPL tokens that hides senders, recipients, amounts and balances. To spend funds privately, a wallet computes a zero-knowledge proof that a Solana program verifies directly on chain, and the pool program settles the transfer or withdrawal atomically in the same transaction. Every admitted proof stays within an unconditional ceiling of 1,225,810 compute units, well inside Solana's 1,400,000 limit.

The proof system is a hash-based Circle STARK over the Mersenne prime field M31. Aspis needs no trusted setup, no elliptic-curve wrapper, no off-chain committee and no proof-of-work grinding. The protocol provides 128-bit security in the standard sense used by Zcash and StarkWare, using post-quantum-friendly hashing and hybrid post-quantum note encryption.

Machine-checked Lean 4 proofs cover both the mathematics and the translated Rust source of the verifier, the pool program, the prover, the wallet client and full viewing keys. Every module compiles cleanly from scratch with zero `sorry` declarations.

The complete system runs live on Solana devnet and on Anza's post-quantum Edgenet, where every transaction is signed with ML-DSA-44 and a browser WebAssembly wallet proves a payment in 3.39 seconds. Both a browser wallet and a command-line wallet ship with watch-only full viewing keys that track incoming notes and outgoing spends without holding spending secrets. The on-chain programs require no relayer, so payments settle directly from a user key, through any third-party relayer or through Solana's Kora fee payer, and a relayer never holds user funds and cannot redirect a payment.

## By the numbers

| Property | Figure | Source |
| :--- | :--- | :--- |
| **Static compute ceiling** | **1,225,810 CU** (analytical worst case across every admitted proof) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md#compute-ceiling-and-signed-litesvm-measurements) |
| **Adversarial LiteSVM peak** | **1,194,118 CU** (measured across traced worst-case inputs) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md#compute-ceiling-and-signed-litesvm-measurements) |
| **Live devnet peak** | **1,172,966 CU** (measured in the command-line wallet) | [DEVNET9.md](proofs/v2/DEVNET9.md#5-cli-wallet-matrix-and-watch-only-checks-v2-pin-9-client-r16-cli_wallet_v2) |
| **Live Edgenet peak** | **1,174,120 CU** (measured with post-quantum ML-DSA-44 signing) | [EDGENET9.md](proofs/v2/EDGENET9.md#2-eight-payment-matrix-watch-only-fvk-checks-and-wire-audit) |
| **Per-proof soundness** | **Below 2^-133** (proved in the random-oracle model, no grinding) | [CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md) |
| **Wallet privacy** | **Below 2^-130.24** (proved statistical distance from simulation) | [WalletCodeNK.lean](proofs/v2/nkrefine/WalletCodeNK.lean#L117) |
| **Honest completeness** | **Below 4.21 × 10^-9** (proved failure probability from any reachable state) | [COMPLETE9.md](proofs/v2/COMPLETE9.md) |
| **Proof size** | **65,372 bytes** (staged in temporary upload accounts before settlement) | [V2-PIN-9.md](proofs/v2/V2-PIN-9.md) |
| **Browser proving time** | **3.39 seconds** (measured in WebAssembly on post-quantum Edgenet) | [EDGENET9.md](proofs/v2/EDGENET9.md#3-browser-webassembly-ml-dsa-44-wallet-in-headless-chromium) |
| **Browser payment time** | **8.42 seconds** (measured end to end on post-quantum Edgenet) | [EDGENET9.md](proofs/v2/EDGENET9.md#3-browser-webassembly-ml-dsa-44-wallet-in-headless-chromium) |
| **Lean 4 verification** | **3,255 compiled modules** (zero `sorry` across the full clean-room replay) | [REPLAY9.md](proofs/v2/REPLAY9.md#measured-replay-results) |

## How Aspis works

When a user deposits SOL or an SPL token into the shielded pool, the pool program records a private note in its on-chain Merkle trees. A note is a Poseidon2 cryptographic commitment to an owner key, an amount, an asset identifier and a random salt. To spend a note privately, the wallet computes a Circle STARK proof. The proof establishes that the note belongs to a recorded pool root, that the spender holds both the spending secret and the nullifier key matching the note's owner key, and that the outgoing payment plus any fee and change note equals the input amount. The proof also binds the note's nullifier to the nullifier key and salt. The nullifier is a unique serial number for the note, and the pool program stores each spent nullifier in a permanent marker account so the same note can never be spent twice.

Separating the spending secret from the nullifier key allows a wallet to export a pool-scoped full viewing key (`aspisfvk2:`) while keeping the spending secret offline. A watch-only wallet holding a full viewing key decrypts every incoming deposit, issued address and change note, recomputes every note's exact nullifier from the nullifier key and salt, and detects outgoing spends directly from on-chain nullifier markers, but cannot construct a valid spend proof. A narrower incoming viewing key (`aspisivk2:`) decrypts incoming notes without revealing outgoing spends. Each note payload is encrypted with X-Wing, combining X25519 with post-quantum ML-KEM-768, and attached to the transaction so only the intended recipient can decrypt an incoming note and restore a balance from chain history. When a payment exceeds any single unspent note, both the browser wallet and the command-line wallet split the payment into ordinary shielded parts for approval.

Because a 65,372-byte proof exceeds Solana's single-packet transaction size, the proof bytes and an 848-byte afterstate are uploaded across 19 staging transactions on devnet (or 16 on Edgenet's 8,192-byte v2 packets) into temporary accounts. A single atomic settlement transaction then invokes the on-chain verifier, checks the pool rules and updates balances and nullifiers together. Neither the pool program nor the verifier privileges a relayer, so payments can be submitted directly from a user key (demonstrated live on devnet with a client self-submission overlay), through any third-party `relayer_v2` operator configured by URL, or through Solana's stock Kora fee payer ([RELAYFACTS.md](proofs/v2/RELAYFACTS.md)). Every economic field of a payment, including the recipient, amount, fee, fee payout account, encrypted-note digest and expiry slot, enters the proof's Fiat-Shamir transcript. The pool program checks each of those fields against the transaction's accounts, so a relayer never holds user principal and cannot redirect funds, change a fee or settle an expired payment.

Verification fits inside one Solana transaction because the STARK works over the Mersenne prime field M31, where `p = 2^31 - 1` and every element fits in a 32-bit integer. On Solana's sBPF v3 bytecode, reducing a 64-bit product modulo `p` compiles to a single `mod64` instruction. Compiling field reductions to `mod64` shrinks the canonical verifier binary to 857,224 bytes and holds the worst-case compute across every admitted proof to 1,225,810 compute units. Because the multiplicative group of M31 has order `2^31 - 2` and contains no large power-of-two subgroup, the STARK evaluates polynomials over the circle `x^2 + y^2 = 1`, which has `2^31` points and provides power-of-two evaluation domains of every size required.

## Live on devnet and post-quantum Edgenet

The V2-PIN-9 program set runs live on Solana devnet: the pool [`HCPGQSt…uK7q8ZQ4`](https://explorer.solana.com/address/HCPGQStVDi2gTAJmohZGhWgUfUhzxqC3uzppuK7q8ZQ4?cluster=devnet), the verifier [`Co3qeU1…WAtSuKS4`](https://explorer.solana.com/address/Co3qeU1zWaLvAZoqgLuYRv8gnKtu5cFBhWFWWAtSuKS4?cluster=devnet), the registry [`7DSdKPa…4LFJfip`](https://explorer.solana.com/address/7DSdKPaWmRvboYB1ZjapREFtErRNbkbswGTCf4LFJfip?cluster=devnet) and the upload program [`6PYiup2…VYZx7Kk`](https://explorer.solana.com/address/6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk?cluster=devnet). All eight payment combinations across native SOL and a bump-241 SPL pool settled in one transaction each, covering private transfers, public withdrawals, zero fees and non-zero fees. Compute peaked at 1,171,875 CU in the matrix ([SPL withdrawal with fee](https://explorer.solana.com/tx/WuJzK5KZUMoWD1FykCGutjQxT7DLmtM2F4zKtNS5GoPaz4JoaJeDJesh7p1aiJsZYdYWq9Q8pcoWvKYggEMXpmX?cluster=devnet)), 1,172,966 CU in the command-line wallet and 1,170,249 CU in the browser wallet. Watch-only `aspisfvk2:` browser and command-line profiles recovered every unspent note, detected every spent note by recomputing nullifiers and rejected every spend attempt. Thirteen on-chain forged split-key proofs, including real-note viewing-key-only spend attempts on [SOL](https://explorer.solana.com/tx/4tuyEMFtsnqMyKTdGgYRodGfkF9TbUoz6kMBnRaoJknriFEiGbtBTQf1zBNnswyeD3z6D8Bv2t82BngTfmnvY3GF?cluster=devnet) and [SPL](https://explorer.solana.com/tx/3q667ahgYwcEBFzxpJKrgtPUwYWChTg8x4YLYQ1f8nmLHYnt32YPedn3HaAQAcgVtJdvLqCRAMsrLsvcA9zZk72U?cluster=devnet), failed inside the live verifier with protected accounts unchanged, alongside every replay, wrong destination, altered proof, expiry and retired-instruction check ([DEVNET9.md](proofs/v2/DEVNET9.md)). Against the same live devnet programs, private SOL transfers also settled with no relayer from the command-line wallet ([`5mGpxVrA…`](https://explorer.solana.com/tx/5mGpxVrABDi3ECE2K8M8KpQcgVKZFUEatih1fcSaq1TgEr9SQLCM7chNa4N5MAf914AC1vXGGybgAuugChGNoBnK?cluster=devnet), 1,151,549 CU) and from the browser ([`3FoGYfjp…`](https://explorer.solana.com/tx/3FoGYfjpieUG3Vg5z9HWCU1LNCamy7tvHtZ8CjhCKrtKySRpRjPDv9eJfsaPGtPL4CdnUXYFkLknLCTmwu1U32XV?cluster=devnet), 1,154,969 CU), through two independent third-party relayers, and through Solana's stock Kora v3.1.0 fee payer ([`5SvAGK8j…`](https://explorer.solana.com/tx/5SvAGK8jpRyCcGEtQXe2Ue6pTtyQcN9e5pxmbTcLqQcnL45zXtNQ97YhrVrwJVJ8EtmNDcL8iwA5X7iQNwdWUxfe?cluster=devnet), 1,149,968 CU) ([RELAYFACTS.md](proofs/v2/RELAYFACTS.md)).

On Anza's post-quantum Edgenet, the complete V2-PIN-9 deployment runs under an ML-DSA-44 upgrade authority with every transaction signed exclusively by post-quantum ML-DSA-44 accounts under SIMD-0759 and zero Ed25519 signers. The live Edgenet programs are the pool [`A1QBiZM…19a8yZcg`](https://explorer.solana.com/address/A1QBiZMfVyj2WuV3PmCHzEhASujSoAhsiojM19a8yZcg?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com), the verifier [`J9VGSXv…Q6neXk4T`](https://explorer.solana.com/address/J9VGSXvAC1t5XgtJHEj5rsBfgQQvfNEm5FS1Q6neXk4T?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com), the registry [`68yiDoL…kkUZ2jxU`](https://explorer.solana.com/address/68yiDoLEye3WwbNfqscsMimdLEyDrDsUB91skkUZ2jxU?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com), the upload program [`HdF6Srq…ENNrFhoo`](https://explorer.solana.com/address/HdF6SrqhJLyDqFo82GjjYL7s9jVNoYCQPY2VENNrFhoo?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com) and the delivery carrier [`BnhsW8p…6F2Tdrh1`](https://explorer.solana.com/address/BnhsW8pPs7ueDwo3z2dKvPyUxSDyuzn1bD326F2Tdrh1?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com). All eight SOL and bump-241 SPL payments settled in one transaction each, peaking at 1,174,120 CU ([SPL withdrawal with fee](https://explorer.solana.com/tx/d4d9ada78b6e87c2d521ef83a6eb7ee78dd9cdfaef5721be4663933eb25d6bfb?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)), with watch-only `aspisfvk2:` scans and 24-word recovery-phrase rescans verified across 204 audited ML-DSA-44 transactions. In headless Chromium, the ML-DSA-44 browser WebAssembly wallet signed a 0.500 SOL deposit and proved a 0.150 SOL private transfer in 3.39 seconds on 8 threads. The transfer settled atomically in one ML-DSA-44 transaction at 1,157,427 CU in 8.42 seconds total ([`50e1ae34…`](https://explorer.solana.com/tx/50e1ae347900d0797db478c83f800808ee9436781d0743d83629dfd955311a56?cluster=custom&customUrl=https%3A%2F%2Fedgenet.solana.com)), and all 13 ML-DSA-44 negative checks failed with pool state unchanged ([EDGENET9.md](proofs/v2/EDGENET9.md)).

## Machine-checked proofs in Lean 4

Aspis's security and completeness properties are proved in Lean 4 across 3,251 closure modules plus 4 standalone audit modules with zero `sorry` declarations, composed into code-level end-to-end security theorems for both native SOL and legacy SPL Token pools.

- **Soundness without coding conjectures.** The proximity step uses BCH+25 Theorem 4.6 (list correlated agreement on a common set), ported from the [ArkLib](https://github.com/Verified-zkEVM/ArkLib) formalisation of Reed-Solomon proximity gaps over the decic challenge field `G` ([ARKLIB.md](proofs/v2/ARKLIB.md)), so the proof assumes no coding-theory conjecture. In the random-oracle model without grinding, acceptance without a valid extracted split-key witness has probability below `2^-133` per proof, with SHA-256 and width-24 Poseidon2 at their standard 128-bit levels ([CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md)).
- **Completeness from any reachable wallet state.** After any finite sequence of deposits, checkpoints, private transfers and withdrawals on a native SOL or legacy SPL pool, an honest wallet can spend any unspent note it owns with failure probability below `4.21 × 10^-9`. The produced proof passes the translated verifier, adapter and pool program in a single transaction ([COMPLETE9.md](proofs/v2/COMPLETE9.md)).
- **Full viewing keys.** Lean proves on the split-key circuit and the translated HKDF key tree that a full viewing key (`aspisfvk2:`) resolves every deposit, issued address and change note and recomputes its exact on-chain nullifier. Holding `aspisfvk2:` leaves the spending secret independent of the viewer branch and bounds viewer spend probability by the STARK, Poseidon2 and HKDF bounds ([NKMODEL.md](proofs/v2/NKMODEL.md#key-tree-viewer-games-history-and-redirect-resistance)).
- **Vault custody, conservation and nullifier uniqueness.** Starting from pool initialisation in the translated Rust pool program, Lean proves that SPL initialisation stores the canonical vault authority bump and uses that bump for both payout legs. Across arbitrary transaction histories, nullifier markers stay unique and permanent, the vault balance never drops below deposits minus authorised payouts, and pool notes remain conserved up to the soundness and Poseidon2 collision bounds ([V2-PIN-7.md](proofs/v2/V2-PIN-7.md#master-records-custody-and-registry), [CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md)).
- **Redirect resistance and composed pool theorems.** With honest users transacting alongside an external attacker, a relayer or a full-viewing-key holder, one composed code-level theorem per pool covers native SOL and legacy SPL. Each theorem combines soundness, vault custody, note conservation, redirect resistance, viewer non-spendability, clock expiry and real-wallet privacy directly over the translated verifier, pool, prover, client and key tree ([CLOSEOUT8.md](proofs/v2/CLOSEOUT8.md), [REPLAY9.md](proofs/v2/REPLAY9.md)).
- **Privacy, unique notes and payment expiry.** Directly on the translated prover and wallet client, Lean bounds the statistical distance between published proofs and a simulator given only public payment data below `2^-130.24` (`2^-142.98` for a single split-key payment), backed by exact rank certificates over `GF(2^31 - 1)` ([NKMODEL.md](proofs/v2/NKMODEL.md#certified-rank-minors-and-proved-wallet-and-browser-privacy)). Separate Lean theorems prove that deposit and output salt derivation prevents duplicate notes ([FGRED.md](proofs/v2/FGRED.md)) and that expired settlements return `PaymentExpired` without modifying state.

The recorded clean-room replay compiled all 3,255 modules from empty object directories in 6,958.47 seconds elapsed with peak single-module memory of 6.82 GiB and zero swap ([REPLAY9.md](proofs/v2/REPLAY9.md#measured-replay-results)). Every headline theorem declaration, exact source link and hypothesis list is indexed in [REVIEWERS.md](REVIEWERS.md#the-headline-theorems) and [docs/COVERAGE.md](docs/COVERAGE.md).

## Connecting Rust to Lean and Solana

Charon and Aeneas translate the pinned Rust source of the verifier, pool program, prover, wallet client and key tree directly into Lean 4. Exact equivalence lemmas in Lean verify that the single-instruction `mod64` field reductions in both the verifier and the prover agree with exact field reduction over every canonical input. Those lemmas carry the full verifier refinement, prover coupling, privacy and completeness chain onto the V2-PIN-9 translations unchanged in statement. The four sBPF v3 programs deployed on chain build reproducibly from the exact same pinned Rust source tree and match the SHA-256 digests and toolchain versions recorded in [REVIEWERS.md](REVIEWERS.md#the-release-pin) and [V2-PIN-9.md](proofs/v2/V2-PIN-9.md#pinned-artefacts).

## Assumptions and scope

Every assumption used by the Lean proofs appears as an explicit hypothesis in the theorem signatures, so running `#check` prints the full premise list and `#print axioms` lists every logical axiom and external declaration. Across all 236 audited declarations, `#print axioms` reports the exact 86 names of [axioms-pin9.tsv](proofs/v2/replay/axioms-pin9.tsv): Lean's three standard axioms plus 83 external declarations emitted by Aeneas with zero defining equations. The full trust boundary with literature citations lives in [TRUST.md](TRUST.md) and falls into four groups:

1. **Standard cryptographic primitives.** SHA-256 ([FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)) is modelled as a classical random oracle with its 128-bit birthday collision term kept explicit. Width-24 Poseidon2 over M31 (8 full rounds, 22 partial rounds, 40-byte digests) is assumed collision-resistant and preimage-resistant at the 128-bit level. HKDF-SHA256 is assumed a pseudorandom function for the split wallet key tree, each proof draws a fresh uniform 32-byte seed from platform entropy, and encrypted notes rely on X-Wing and ChaCha20-Poly1305.
2. **Solana runtime contracts.** Named Lean hypotheses state faithful Solana runtime and SDK facts, including account ownership, transaction rollback on failure, rent exemption, cross-program invocation readback, stored-bump address creation, legacy SPL Token custody rules and verifier return-data forwarding.
3. **Allocation and execution links.** Explicit hypotheses state that Rust's fallible heap reservations succeed on the honest verifier and prover, and connect the formal security experiment to executions of the translated programs; concrete witness modules verify that the composed hypotheses hold together on recorded payments.
4. **Compiler and deployment boundary.** Charon, Aeneas, the Rust compiler, `cargo-build-sbf` and the Solana validator link the verified Rust source to running sBPF binaries (pinned versions in [TRUST.md](TRUST.md#from-lean-to-the-deployed-programs) and [REVIEWERS.md](REVIEWERS.md#the-release-pin)).

On-chain proof privacy covers proof bytes and public payment data, while network-level metadata (relayer IP addresses, withdrawal destination lookups and RPC scan cursors) lies outside the on-chain proof model ([RELAYDEST.md](proofs/v2/RELAYDEST.md#3-what-the-relayer-and-others-learn)). Token custody covers the legacy SPL Token program, and the devnet and Edgenet programs retain an upgrade authority ahead of an independent external security audit before use with real funds. Full item-by-item details of proved theorems, test suites and remaining work are recorded in [docs/COVERAGE.md](docs/COVERAGE.md).

## Reproducing the build and proofs

Verify that every Rust source file, client wallet file, copy schedule, rank certificate, translation input, REPLAY9 Lean hash map and evidence receipt matches the V2-PIN-9 release pin, and cross-check every public theorem link and axiom table against the replay receipts:

```sh
bash proofs/v2/pin_check_main.sh .
bash proofs/v2/pin_check9.sh .
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

Rebuild all four canonical sBPF v3 Solana programs and verify their SHA-256 digests against the V2-PIN-9 pin (requires `cargo-build-sbf` with platform tools `v1.57`):

```sh
bash build/programs/build-v2-programs.sh WORKDIR .
```

Build and test the WebAssembly browser wallet, command-line wallet, relayer, checkpoint keeper, SPL deposit cosigner and LiteSVM RPC server:

```sh
bash build/programs/build-v2-client.sh WORKDIR bins cli litesvm lib-test service-test wasm
```

Exact inputs and commands for replaying all 3,255 Lean compilations from empty object directories are in [REVIEWERS.md](REVIEWERS.md#replaying-the-lean-proofs) and [REPLAY9.md](proofs/v2/REPLAY9.md).

## Documentation

- [REVIEWERS.md](REVIEWERS.md): V2-PIN-9 pin hashes, toolchain versions, Lean replay instructions, headline theorem table, the 86 `#print axioms` names and Rust, LiteSVM, devnet and Edgenet test summaries.
- [TRUST.md](TRUST.md): complete assumptions list with citations, Solana runtime contracts, allocation hypotheses and compiler boundary.
- [docs/COVERAGE.md](docs/COVERAGE.md): itemised index of every proved theorem, test suite, measurement and scope item.
- [proofs/v2/README.md](proofs/v2/README.md): index of all Lean proof packages, pin records, LiteSVM, devnet, Edgenet and relayer evidence and replay scripts.

## Repository layout

- `programs/` holds the on-chain V2-PIN-9 verifier, shielded pool, verifier registry and proof upload program.
- `crates/` holds the Circle STARK prover and verifier, split-key payment statement, M31 extension-field arithmetic, wallet library (`aspis-wallet`) and hardening modules (`aspis-v2-hardening`).
- `v2-browser-wallet/` holds the WebAssembly browser wallet (with watch-only `aspisfvk2:` / `aspisivk2:` viewing keys), web interface and `wallet_v2` binary; `v2-wallet-service/` holds the relayer, SPL deposit cosigner, setup tool and checkpoint keeper.
- `cli-wallet/` holds the encrypted command-line wallet, `indexer/` holds the finalised transaction indexer, and `tools/litesvm-rpc/` holds the LiteSVM server used by signed test suites.
- `build/programs/` holds `build-v2-programs.sh` and `build-v2-client.sh` for reproducible program and wallet builds.
- `proofs/v2/` holds the Lean proofs, Charon and Aeneas translations, pin records, LiteSVM, devnet, Edgenet and relayer evidence, and replay scripts; `docs/v2-128` is a symlink to `proofs/v2` to preserve paths embedded in recorded receipts ([RELOCATE.md](proofs/v2/RELOCATE.md)).
- `programs/aspis-verifier/`, `xtask/`, `history/` and selected legacy crates remain in place for workspace compatibility.

## First version

The first version of Aspis (V1), which verified 55,815-byte proofs with 22 queries at a 100-bit soundness level, is preserved under the git tag [`v1`](https://github.com/DJBarker87/aspisZK/tree/v1) together with its Lean proofs, devnet and mainnet records, and documentation.

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation metadata is in [CITATION.cff](CITATION.cff), and the code is dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
