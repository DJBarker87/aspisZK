# Aspis V2

Aspis V2 verifies a 128-bit Circle STARK natively inside a Solana program and settles a private SOL or legacy SPL token payment in one transaction, with no Groth16 wrapper, no trusted setup, and no proof-of-work.

Aspis V2 is live on Solana devnet. All eight SOL and legacy SPL test payments (private transfers and public withdrawals, with zero and non-zero relayer fees) settled on devnet inside one transaction after proof staging with a peak of 1,263,744 compute units against the 1,300,000-compute-unit budget, and twelve on-chain attack attempts failed without altering any protected account. In Lean 4, I proved per-proof STARK soundness at about 133 bits without grinding, privacy at 130.24 bits, vault conservation, double-spend prevention, redirect resistance, and Faerie Gold salt uniqueness, and used Charon and Aeneas to connect the Rust verifier, pool, and prover to the mathematical model across 2,263 modules with zero `sorry`.

| | |
| :--- | :--- |
| **Live on Solana devnet** | Eight of eight SOL and legacy SPL transfers and withdrawals settled in one transaction; peak 1,263,744 CU against the 1,300,000-CU budget; twelve of twelve on-chain attack attempts rejected ([devnet record](docs/v2-128/DEVNET5.md)) |
| **Proof system** | Circle STARK over M31 (`p = 2^31 - 1`) with quintic field `F` and decic challenge field `G`, 21 queries over `2^21` fibres, 65,372 bytes |
| **Proving time** | About 6.5 to 7.4 seconds single-threaded in Chromium WebAssembly (measured 6.64 to 7.44 seconds), 2.87 to 3.72 seconds multi-threaded with `SharedArrayBuffer` Web Workers (2.56 to 2.63 seconds at 8 threads on the fixed-seed benchmark), and 5.18 to 5.85 seconds in the native Rust CLI wallet |
| **Soundness** | Per-proof STARK bound `Q · 2^-133.6 + k · 2^-133.5` per submission in the random-oracle model without proof-of-work (about 133 bits per proof), with BCH+25 Theorem 4.6 proved in Lean 4 from ArkLib ([soundness exposition](docs/v2-128/SOUNDNESS-V2.md)) |
| **Hash primitives** | Width-24 Poseidon2 over M31 (8 full rounds, 22 partial rounds, rate 14, capacity 10) and SHA-256, both at their standard 128-bit levels; no Groth16 wrapper and no setup ceremony |
| **Privacy** | Statistical distance below `2^-130.24` (about 130 bits) between the seeded prover and a public-input simulator, proved in Lean 4 with zero empty-slot refusal probability |
| **Formal verification** | 2,263 Lean 4 modules replayed cleanly with zero `sorry` and 322 active headline theorems passing `#print axioms` against the Charon and Aeneas translations of the Rust verifier, pool, and prover ([coverage table](docs/v2-128/COVERAGE-V2.md)) |
| **Wallets and notes** | Browser WebAssembly wallet ([`v2-browser-wallet/`](v2-browser-wallet/)), native Rust CLI wallet (`wallet_v2`), companion services ([`v2-wallet-service/`](v2-wallet-service/)), and recipient note encryption with X-Wing (X25519 paired with post-quantum ML-KEM-768) |
| **Documentation** | [Fifteen-minute reviewer guide](docs/v2-128/REVIEWERS-V2.md), [soundness exposition](docs/v2-128/SOUNDNESS-V2.md), [formal coverage table](docs/v2-128/COVERAGE-V2.md), and [trust boundary](docs/v2-128/TRUST-V2.md) |

## Live on Solana devnet

All four Aspis V2 programs run on Solana devnet (`solana-core 4.5.0`). For each of the eight payments in the test matrix (native SOL and legacy SPL tokens, private transfers and public withdrawals, with relayer fee 0 and relayer fee 37), the prover generated a fresh 65,372-byte proof, the uploader staged the proof bytes and an 848-byte candidate afterstate into a temporary account, and one transaction executed verification and pool settlement atomically under a 1,299,999-compute-unit limit. Peak devnet consumption reached 1,263,744 compute units on the fee-37 SPL withdrawal, 36,256 compute units below the 1,300,000-compute-unit budget and inside Solana's 1,400,000-compute-unit transaction cap. Twelve attack attempts submitted on-chain with preflight disabled (eight nullifier replays across all eight settled payments, two wrong withdrawal destinations, and two altered proofs) failed on-chain and left every protected account byte for byte unchanged.

| Program | Devnet address | Binary size |
| :--- | :--- | ---: |
| Verifier | [`GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp`](https://explorer.solana.com/address/GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp?cluster=devnet) | 1,761,064 bytes |
| Pool | [`E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e`](https://explorer.solana.com/address/E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e?cluster=devnet) | 505,272 bytes |
| Registry | [`9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP`](https://explorer.solana.com/address/9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP?cluster=devnet) | 182,736 bytes |
| Upload | [`DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y`](https://explorer.solana.com/address/DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y?cluster=devnet) | 22,152 bytes |

For example, the peak fee-37 SPL withdrawal settled at 1,263,744 compute units ([`563ssHMxc6xg9BPyJfHh8DLGygKSHkGfZoN6zbbgab8JPYBpPx1mVx5WEwZzaM9mt927u4vRzGS84dRYhXNPgkDt`](https://explorer.solana.com/tx/563ssHMxc6xg9BPyJfHh8DLGygKSHkGfZoN6zbbgab8JPYBpPx1mVx5WEwZzaM9mt927u4vRzGS84dRYhXNPgkDt?cluster=devnet)) and the fee-37 SOL private transfer settled at 1,239,565 compute units ([`Ve9Mds5ErHkvYS2gETnkwmKjHXy7mh6d4qbxf7WXtKn7WkNSdjS7jMZTdqh24AAr5onzD1TZmESkveNTF4YURU1`](https://explorer.solana.com/tx/Ve9Mds5ErHkvYS2gETnkwmKjHXy7mh6d4qbxf7WXtKn7WkNSdjS7jMZTdqh24AAr5onzD1TZmESkveNTF4YURU1?cluster=devnet)). Both pools, both frozen Registry accounts, both vaults, and all eight spent nullifier markers remain on devnet for inspection, while the four programs retain an upgrade authority during devnet testing ([devnet deployment record](docs/v2-128/DEVNET5.md)).

The deployed pool, registry, and upload binaries match their pinned source builds byte for byte. The deployed 1,761,064-byte verifier binary matches the canonical pinned build in every byte except 128 bytes in `.rodata` (file offsets `[0xf0, 0x170)`), where four 32-byte static slots store the devnet pool and registry program IDs; zero bytes differ in `.text` or anywhere else in the ELF. Because Charon translates the four program-ID accessors as opaque functions, the Lean 4 proofs over the translated verifier apply identically to the devnet verifier ([program-ID binding record](docs/v2-128/IDBIND.md)). Run [`docs/v2-128/devnet5/check_id_binding.sh`](docs/v2-128/devnet5/check_id_binding.sh) to dump the live devnet verifier, rebuild the canonical binary from source, verify that only the four 32-byte constants differ, and confirm a bit-identical rebuild with the devnet addresses.

## Security and formal verification

Aspis V2 targets 128-bit classical security without proof-of-work, with per-proof STARK soundness above 133 bits, privacy above 130 bits, and both underlying hash primitives instantiated at their standard 128-bit levels.

### Soundness

In the exact-field random-oracle model without proof-of-work, for an attacker making `Q` SHA-256 queries and submitting `k` proofs, the per-proof STARK soundness error per submission is bounded by

    Q · 2^-133.6 + k · 2^-133.5

aside from SHA-256 collisions at the standard `2^128` birthday scale. A straight-line extractor reads the public statement, the proof, and the SHA-256 query log without rewinding and recovers a valid spend witness with an explicit polynomial arithmetic cost bound. At the 21-query fibre opening step, each fresh query hits a fixed bad fibre set with probability `C(25487, 21) / C(2^21, 21)` (below `2^-133.62`), and summing every round error across one submission gives a probability below `2^-133.54`, about 133 bits of soundness per proof. Every correlated-agreement step in the two-fold opening proof applies BCH+25 Theorem 4.6 over the decic challenge field `G`, proved in Lean 4 from ArkLib with no unproven coding-theory conjectures. Inside the payment statement and pool Merkle forest, Aspis V2 runs the standard 128-bit Plonky3 0.6.1 instance of Poseidon2 over M31 (width 24, 8 full rounds, 22 partial rounds, rate 14, capacity 10, and 10-limb 40-byte digests), and for the Fiat-Shamir transcript and three binary Merkle commitment trees Aspis V2 runs SHA-256 at the standard `2^128` collision level ([soundness exposition](docs/v2-128/SOUNDNESS-V2.md)).

### Privacy

Lean 4 proves a statistical distance bound below `2^-130.24` (about 130 bits, or `6.21 × 10^-40`) between the seeded prover's published transcripts and a simulator given only the public payment data. The prover masks all 30 committed columns with fresh field elements drawn from platform entropy, and four exact `GF(2^31 - 1)` right-inverse rank certificates in Lean verify full masking rank across the trace (`119`), helper (`209`), mask (`91`), and `D` (`319`) matrices. Each pair leaf in the pool tree stores an explicit second-slot occupancy bit in lane 22, so every canonical note commitment in `M31^10` is accepted with zero empty-slot refusal probability.

### Lean 4 proofs on the Rust implementation

I translated the pinned Rust verifier, pool, and prover into Lean 4 using Charon and Aeneas and replayed all 2,263 modules cleanly in a fresh object directory with zero `sorry`, zero `ofReduceBool`, and zero `trustCompiler`, with all 322 active headline theorems passing `#print axioms` ([formal coverage table](docs/v2-128/COVERAGE-V2.md), [trust boundary](docs/v2-128/TRUST-V2.md)).

For the verifier, Lean proves pointwise equivalence (`verify_iff_model_recorded_pure`) between the translated Rust verifier and the mathematical model on clean recorded traces, so the translated Rust verifier accepts if and only if the model accepts and the adaptive soundness bound applies directly to the translated Rust code. Lean instantiates the equivalence on the recorded 65,372-byte withdrawal, where both sides evaluate to true on the full recorded hash trace, and proves that flipping a byte in the first commitment root causes both the translated Rust verifier and the model to reject.

For the shielded pool, Lean proves across any finite sequence of initialisations, deposits, checkpoints, and spends on a native SOL or legacy SPL vault that final vault balance plus total withdrawals and fees equals initial balance plus funding and deposits, that any strict vault decrease requires an authorised spend accepted by the pinned verifier, and that no `(master, nullifier)` pair is accepted twice. Under pair-leaf collision and zero-preimage assumptions, Lean also proves UTXO note conservation and Faerie Gold salt uniqueness, where on-chain deterministic deposit salts and two parallel in-circuit Poseidon2 output squeezes prevent any sender from forcing a duplicate nullifier.

For the prover, Lean proves single-attempt refinement, byte-exact agreement between the model wire encoder and the recorded 65,372-byte withdrawal, and agreement between the translated Rust retry driver and the model stopping rule, with eight-attempt retry failure probability below `4.208 × 10^-9` under the unconditional four-minor rank certificates. In one composed theorem (`v2_composed_security_pin5`), Lean unifies extraction, double-spend prevention, vault and note conservation, custody, redirect resistance, and 130.24-bit privacy over a single shared experiment.

## How the verifier and wallets work

Most of the work in verifying a STARK is finite-field arithmetic, so Aspis V2 works over the Mersenne prime field M31 with `p = 2^31 - 1 = 2,147,483,647`. Every element of M31 fits in one 32-bit machine word, and because `2^31` leaves remainder `1` modulo `p`, a 62-bit product `h · 2^31 + l` is congruent to `h + l` modulo `p`, so the verifier reduces a product with a shift, an addition, and at most one subtraction of `p`. The multiplicative group of M31 has no large power-of-two subgroups, whereas the circle `x^2 + y^2 = 1` over M31 has `2^31` points. The prover evaluates 30 columns of trace length 1,024 over `2^23 = 8,388,608` circle points grouped into `2^21 = 2,097,152` four-point fibres at rate `2^-13`. The verifier draws semantic, copy-check, and three simultaneous out-of-domain challenges from the quintic extension `F = M[X]/(X^5 - X - 6)` of order `p^5 ≈ 2^155`, and then extends to the decic field `G = F[Y]/(Y^2 + 1)` of order `p^10 ≈ 2^310` for affine batching across all 30 columns and two four-to-one Circle STARK folds. Because `p ≡ 3 (mod 4)` and degree 5 is odd, `-1` is a non-square in `F`, so `Y^2 + 1` is irreducible over `F`. After folding, the verifier opens 21 distinct fibres out of `2^21` across three 21-level binary SHA-256 Merkle trees with 32-byte digests and 32-byte leaf salts.

A 65,372-byte proof exceeds Solana's single-transaction size limit, so a relayer uploads the proof together with an 848-byte candidate afterstate into a temporary staging account, and then one Solana transaction invokes the pool and verifier to check the proof and settle the spend atomically. Before squeezing any challenge, the verifier hashes all 2,037 bytes of the public payment statement and settlement envelope into the Fiat-Shamir transcript; the hash commits to the recipient, withdrawal destination, delivery address, amount, relayer fee, payout account, asset, and nullifier, so the spender's Solana address never appears on chain and no relayer can alter any payment field without breaking verification. For private transfers, the wallet encrypts the recipient's note with X-Wing (X25519 paired with post-quantum ML-KEM-768) and delivers the ciphertext inside the settling transaction.

The browser wallet ([`v2-browser-wallet/`](v2-browser-wallet/)) compiles the prover to WebAssembly with SIMD128 and computes a 65,372-byte proof in about 6.5 to 7.4 seconds single-threaded in Chromium (measured 6.64 to 7.44 seconds across full payments). Behind COOP and COEP headers, multi-threaded `SharedArrayBuffer` Web Workers cut proving time to 2.87 to 3.72 seconds across full end-to-end payments (and 2.56 to 2.63 seconds at 8 threads on the fixed-seed benchmark), produce byte-identical proofs across 1, 2, 4, and 8 threads, and fall back automatically to single-threaded execution on the same `.wasm` binary when `SharedArrayBuffer` is unavailable. The browser wallet encrypts local OPFS note caches without storing plaintext spending keys or salts, queries all eight pool lanes and nullifier markers in bulk so RPC observers see uniform reads, and completes fresh-device rescan in 1.33 seconds. The native Rust CLI wallet (`wallet_v2`) shares the same cryptographic and note-format modules, stores checksummed encrypted witness state and append-only nonces under POSIX file locks, and generates proofs natively in 5.18 to 5.85 seconds against signed LiteSVM (4.58 to 5.18 seconds in the devnet runner). The companion services ([`v2-wallet-service/`](v2-wallet-service/)) provide the spend relayer (`relayer_v2`), the sponsored legacy SPL deposit cosigner (`cosigner_v2`), and the periodic checkpoint keeper (`keeper_v2`).

## Reproduce and review

To verify the repository offline on macOS or Linux with stable Rust and Python 3.10 or newer (no Lean installation and no network access, about 34 seconds on a cold build), run

```sh
bash docs/v2-128/review-v2.sh
```

The reviewer script runs the integrity pin gates, checks the archived signed LiteSVM receipts against the 1,299,999-compute-unit budget (including the 1,274,148-compute-unit measured worst-case probe), compiles a standalone zero-dependency native verifier directly from the workspace crates, verifies both recorded 65,372-byte linked-chain proofs (about 0.6 milliseconds host median), and rejects 80 statement and proof mutations. Passing `--sources` also checks the Lean source hashes, headline import graphs, and committed `#print axioms` records offline.

To check the live devnet verifier binary against a clean source rebuild, run

```sh
bash docs/v2-128/devnet5/check_id_binding.sh
```

For documentation, start with the [fifteen-minute reviewer guide](docs/v2-128/REVIEWERS-V2.md), the [soundness exposition](docs/v2-128/SOUNDNESS-V2.md), the [formal coverage table](docs/v2-128/COVERAGE-V2.md), the [trust boundary](docs/v2-128/TRUST-V2.md), the [devnet deployment record](docs/v2-128/DEVNET5.md), and the [program-ID binding record](docs/v2-128/IDBIND.md). Earlier designs and papers are archived under [`history/`](history/).

## What is in progress

Inside the formal proof suite, I am finishing the final client-code privacy link between the browser prover's Rust execution and the 130.24-bit model privacy law inside the shared experiment, and completing the audit of the composed end-to-end security theorem and the concrete withdrawal-witness premises. An independent security audit and freezing the four program upgrade authorities come before mainnet use.

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
