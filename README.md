# Aspis V2

Aspis V2 verifies a 128-bit Circle STARK directly in a Solana program, in one transaction, with no Groth16 wrapper, no trusted setup, and no grinding.

All four programs are live on Solana devnet today and settle private SOL and legacy SPL token payments inside Solana's limit of 1.4 million compute units, with all eight payment types settling at a measured devnet peak of 1,263,744 compute units and all twelve submitted attack transactions rejected on chain. I use Lean 4 with Charon and Aeneas to prove soundness, custody, double-spend prevention, redirect resistance, and Faerie Gold salt uniqueness directly on the translated Rust verifier and pool, and to connect the privacy proof to the translated Rust prover and wallet, with no unproven coding-theory conjectures.

| | |
| :--- | :--- |
| **Proof system** | Circle STARK over M31 (`p = 2^31 - 1`) with quintic field `F` and decic challenge field `G`, 21 queries over `2^21` fibres, 65,372 bytes |
| **Live on Solana devnet** | One atomic Transaction V1 settlement after proof staging; 8/8 SOL and legacy SPL payments settled (peak 1,263,744 CU on [fee-37 SPL withdrawal](https://explorer.solana.com/tx/563ssHMxc6xg9BPyJfHh8DLGygKSHkGfZoN6zbbgab8JPYBpPx1mVx5WEwZzaM9mt927u4vRzGS84dRYhXNPgkDt?cluster=devnet)); 12/12 attacks rejected on chain; 1,274,148 CU measured worst case in signed LiteSVM |
| **Proving time** | About 6.6 to 7.4 seconds single-threaded in Chrome WebAssembly (2.6 to 3.1 seconds at 8 threads with `SharedArrayBuffer`) and 4.8 to 5.4 seconds native |
| **Setup and hashes** | Transparent, with no setup ceremony, no Groth16 wrapper, and no grinding; SHA-256 at the standard 128-bit collision level and width-24 Poseidon2 over M31 (8 full rounds, 22 partial rounds, rate 14, capacity 10, 40-byte digests) |
| **Soundness** | About 133 bits per proof (`Q · 2^-133.6 + k · 2^-133.5` per submission in the random-oracle model without grinding), proved in Lean 4 on the translated Rust verifier and pool for both native SOL and legacy SPL pools from real pool initialisation |
| **Privacy** | 130.24 bits (statistical distance below `2^-130.24`, zero empty-slot refusal probability), with prover arithmetic proved to agree with the model at zero discrepancy probability and all thirteen value-only Rust standard-library facts proved in Lean 4 |
| **Notes** | Encrypted to the recipient with X-Wing (X25519 paired with post-quantum ML-KEM-768) |
| **Documentation** | [Fifteen-minute reviewer guide](docs/v2-128/REVIEWERS-V2.md), [reproducing the checks](docs/v2-128/REVIEW-V2.md), [soundness exposition](docs/v2-128/SOUNDNESS-V2.md), [formal coverage table](docs/v2-128/COVERAGE-V2.md), and [trust boundary](docs/v2-128/TRUST-V2.md) |

## Live on Solana devnet

All four sBPF v3 programs are deployed on Solana devnet (`solana-core 4.5.0`) as upgradeable Loader V3 programs with frozen Registry V1 bindings for both a native SOL pool and a legacy SPL token pool. Across all eight combinations of asset (SOL and legacy SPL), payment kind (private transfer and withdrawal), and relayer fee (`0` and `37`), each payment verified a 65,372-byte Circle STARK proof and updated the pool state inside one atomic Transaction V1 transaction below 1,300,000 compute units; the peak transaction was the fee-37 SPL withdrawal at 1,263,744 compute units (`36,256` compute units below `1,300,000`). All twelve attack transactions submitted directly to devnet without preflight (eight replays, two wrong-destination withdrawals, and two altered proofs) failed on chain and left every protected account byte-for-byte unchanged, and every lamport across deployment, testing, and rent recovery reconciled with zero unexplained lamports.

| Program | Devnet address | Bytes |
| :--- | :--- | ---: |
| Verifier (`aspis_r1_cost_probe_program`) | [`GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp`](https://explorer.solana.com/address/GqLmXAwZ8zkGCYdp1uWcoqwzphaZQnYQC9Rc7qLPtSfp?cluster=devnet) | 1,761,064 |
| Shielded pool (`aspis_pool`) | [`E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e`](https://explorer.solana.com/address/E8BrFNn5eYHaBY7z78u8MBpS7ow3XKtQ3jkSu5AzEC2e?cluster=devnet) | 505,272 |
| Verifier registry (`aspis_registry`) | [`9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP`](https://explorer.solana.com/address/9YrmdX14pTYVCmdTbnFEF9bSpABYod2JNZ1Zo3RcijyP?cluster=devnet) | 182,736 |
| Proof staging (`aspis_upload`) | [`DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y`](https://explorer.solana.com/address/DvVHkSfvYg8URQGEF8mhowRU22DVQNgJbD7LtCbQXC9y?cluster=devnet) | 22,152 |

Representative devnet transactions include the peak fee-37 SPL withdrawal at 1,263,744 compute units ([`563ssHM…hXNPgkDt`](https://explorer.solana.com/tx/563ssHMxc6xg9BPyJfHh8DLGygKSHkGfZoN6zbbgab8JPYBpPx1mVx5WEwZzaM9mt927u4vRzGS84dRYhXNPgkDt?cluster=devnet)), the fee-37 SOL withdrawal at 1,237,236 compute units ([`B1Sw6rg…wVVpZii`](https://explorer.solana.com/tx/B1Sw6rg7CDwb3dmVrjfhzoQXHhLxoRQiyMeCcusUfcD2VvDih2TgioJJCnCCVsdXYsqZgSBGm5Gj27iPwVVpZii?cluster=devnet)), the fee-37 SPL private transfer at 1,251,278 compute units ([`5a8aEvo…Mpj6oCPrc`](https://explorer.solana.com/tx/5a8aEvosHPFphJ2QeQw4uLNHZsh4ZwnjJn3BsBCHiQEc7WhMCRnTWPsGK1hLaB4YNfgW1HevX29i6bcMpj6oCPrc?cluster=devnet)), and a rejected altered-proof SPL withdrawal ([`3wXarUA…jBnLnrB`](https://explorer.solana.com/tx/3wXarUA9usTqwjn5o58xqYeNLimaWRkG5s7ExeTtwKaPEac4bFbn6Raw16JgVbLN9gunXYcuzamRENyydjBnLnrB?cluster=devnet)). Rebuilding the verifier from the pinned workspace and comparing every byte against the dumped devnet binary shows that the two binaries differ in exactly 128 bytes inside `.rodata` (the four 32-byte slots storing the deployed Pool and Registry addresses), with zero bytes differing in `.text` or anywhere else in the executable.

## Security

Aspis V2 is a 128-bit protocol in the standard cryptographic sense, with both the per-proof STARK soundness error and every underlying hash primitive at or above the 128-bit level and no grinding.

### Soundness

In the random-oracle model without grinding, for an attacker making `Q` SHA-256 queries and submitting `k` proofs, the per-proof STARK soundness error per submission is bounded by

    Q · 2^-133.6 + k · 2^-133.5

aside from SHA-256 collisions at the standard 128-bit birthday level. Each fresh query hits a fixed bad fibre set with probability `C(25487, 21) / C(2^21, 21)`, below `2^-133.62`, and summing every round error across one submission gives a probability below `2^-133.54`, about 133 bits per proof. I proved BCH+25 Theorem 4.6 over the decic challenge field `G` in Lean 4 from ArkLib, so every correlated-agreement step in the two-fold opening proof applies a machine-checked proximity theorem with no unproven coding-theory conjectures. Inside the payment statement, Aspis V2 runs the standard 128-bit instance of Plonky3 0.6.1 Poseidon2 over M31 (width 24, 8 full rounds, 22 partial rounds, rate 14, capacity 10, and 10-limb 40-byte digests). For the Fiat-Shamir transcript and the three binary Merkle commitment trees, Aspis V2 uses SHA-256 at the standard 128-bit collision level.

End-to-end soundness is proved in Lean 4 directly on the translated Rust verifier and pool programs for both native SOL and legacy SPL pools; each proof begins from a real pool initialisation executed through the translated pool code. The soundness theorems establish no double spend, no theft, and no created funds, both when an attacker acts alone and when honest users are present. Initial vault invariants, cross-transaction checkpoint authenticity, persistence of the eight Merkle lane accounts across interleaved transactions, SPL mint-decimals immutability, and verifier cross-program return-data attribution are all derived inside Lean. The soundness theorems depend only on adopted Solana and legacy SPL Token runtime facts, standard named cryptographic assumptions (SHA-256 as a random oracle and Poseidon2), the standard random-oracle modelling of the verifier's hash calls, and the explicit verifier allocation assumption. Independent audits accepted each step. For the mathematical derivation and theorem statements see [the soundness exposition](docs/v2-128/SOUNDNESS-V2.md) and [the formal coverage table](docs/v2-128/COVERAGE-V2.md).

### Privacy

Lean 4 proves a statistical distance bound below `2^-130.24` (130.24 bits, `620901 / 10^45 + 2^-211 < 2^-130`) between the seeded prover's published transcripts and a simulator given only the public payment data. The prover masks all 30 committed columns with fresh field elements drawn from platform entropy, and four exact `GF(2^31 - 1)` right-inverse rank certificates in Lean verify full masking rank across the trace (`119`), helper (`209`), mask (`91`), and `D` (`319`) matrices. Every canonical note commitment in `M31^10` is accepted with zero empty-slot refusal probability (`δ = 0`), so key-dependent wallet refusals do not occur.

In Lean 4, the translated Rust prover's arithmetic is proved to agree with the mathematical model exactly under the prover's actual field-expansion order, so the discrepancy probability is proved to be zero (`Pr(E) = 0`). All thirteen value-only Rust standard-library facts used by the privacy proof are proved unconditionally in Lean with zero external axioms, so only explicit heap-allocation premises remain for the honest device. The combined soundness-and-privacy theorem is stated for the real split browser-worker wallet translated to Lean; Lean equates lazy random-oracle execution with the adaptive oracle table and removes the abstract marginal coupling premise. An extended browser wrapper translation covers the outermost browser payment entry point and pairs with W3C Subresource Integrity enforcement on every WebAssembly load.

## Verifying a 128-bit STARK in one Solana transaction

Most of the work in verifying a STARK is finite-field arithmetic, so Aspis V2 uses the Mersenne prime field M31 with `p = 2^31 - 1 = 2,147,483,647`. Every element of M31 fits in one 32-bit machine word. Because `2^31` leaves remainder `1` when divided by `p`, a 62-bit product `h · 2^31 + l` is congruent to `h + l` modulo `p`, so the verifier reduces a product with a shift, an addition, and at most one subtraction of `p`. A STARK also needs evaluation domains whose sizes are large powers of two. The nonzero elements of M31 have no large power-of-two subgroups, whereas the circle `x^2 + y^2 = 1` over M31 has `2^31` points. Aspis V2 evaluates 30 columns of trace length 1,024 over `2^23 = 8,388,608` circle points grouped into `2^21 = 2,097,152` four-point fibres at rate `2^-13`.

The verifier draws semantic, copy-check, and out-of-domain challenges from the quintic extension `F = M[X]/(X^5 - X - 6)` of order `p^5 ≈ 2^155` and samples three simultaneous out-of-domain points in `C(F) \ C(M)`. For affine batching across all 30 columns and the two Circle STARK folds, the verifier extends to the decic field `G = F[Y]/(Y^2 + 1)` of order `p^10 ≈ 2^310`. Because `p ≡ 3 (mod 4)` and degree 5 is odd, `-1` is a non-square in `F`, so `Y^2 + 1` is irreducible over `F`. After folding, the verifier opens 21 distinct fibres out of `2^21` in three 21-level binary SHA-256 Merkle trees with 32-byte digests and 32-byte leaf salts.

A 65,372-byte proof exceeds the size of one Solana transaction, so a relayer uploads the proof together with an 848-byte candidate afterstate into a temporary staging account, and then one atomic Solana transaction invokes the pool and the verifier to check the proof and settle the payment. On Solana devnet, the eight-payment matrix peaked at 1,263,744 compute units. In signed LiteSVM runs with signature verification enabled, the eight-payment matrix peaked at 1,262,606 compute units and the measured worst case reached 1,274,148 compute units on a fee-37 SPL withdrawal that combined maximum binary multiproof siblings (`[347, 347, 307]`, 1,061 parents), a root-history page rollover, and a prefunded nullifier marker account. Adding conservative analytical allowances for remaining odd-sibling copies, Shell-sort moves, and query-scan blocks gives an estimated worst-case ceiling of 1,280,171 compute units, with 19,828 compute units of headroom below 1,299,999 compute units.

## The shielded pool and Faerie Gold protection

The shielded pool holds SOL or legacy SPL tokens across eight 20-level Merkle lanes of pair leaves. On deposit, the pool derives a deterministic salt from the chosen lane and next leaf index, hashes the note (owner public key, amount, asset, and derived salt) with width-24 Poseidon2 to produce a 10-limb commitment, and appends a domain-separated pair leaf (`0x4153_1006`) with an explicit second-slot occupancy bit in lane 22 to the lane tree.

To spend a note, the wallet generates a Circle STARK proof that hides the note while establishing that the input commitment belongs to a checkpointed pool root, that the spender holds the note's secret key, that the input value equals the payment amount plus the relayer fee plus the change amount, and that the public nullifier equals the Poseidon2 hash of the secret key and input salt. The pool records each spent nullifier in a marker account and rejects any spend whose nullifier is already recorded.

Both spend output salts (change salt and transfer recipient salt) come from two parallel domain-separated Poseidon2 squeezes (`0x4153_0007` and `0x4153_0008`) computed inside the circuit from the spent note's private nullifier state. Neither output salt reveals the other, and no sender can choose a colliding salt to mount a Faerie Gold duplicate-nullifier attack.

A relayer uploads the proof, submits the settling transaction, pays Solana network fees, and receives a fee bound inside the Fiat-Shamir transcript, so the spender's Solana address never appears on chain and no relayer can alter the recipient, amount, or fee without breaking verification. For private transfers, the wallet encrypts the recipient's note with X-Wing (X25519 paired with post-quantum ML-KEM-768) and delivers the encrypted note inside the settling transaction.

## Implementation and formal verification

Aspis V2 lives in one unified Rust workspace (`crates/aspis-core`, `crates/aspis-statement`, `crates/aspis-r1-cost-probe`, `programs/aspis-pool`, `programs/r1-cost-probe`, `v2-browser-wallet`, and `v2-wallet-service`). All four sBPF v3 program binaries and the Charon and Aeneas Lean 4 translations rebuild byte-identically from the workspace with zero `sorry`. Across the shared proof library, verifier, pool, prover, and wallet share one unified set of external definitions, so cross-crate external-agreement assumptions no longer exist.

The browser wallet executes SOL and legacy SPL deposits, private X-Wing transfers, and withdrawals end to end in Chrome WebAssembly and enforces W3C Subresource Integrity on every worker and page WebAssembly load. Single-threaded proving takes about 6.6 to 7.4 seconds in Chrome WebAssembly, and multi-threaded `SharedArrayBuffer` Web Workers cut proving to about 2.6 to 3.1 seconds at 8 threads while producing byte-identical 65,372-byte proofs across 1, 2, 4, and 8 threads and falling back automatically to single-threaded execution on the same `.wasm` binary. The browser wallet encrypts local OPFS note caches without storing plaintext spending keys or salts, reads all eight lanes and nullifier markers in bulk so RPC observers see uniform reads, and passes fresh-device rescan in 1.33 seconds with zero secret leaks across 40 audited receipts and zero user public-key leaks across 176 relayer transactions. The native Rust CLI wallet shares the browser wallet's cryptographic and note-format modules directly, stores checksummed encrypted witness state under POSIX file locks, and proves payments natively in 4.8 to 5.4 seconds.

The service binaries provide the spend relayer (`relayer_v2`, with crash recovery and a persistent hourly submission and spend rate limit), the standalone two-signer legacy SPL deposit cosigner (`cosigner_v2`), the periodic checkpoint keeper (`keeper_v2`), and a standalone finalised indexer. Release-mode fuzz harnesses with overflow checks executed 41,000,000 inputs across finite-field arithmetic, proof wire parsing, pool instructions, 888-byte return data, and explicit-occupancy pair leaves with zero crashes and zero integer overflows. Across the signed runtime suites, all 8 lifecycle payments, 61 record negative and rollover checks, and 188 protocol checks pass; the verifier and test suites kill all 70 single-check mutants (rejecting 3 forged Circle STARK proofs on the unmutated verifier) and reject all 672 native proof mutations.

Two formal links remain in progress: connecting a single honest proof attempt step by step to the model inside the combined real-wallet theorem, and finishing the fresh-wallet completeness bound. An independent external security audit also comes before mainnet use. Every cryptographic, runtime, allocation, and toolchain assumption used by the proofs is listed in [the trust boundary](docs/v2-128/TRUST-V2.md).

## Checking Aspis V2 locally

The public reviewer script runs locally on macOS and Linux with stable Rust and Python 3.10 or newer, with no Lean installation, no network access, and zero external Rust crates:

```sh
bash docs/v2-128/review-v2.sh
```

In about 35 seconds, the script runs both version gates, verifies the deployed-ELF match, checks the bundled Solana devnet receipt (all four deployed program IDs, 8/8 live settlements, 12/12 rejected attacks, and lamport reconciliation), checks 52 SHA-256 digests and all recorded LiteSVM receipts against the 1,299,999-compute-unit budget, compiles a standalone native verifier from the workspace crates, verifies both recorded 65,372-byte linked-chain proofs, and rejects 80 statement and proof mutations.

For documentation written for readers new to the codebase, start with the [fifteen-minute reviewer guide](docs/v2-128/REVIEWERS-V2.md), [reproducing the checks](docs/v2-128/REVIEW-V2.md), the [soundness exposition](docs/v2-128/SOUNDNESS-V2.md), the [formal coverage table](docs/v2-128/COVERAGE-V2.md), and the [trust boundary](docs/v2-128/TRUST-V2.md).

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
