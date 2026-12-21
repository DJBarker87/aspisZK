# Aspis V2

Aspis V2 verifies a 128-bit Circle STARK directly in a Solana program, in one transaction, with no Groth16 wrapper and no trusted setup.

The verifying transaction settles a private payment from a shielded pool for SOL and legacy SPL tokens inside Solana's limit of 1.4 million compute units; the measured worst case uses 1,274,148 compute units. I use Lean 4 with Charon and Aeneas to prove soundness, privacy, custody, double-spend prevention, and Faerie Gold salt uniqueness, and to connect the protocol to the translated Rust verifier, pool, and prover, with no proof-of-work and no unproven coding-theory conjectures.

| | |
| :--- | :--- |
| **Proof system** | Circle STARK over M31 (`p = 2^31 - 1`) with quintic field `F` and decic challenge field `G`, 21 queries over `2^21` fibres, 65,372 bytes |
| **On-chain verification and settlement** | One atomic Solana transaction after proof staging; 1,274,148 compute units measured in the worst case and 1,262,606 compute units peak on the signed eight-payment matrix (1,280,171 compute units estimated analytical ceiling) |
| **Proving time** | 6.8 to 8.3 seconds single-threaded in headless Chrome WebAssembly, or 5.0 to 5.1 seconds native on `V2-PIN-5` |
| **Setup and hashes** | Transparent, with no setup ceremony and no Groth16 wrapper; SHA-256 at the `2^128` collision level and width-24 Poseidon2 (8 full rounds, 22 partial rounds) |
| **Soundness** | Per-proof STARK bound `Q · 2^-133.6 + k · 2^-133.5` per submission in the random-oracle model without proof-of-work, about 133 bits per proof, with BCH+25 Theorem 4.6 proved in Lean 4 from ArkLib |
| **Privacy** | Statistical distance below `2^-130.24` (130.24 bits) between the prover and a public-input simulator, proved in Lean 4 with zero empty-slot refusal probability |
| **Notes** | Encrypted to the recipient with X-Wing (X25519 paired with post-quantum ML-KEM-768) |
| **Current pin** | [`V2-PIN-5`](docs/v2-128/V2-PIN-5.md), checked by `bash docs/v2-128/pin_check5.sh .` |

## Security

Aspis V2 is a 128-bit protocol in the standard cryptographic sense, with both the per-proof STARK soundness error and every underlying hash primitive at or above the 128-bit level and no proof-of-work.

### Soundness

In the exact-field random-oracle model of [`PROOF128.md`](docs/v2-128/PROOF128.md), for an attacker making `Q` SHA-256 queries and submitting `k` proofs, the STARK soundness error per submission is bounded by

    Q · 2^-133.6 + k · 2^-133.5

aside from the SHA-256 collision term at the standard `2^128` birthday level. Each fresh query hits a fixed bad fibre set with probability `C(25487, 21) / C(2^21, 21)`, below `2^-133.62`, and summing every round error across one submission gives a probability below `2^-133.54`, about 133 bits per proof. I proved BCH+25 Theorem 4.6 over the decic challenge field `G` in Lean 4 from ArkLib ([`BCHLINK.md`](docs/v2-128/BCHLINK.md)), and every correlated-agreement step in the two-fold opening proof applies BCH+25 Theorem 4.6 directly with no unproven coding-theory conjectures. Inside the payment statement, Aspis V2 runs the standard 128-bit instance of Plonky3 0.6.1 Poseidon2 over M31 (width 24, 8 full rounds, 22 partial rounds, rate 14, capacity 10, and 10-limb 40-byte digests). For the Fiat-Shamir transcript and the three binary Merkle commitment trees, Aspis V2 uses SHA-256 at the standard `2^128` collision level.

### Privacy

Lean 4 proves a statistical distance bound below `2^-130.24` (130.24 bits, or `6.21 × 10^-40`) between the seeded prover's published transcripts and a simulator given only the public payment data ([`MULTIRHO.md`](docs/v2-128/MULTIRHO.md), [`V2-PIN-5.md`](docs/v2-128/V2-PIN-5.md)). The prover masks all 30 committed columns with fresh field elements drawn from platform entropy, and four exact `GF(2^31 - 1)` right-inverse rank certificates in Lean verify full masking rank across the trace (`119`), helper (`209`), mask (`91`), and `D` (`319`) matrices ([the V2-PIN-5 Lean port](docs/v2-128/PORT5B.md)). Under `V2-PIN-5`, every canonical note commitment in `M31^10` is accepted with zero empty-slot refusal probability (`δ = 0`), and key-dependent wallet refusals do not occur ([the pair-leaf occupancy design](docs/v2-128/SENTINEL.md)).

## Verifying a 128-bit STARK in one Solana transaction

Most of the work in verifying a STARK is finite-field arithmetic, so Aspis V2 uses the Mersenne prime field M31 with `p = 2^31 - 1 = 2,147,483,647`. Every element of M31 fits in one 32-bit machine word. Because `2^31` leaves remainder `1` when divided by `p`, a 62-bit product `h · 2^31 + l` is congruent to `h + l` modulo `p`, so the verifier reduces a product with a shift, an addition, and at most one subtraction of `p`. A STARK also needs evaluation domains whose sizes are large powers of two. The nonzero elements of M31 have no large power-of-two subgroups, whereas the circle `x^2 + y^2 = 1` over M31 has `2^31` points. Aspis V2 evaluates 30 columns of trace length 1,024 over `2^23 = 8,388,608` circle points grouped into `2^21 = 2,097,152` four-point fibres at rate `2^-13`.

The verifier draws semantic, copy-check, and out-of-domain challenges from the quintic extension `F = M[X]/(X^5 - X - 6)` of order `p^5 ≈ 2^155` and samples three simultaneous out-of-domain points in `C(F) \ C(M)`. For affine batching across all 30 columns and the two Circle STARK folds, the verifier extends to the decic field `G = F[Y]/(Y^2 + 1)` of order `p^10 ≈ 2^310`. Because `p ≡ 3 (mod 4)` and degree 5 is odd, `-1` is a non-square in `F`, so `Y^2 + 1` is irreducible over `F`. After folding, the verifier opens 21 distinct fibres out of `2^21` in three 21-level binary SHA-256 Merkle trees with 32-byte digests and 32-byte leaf salts.

A 65,372-byte proof exceeds the size of one Solana transaction, so a relayer uploads the proof together with an 848-byte candidate afterstate into a temporary staging account, and then one Solana transaction invokes the pool and the verifier to check the proof and settle the payment atomically. On the pinned `V2-PIN-5` SBF v3 binaries (`aspis_r1_cost_probe_program.so` at 1,761,064 bytes and `aspis_pool.so` at 505,272 bytes), signed LiteSVM runs with signature verification enabled peak at 1,262,606 compute units across the eight-payment genesis lifecycle matrix (SOL and legacy SPL, transfers and withdrawals, fees 0 and 37) and reach 1,274,148 compute units in the measured worst case combining maximum binary multiproof siblings (`[347, 347, 307]`, 1,061 parents), a fee-37 SPL withdrawal, a root-history page rollover, and a prefunded nullifier marker account ([`V2-PIN-5.md`](docs/v2-128/V2-PIN-5.md)). Adding conservative analytical allowances for remaining odd-sibling copies, Shell-sort moves, and query-scan blocks gives an estimated worst-case ceiling of 1,280,171 compute units, with 19,828 compute units of headroom below 1,299,999 compute units.

## The shielded pool and Faerie Gold protection

The shielded pool holds SOL or legacy SPL tokens across eight 20-level Merkle lanes of pair leaves. On deposit, the pool derives a deterministic salt from the chosen lane and next leaf index, hashes the note (owner public key, amount, asset, and derived salt) with width-24 Poseidon2 to produce a 10-limb commitment, and appends a domain-separated pair leaf (`0x4153_1006`) with an explicit second-slot occupancy bit in lane 22 to the lane tree ([the Faerie Gold specification](docs/v2-128/FAERIE-V2.md), [the pair-leaf occupancy design](docs/v2-128/SENTINEL.md)).

To spend a note, the browser wallet generates a Circle STARK proof that hides the note while establishing that the input commitment belongs to a checkpointed pool root, that the spender holds the note's secret key, that the input value equals the payment amount plus the relayer fee plus the change amount, and that the public nullifier equals the Poseidon2 hash of the secret key and input salt. The pool records each spent nullifier in a marker account and rejects any spend whose nullifier is already recorded.

Both spend output salts (change salt and transfer recipient salt) come from two parallel domain-separated Poseidon2 squeezes (`0x4153_0007` and `0x4153_0008`) computed inside the circuit from the spent note's private nullifier state ([the Faerie Gold specification](docs/v2-128/FAERIE-V2.md)). Neither output salt reveals the other, and no sender can choose a colliding salt to mount a Faerie Gold duplicate-nullifier attack.

A relayer uploads the proof, submits the settling transaction, pays Solana network fees, and receives a fee bound inside the Fiat-Shamir transcript, so the spender's Solana address never appears on chain and no relayer can alter the recipient, amount, or fee without breaking verification. For private transfers, the wallet encrypts the recipient's note with X-Wing (X25519 paired with post-quantum ML-KEM-768) and delivers the encrypted note inside the settling transaction.

## What is proved and built

I used Charon and Aeneas to translate the Rust verifier, pool, and prover into Lean 4 (`4.36.0-rc2`, zero `sorry` across all three pinned `V2-PIN-5` emissions).

### Verifier Rust equals model

Lean proves forward soundness refinement, reverse completeness, pointwise verifier-iff-model acceptance equivalence, and the exact 1,369-call prefix SHA-256 bound for the translated Rust verifier ([forward refinement](docs/v2-128/REFINE8.md), [reverse completeness](docs/v2-128/REVERSE.md), [pointwise equivalence](docs/v2-128/REFINE-PIN3B.md)). Under `V2-PIN-5`, the 228-module verifier refinement closure and pool CPI link compile directly against the pinned verifier translation (`AspisV2/Funs.lean`, SHA-256 prefix `323ccaad`) inside one isolated 1,201-module build with zero pin mixing ([the V2-PIN-5 Lean port](docs/v2-128/PORT5B.md), [the pinned pool proofs](docs/v2-128/FUNDS10.md)), and the Lean kernel unconditionally replays and accepts both real 65,372-byte `V2-PIN-5` linked chain proofs ([the unconditional chain replay](docs/v2-128/B3REPLAY.md)).

### Funds conservation and double-spend prevention on the pinned pool

Using the pinned `V2-PIN-5` translations of the pool (`AspisV2Pool/Funs.lean`, `5b6689ea`) and verifier (`AspisV2/Funs.lean`, `323ccaad`), Lean proves across any finite sequence of initialisations, deposits, checkpoints, and spends for a native SOL or legacy SPL vault that the final vault balance plus total withdrawals and fees equals the initial balance plus initialisation funding and deposits, that any strict decrease in the vault requires an authorised spend accepted by the pinned verifier, and that no `(master, nullifier)` pair is accepted twice ([pool custody](docs/v2-128/FUNDS9.md), [the pinned pool proofs](docs/v2-128/FUNDS10.md)). Under Option B3 explicit pair-leaf occupancy, Lean also proves UTXO note conservation under witnessed-child pair-leaf collision and zero-preimage assumptions ([the V2-PIN-5 Lean port](docs/v2-128/PORT5B.md)).

### Faerie Gold

On `V2-PIN-5`, Lean proves that any repeated `(owner, salt)` pair or duplicate nullifier across deposits and spends in a valid ledger reduces to a collision in the Poseidon2 salt family or nullifier hash, and proves recipient-side salt privacy across chains of transfers spending change ([the salt-uniqueness proof](docs/v2-128/FGRED.md), [the V2-PIN-5 Lean port](docs/v2-128/PORT5B.md)).

### Prover single-attempt refinement

For the pinned `V2-PIN-5` prover translation (`AspisV2Prover/Funs.lean`, `6dd16b61`), Lean proves a conditional single-attempt refinement covering rejection, transcript failure, and success with a 65,372-byte proof layout, together with the circle stereographic identities and the zero-sum and degree-27 invariants for valid traces ([the single-attempt prover proof](docs/v2-128/PROVER6.md)). An independent Python check on the `V2-PIN-5` transfer proof reproduces all 190 transcript queries, 256 authenticated paths per tree, 210 openings, 33,792 Boolean residuals, and the 900-byte certificate and geometry suffix byte for byte.

### Browser wallet, relayer, and runtime tests

The `V2-PIN-5` browser wallet (`v2_browser_wallet_bg.wasm`), spend relayer (`relayer_v2`), and standalone SPL deposit cosigner (`cosigner_v2`) live under [`docs/v2-128/wallet/`](docs/v2-128/wallet/) ([the browser wallet](docs/v2-128/WALLET.md), [`V2-PIN-5.md`](docs/v2-128/V2-PIN-5.md)). The wallet computes proofs in headless Chrome WebAssembly in 6.8 to 8.3 seconds single-threaded, encrypts local OPFS note caches without storing plaintext spending keys or salts, queries all eight lanes and nullifier markers in bulk so RPC observers see uniform reads, and executes linked SOL and legacy SPL deposits, transfers, and withdrawals in LiteSVM peaking at 1,261,769 compute units with zero secret leaks across 40 audited receipts and zero user public-key leaks across 176 relayer transactions. Across the `V2-PIN-5` runtime suites, all 8 signed lifecycle payments, 61 record negative and rollover checks, and 188 PIN-5 checks pass; the verifier and test suites kill all 70 single-check mutants (rejecting 3 forged Circle STARK proofs on the unmutated verifier) and reject all 672 native proof mutations ([`V2-PIN-5.md`](docs/v2-128/V2-PIN-5.md), [the PIN-5 verification record](docs/v2-128/PIN5-FIX.md)).

## What is left

I still need to port the remaining pointwise verifier-equivalence modules from `V2-PIN-3` onto `V2-PIN-5`, discharge the external-function contracts on the single-attempt prover theorem, and connect the prover's multi-attempt distribution directly to the 130.24-bit privacy model. Before live deployment with real funds, Aspis V2 also needs a periodic checkpoint keeper for width-24 lanes, a devnet deployment, and an independent security audit. General trust assumptions are recorded in [TRUST.md](TRUST.md).

## Where to look

To verify every `V2-PIN-5` manifest, binary hash, translation hash, rank certificate, and evidence gate locally, run

```sh
bash docs/v2-128/pin_check5.sh .
```

The `V2-PIN-5` verifier and pool tree reconstructs deterministically from base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` through `bash docs/v2-128/pin5/prepare_v2_pin5.sh <output-dir>`, and the prover tree reconstructs through `bash docs/v2-128/pin5/prepare_v2_pin5_prover.sh <output-dir>`. The V2 directory index is in [`docs/v2-128/README.md`](docs/v2-128/README.md), and the full artefact pin is in [`docs/v2-128/V2-PIN-5.md`](docs/v2-128/V2-PIN-5.md). Earlier designs and papers are archived under [`history/`](history/).

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
