# Aspis V2 (`V2-PIN-5`)

The `docs/v2-128` directory holds the reproducible source overlays, Lean 4 formal proofs, browser wallet, relayer, and signed LiteSVM evidence for Aspis V2, an experimental 128-bit Circle STARK payment verifier and shielded pool for SOL and legacy SPL tokens on Solana. The current frozen artefact pin is [`V2-PIN-5`](V2-PIN-5.md), reconstructed deterministically from base Git commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`.

Verification and pool settlement execute in one atomic Solana transaction after staging a 65,372-byte proof; the measured worst case uses 1,274,148 compute units (25,851 compute units below 1,299,999 compute units, with an estimated analytical ceiling of 1,280,171 compute units).

## Security

Aspis V2 is a 128-bit protocol in the standard cryptographic sense, with both the per-proof STARK soundness error and every underlying hash primitive at or above the 128-bit level without proof-of-work.

- **Soundness.** In the exact-field random-oracle model ([`PROOF128.md`](PROOF128.md)), for `Q` SHA-256 queries and `k` proof submissions, the per-proof STARK soundness bound is `Q · 2^-133.6 + k · 2^-133.5` per submission (each fresh query hits a fixed bad fibre set with probability below `2^-133.62`, and summing every round error for one submission gives a probability below `2^-133.54`, about 133 bits per proof). Every correlated-agreement step in the two-fold opening proof uses BCH+25 Theorem 4.6, proved in Lean 4 over the decic challenge field `G` from ArkLib ([`BCHLINK.md`](BCHLINK.md)). Inside the payment statement, Aspis V2 runs the standard 128-bit instance of Plonky3 0.6.1 Poseidon2 over M31 (width 24, 8 full rounds, 22 partial rounds, rate 14, capacity 10, 10-limb 40-byte digests). The Fiat-Shamir transcript and binary Merkle commitment trees use SHA-256 at the standard `2^128` collision level.
- **Privacy.** Lean 4 proves a statistical distance bound below `2^-130.24` (130.24 bits, or `6.21 × 10^-40`) between the real seeded prover and a simulator given only public payment data ([`MULTIRHO.md`](MULTIRHO.md), [`V2-PIN-5.md`](V2-PIN-5.md)). Four exact `GF(2^31 - 1)` right-inverse rank certificates in Lean verify full masking rank across the trace (`119`), helper (`209`), mask (`91`), and `D` (`319`) matrices ([`PORT5B.md`](PORT5B.md)). Under `V2-PIN-5` Option B3 (domain-separated pair-leaf compression with an explicit second-slot occupancy bit in lane 22), every canonical commitment in `M31^10` is accepted with zero refusal probability (`δ = 0`, [`SENTINEL.md`](SENTINEL.md)).

## Current pin (`V2-PIN-5`) and measured performance

All `V2-PIN-5` SBF v3 ELFs rebuild byte-identically from a clean target directory, and all three Charon/Aeneas Lean `4.36.0-rc2` emissions compile with zero errors and zero `sorry`, `axiom`, or `opaque` declarations ([`V2-PIN-5.md`](V2-PIN-5.md)).

| Quantity | Value | Kind | Source |
| :--- | :--- | :--- | :--- |
| Fields and domain | `M31` (`p = 2^31 - 1`), `F = M[X]/(X^5 - X - 6)`, `G = F[Y]/(Y^2 + 1)`, `2^21` fibres (`2^23` points), 21 queries, 30 columns | Proved | [V2-RECORD.md](V2-RECORD.md), [PROOF128.md](PROOF128.md) |
| Proof size | 65,372 bytes (fixed layout; 66,220 bytes staged with 848-byte candidate afterstate) | Proved | [V2-PIN-5.md](V2-PIN-5.md) |
| Worst-case `ASQ2` CU | 1,274,148 CU (`[347, 347, 307]` siblings, 1,061 parents, fee-37 SPL withdrawal, root-page rollover, prefunded marker) | Measured | [V2-PIN-5.md](V2-PIN-5.md) |
| Analytical `ASQ2` CU ceiling | 1,280,171 CU (conservative odd-sibling, sort, and query-scan allowances) | Estimated | [V2-PIN-5.md](V2-PIN-5.md) |
| Eight-payment lifecycle matrix peak | 1,262,606 CU (`SPL-withdrawal-fee37`; standalone matrix 1,265,331 CU) | Measured | [V2-PIN-5.md](V2-PIN-5.md), [FUNDS10.md](FUNDS10.md) |
| Linked two-spend chain | 1,252,748 CU (transfer, `occ = 0`) then 1,264,808 CU (withdrawal from slot 1, `occ = 1`) | Measured | [V2-PIN-5.md](V2-PIN-5.md), [B3REPLAY.md](B3REPLAY.md) |
| Proving time (`V2-PIN-5`) | 6.75 to 8.34 s single-threaded in headless Chrome WASM; 4.96 to 5.06 s native | Measured | [V2-PIN-5.md](V2-PIN-5.md), [V2-PIN-5-CANDIDATE.md](V2-PIN-5-CANDIDATE.md) |
| Pinned SBF v3 ELFs | Verifier `72256713` (1,761,064 B), Pool `48502802` (505,272 B) | Measured | [V2-PIN-5.md](V2-PIN-5.md) |
| Pinned Aeneas `Funs.lean` hashes | Verifier `323ccaad`, Prover `6dd16b61`, Pool `5b6689ea` | Measured | [V2-PIN-5.md](V2-PIN-5.md) |
| Signed runtime and mutation suites | 8/8 matrix, 61/61 record negatives, 188/188 PIN-5 checks, 70/70 mutants killed (3/3 forged proofs rejected), 672/672 native mutations rejected | Measured | [V2-PIN-5.md](V2-PIN-5.md), [PIN5-FIX.md](PIN5-FIX.md) |

## Formal proofs and wallet

- **Verifier Rust-to-model refinement and chain replay.** Lean proves forward soundness refinement, reverse completeness, pointwise verifier-iff-model equivalence, and the exact 1,369-call prefix SHA-256 bound for the translated Rust verifier ([`REFINE8.md`](REFINE8.md), [`REVERSE.md`](REVERSE.md), [`REFINE-PIN3B.md`](REFINE-PIN3B.md)). Under `V2-PIN-5`, the 228-module verifier refinement closure compiles directly against `AspisV2/Funs.lean` (`323ccaad`) inside one isolated 1,201-module build ([`PORT5B.md`](PORT5B.md)), and the Lean kernel unconditionally replays and accepts both real 65,372-byte `V2-PIN-5` linked chain proofs ([`B3REPLAY.md`](B3REPLAY.md)).
- **Pool funds conservation and double-spend prevention.** Using the pinned `V2-PIN-5` Pool (`5b6689ea`) and verifier (`323ccaad`) translations, Lean proves vault balance conservation, verifier-authorised payout necessity, and nullifier uniqueness across arbitrary finite sequences of `AS2I`, `AS2D`, `AS2C`, and `ASQ2` transactions for native SOL and legacy SPL pools ([`FUNDS9.md`](FUNDS9.md), [`FUNDS10.md`](FUNDS10.md)), together with Option B3 UTXO note conservation under witnessed-child `PairLeafCR` and `PairLeafZeroPreimage` assumptions ([`PORT5B.md`](PORT5B.md)).
- **Faerie Gold protection.** The pool derives each deposit salt on chain from `(lane_id, expected_leaf_index)`, and the circuit derives both spend output salts via two parallel domain-separated Poseidon2 squeezes (`0x4153_0007` and `0x4153_0008`, [`FAERIE-V2.md`](FAERIE-V2.md)). Lean proves on `V2-PIN-5` that repeated `(owner, salt)` pairs or duplicate nullifiers reduce to salt-family or nullifier collisions, and proves recipient-side salt privacy across chains of transfers spending change ([`FGRED.md`](FGRED.md), [`PORT5B.md`](PORT5B.md)).
- **Prover single-attempt refinement.** For `AspisV2Prover/Funs.lean` (`6dd16b61`), Lean proves a conditional single-attempt refinement (`prove_f5w24_attempt_refines_wire_of_valid`) covering rejection, transcript failure, and 65,372-byte proof layout, alongside the circle stereographic identities and the zero-sum and degree-27 invariants for valid traces ([`PROVER6.md`](PROVER6.md)).
- **Browser wallet, relayer, and cosigner.** Under [`wallet/`](wallet/) ([`WALLET.md`](WALLET.md), [`WALLET-PIN3.md`](WALLET-PIN3.md), [`V2-PIN-5.md`](V2-PIN-5.md)), the `V2-PIN-5` WebAssembly wallet, `relayer_v2`, and standalone `cosigner_v2` pass end-to-end Chrome WebAssembly, adversarial, and hardening suites against signed LiteSVM (peak 1,261,769 CU on SPL fee-37 withdrawal, zero secret leaks across 40 receipts, zero user public-key leaks across 176 relayer transactions, X-Wing post-quantum note encryption, encrypted OPFS storage, and bulk lane/marker RPC reads).

## Verification and reproduction

From the repository root, run the `V2-PIN-5` gate (38 checks):

```sh
bash docs/v2-128/pin_check5.sh .
```

To reconstruct the pinned `V2-PIN-5` Rust trees from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` into unused directories:

```sh
bash docs/v2-128/pin5/prepare_v2_pin5.sh <verifier-pool-dir>
bash docs/v2-128/pin5/prepare_v2_pin5_prover.sh <prover-dir>
bash docs/v2-128/wallet/prepare_v2_wallet.sh <wallet-dir>
```

## Open items

Formal work still open on `V2-PIN-5` is to port the pointwise verifier-equivalence modules (`fwd8`, `rev`, and `iff`) from `V2-PIN-3` onto `V2-PIN-5`, discharge the external-function contracts on the single-attempt prover theorem, and connect the prover's multi-attempt distribution to the 130.24-bit privacy model. Operational items before live use with real funds are a periodic checkpoint keeper for width-24 lanes, live Solana devnet testing once sBPF v3 and Transaction V1 are active, and an independent security audit. General trust assumptions shared across the formal proofs are recorded in [TRUST.md](../../TRUST.md).

## Design progression

Earlier exploratory overlays leading to `V2-PIN-5` remain archived in `docs/v2-128` for provenance: initial domain chunking and wide challenges ([CHUNKS.md](CHUNKS.md), [SEMANTIC.md](SEMANTIC.md), [WIDE-MASK.md](WIDE-MASK.md), [THETA.md](THETA.md), [COPY.md](COPY.md), [POINT.md](POINT.md), [OPENING2.md](OPENING2.md)), the native quintic width-24 architecture and hardening ([F5.md](F5.md), [HARDEN.md](HARDEN.md), [ARITY.md](ARITY.md)), byte-identical prover memory and browser speed optimisations ([RAM.md](RAM.md), [SPEED.md](SPEED.md)), the `2^21` design of record ([V2-RECORD.md](V2-RECORD.md)), and the Option B3 occupancy change ([SENTINEL.md](SENTINEL.md), [V2-PIN-5.md](V2-PIN-5.md)).
