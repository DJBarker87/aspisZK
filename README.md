# Aspis ZK

Aspis verifies a 55,815-byte, 22-query Circle STARK over M31 (`p = 2^31 − 1`) directly inside a Solana program and settles a private SOL or SPL token payment atomically in the same transaction, with no Groth16 wrapper and no trusted setup. On a [recorded devnet withdrawal](review/devnet.json#L44-L56) the on-chain verifier used 1,148,227 compute units and the whole transaction used 1,200,779 of Solana's 1,400,000 limit; an earlier version verified and settled a private spend [on Solana mainnet](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta) in 1,334,452 compute units. The browser prover computes a proof in about five and a half seconds in Chrome, and a relayer uploads the proof bytes to a temporary account beforehand so verification and settlement run together in a single transaction.

I proved the security of the system in Lean 4 across more than ten thousand modules, and used Charon and Aeneas to translate the Rust source of the on-chain verifier, the browser prover and the pool program into Lean so the theorems apply directly to the code. Without proof-of-work or coding-theory conjectures, Lean proves 100-bit knowledge soundness in the random-oracle model for the translated Rust verifier, honest-verifier zero-knowledge (simulating the masked algebraic part of every proof with zero error) and multi-payment privacy for the translated Rust prover, copied-proof resistance across the translated payment page and verifier, first-payment completeness, and vault custody and double-spend prevention on the translated pool program.

For an explanation of how the verifier and proofs work, together with a short film of a devnet run, see [aspis.djbmaths.uk](https://aspis.djbmaths.uk/).

| | |
| :--- | :--- |
| **On-chain verifier** | Direct Circle STARK verifier in a Solana program; 1,148,227 CU (1,200,779 CU including settlement, out of 1,400,000); [breakdown by operation](review/profile/README.md) |
| **Proof parameters** | M31 (`p = 2^31 − 1`), 22 queries, 55,815 bytes, ~5.5 s in Chrome; SHA-256 and Poseidon2, no Groth16 wrapper and no setup ceremony |
| **Soundness** | `(Q + k)/2^100 + 6(Q + 1111k)²/2^256` in the random-oracle model without proof-of-work, proved in Lean 4 on the translated Rust verifier ([exposition](docs/SOUNDNESS.md)) |
| **Zero-knowledge & privacy** | Masked algebraic part of every proof simulated with zero error; `(q + k + n + p)/2^100` across up to `2^20` payments, proved on the [translated browser Rust prover](proofs/privacy/real-prover/release/Rel2RelBrowser.lean#L185-L287) |
| **Copied proofs & completeness** | `(work + submissions + honest proofs)/2^100` plus public-data secret recovery on the [translated payment page and verifier](docs/COVERAGE.md#copied-proofs-and-running-time); fresh-wallet first-payment completeness (`≤ 33/10,000` retry exhaustion) |
| **Application & custody** | Shielded pool for SOL and SPL tokens, under 20 s end to end via relayer, notes encrypted with X-Wing (X25519 + post-quantum ML-KEM-768), vault accounting and no-double-spend proved on the translated pool Rust |
| **End-to-end soundness** | For native SOL and legacy SPL Token pools, Lean theorems covering the translated verifier, pool, browser prover and payment page: no double spend, conservation of funds and no payment without a valid witness, about 104 bits against an attacker alone and about 103 bits with up to 2^20 honest users in the same campaign ([summary](docs/end-to-end/README.md)) |
| **Documentation & proofs** | [Fifteen-minute reviewer guide](REVIEWERS.md) · [Theorems and hypotheses](docs/COVERAGE.md) · [Trust boundary](TRUST.md) · [Verifier paper (PDF)](docs/verifier.pdf) · [CU engineering history](docs/ENGINEERING.md) |

## Quick start

**Check the verifier and Lean sources locally.** With stable Rust and Python 3.10 or later, run `./review.sh` from the repository root to verify a transfer and a withdrawal against both the baseline and optimised verifiers, confirm that tampered statements and proof bytes are rejected, and check the recorded devnet logs. Run `./review.sh --sources` to verify all 10,335 selected Lean source hashes and their import graph without installing Lean. [`REVIEWERS.md`](REVIEWERS.md) traces the deployed devnet verifier to its Aeneas translation and Lean declarations, and [`review/README.md`](review/README.md) covers rebuilding the Lean objects and Solana binaries from source.

**Benchmark the prover.** To time three transfers and three withdrawals on a local machine:

```sh
cargo run --release -p aspis-r1-cost-probe --example mute_timing_quick --features prover,release-quick
```

**Try a live run on devnet.** The demo page at [aspis.djbmaths.uk/demo](https://aspis.djbmaths.uk/demo/) runs on Solana devnet and has so far been tested with the Solflare wallet; only sign the [key derivation message](docs/OVERVIEW.md#wallet-keys-and-recovery) on `aspis.djbmaths.uk`, because anyone holding that signature can derive the corresponding Aspis keys.

## Repository layout

- `programs/` and `crates/` hold the on-chain verifier and pool programs and the Rust crates for the Circle STARK prover, statement constraints, M31 extension-field arithmetic, wallet and relayer.
- `proofs/` and `build/` hold the Charon and Aeneas translations of the Rust source, the Lean 4 security and custody theorems, and the reproducible build scripts.
- `review/` holds the public test proofs, recorded devnet transaction, LiteSVM compute-unit profiler, and devnet authority check (`python3 review/authorities.py`).
- `demo-solflare-browser/` holds the WebAssembly browser prover and devnet page.
- `docs/` and `history/` hold the [verifier paper](docs/verifier.pdf), [compute-unit engineering history](docs/ENGINEERING.md), [soundness exposition](docs/SOUNDNESS.md), [theorem coverage table](docs/COVERAGE.md), [system overview](docs/OVERVIEW.md), [earlier papers](history/papers/) and the [July 2026 mainnet archive](history/v5-mainnet-release/).

## Status

On devnet, the verifier, registry and upload programs are deployed without an upgrade authority and rebuild byte for byte from this repository.

The end-to-end soundness theorems cover native SOL and legacy SPL Token pools (not Token-2022); end-to-end privacy is in progress. Still to do: finish some of the formal verification on the wallet. The [`v2128bit`](https://github.com/DJBarker87/aspisZK/tree/v2128bit) branch holds V2, a 128-bit-class verifier with 65 KB proofs that verifies and settles in one transaction.

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
