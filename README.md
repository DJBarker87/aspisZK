# Aspis ZK

Aspis verifies a 55,815-byte, 22-query Circle STARK over the Mersenne prime field M31 (`p = 2^31 − 1`) natively inside a Solana program and settles a private SOL or SPL token payment atomically in the same transaction, with no Groth16 wrapper and no trusted setup. In a [recorded devnet withdrawal](review/devnet.json#L44-L56) the on-chain verifier consumed 1,148,227 compute units and the full transaction consumed 1,200,779 of Solana's 1,400,000 limit; an earlier version verified and settled a private spend [on Solana mainnet](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta) in 1,334,452 compute units. The browser prover computes a proof in about five and a half seconds in Chrome, and a relayer uploads the proof bytes to a temporary account beforehand so verification and settlement execute atomically in one transaction.

I proved the security of the system in Lean 4 across more than eleven thousand modules, and used Charon and Aeneas to translate the Rust source of the on-chain verifier, the on-chain pool program, the browser prover and the browser payment wrapper into Lean so the theorems apply directly to the Rust implementation. Without proof-of-work or coding-theory conjectures, Lean proves end-to-end soundness theorems A5 and B6 for native SOL and legacy SPL Token pools; A5 establishes 104.14 bits of classical attack-work security against an unaided attacker, and B6 establishes 103.10 bits in an adaptive multi-user campaign with up to `2^20` honest users. Alongside the end-to-end theorems, Lean proves 100-bit knowledge soundness in the random-oracle model for the translated Rust verifier, honest-verifier zero-knowledge with exact zero-error simulation of the masked algebraic proof data, 100-bit multi-payment privacy on the translated browser prover, copied-proof resistance across the payment page and verifier, vault custody and double-spend prevention on the translated pool program, and fresh-wallet first-payment completeness.

The live devnet deployment runs at [aspis.djbmaths.uk/demo](https://aspis.djbmaths.uk/demo/) and has been verified on devnet with the Solflare wallet across deposits, private transfers, note scanning and public withdrawals. An explanation of the verifier and proofs, together with a short film of a devnet run, is at [aspis.djbmaths.uk](https://aspis.djbmaths.uk/).

| | |
| :--- | :--- |
| **On-chain verifier** | Direct Circle STARK verifier in a Solana program; 1,148,227 CU (1,200,779 CU including settlement, out of 1,400,000); [breakdown by operation](review/profile/README.md) |
| **Proof parameters** | Circle STARK over M31 (`p = 2^31 − 1`), 22 queries, 55,815 bytes, ~5.5 s in Chrome; SHA-256 and Poseidon2, no Groth16 wrapper and no setup ceremony |
| **End-to-end soundness** | Lean 4 theorems A5 (104.14 bits unaided) and B6 (103.10 bits with up to `2^20` honest users) over the translated verifier, pool, browser prover and payment wrapper for native SOL and legacy SPL Token pools: unique nullifiers, conservation of funds and protection against theft or redirection ([summary](docs/end-to-end/README.md)) |
| **Verifier soundness** | `(Q + k)/2^100 + 6(Q + 1111k)²/2^256` in the random-oracle model without proof-of-work, proved in Lean 4 on the translated Rust verifier ([exposition](docs/SOUNDNESS.md)) |
| **Zero-knowledge & privacy** | Exact zero-error simulation of the masked algebraic proof data; `(q + k + n + p)/2^100` distinguishing advantage across up to `2^20` payments, proved on the [translated browser Rust prover](proofs/privacy/real-prover/release/Rel2RelBrowser.lean#L185-L287) |
| **Redirect resistance & completeness** | `(work + submissions + honest proofs)/2^100` plus public-data secret recovery on the [translated payment page and verifier](docs/COVERAGE.md#copied-proofs-and-running-time) (bounded numerically in B6); fresh-wallet first-payment completeness (`≤ 33/10,000` retry exhaustion) |
| **Application & custody** | Shielded pool for SOL and SPL tokens, under 20 s end to end via relayer, notes encrypted with X-Wing (X25519 + post-quantum ML-KEM-768), vault accounting and double-spend prevention proved on the translated pool Rust |
| **Documentation & proofs** | [Fifteen-minute reviewer guide](REVIEWERS.md) · [Theorems and hypotheses](docs/COVERAGE.md) · [End-to-end soundness](docs/end-to-end/README.md) · [Trust boundary](TRUST.md) · [Verifier paper (PDF)](docs/verifier.pdf) · [CU engineering history](docs/ENGINEERING.md) |

## Quick start

**Verify the proofs and Lean sources locally.** With stable Rust and Python 3.10 or later, run `./review.sh` from the repository root to verify a transfer and a withdrawal against both the baseline and optimised verifiers, confirm that tampered statements and proof bytes are rejected, and check the recorded devnet logs. Run `./review.sh --sources` to verify all 11,450 selected Lean source hashes and the 11,083-module import graph across all 20 headline targets without installing Lean. [`REVIEWERS.md`](REVIEWERS.md) traces the deployed devnet verifier to the Aeneas translation and Lean declarations, and [`review/README.md`](review/README.md) gives the commands to rebuild the Lean objects and Solana binaries from source.

**Benchmark the prover.** To time three transfers and three withdrawals on a local machine:

```sh
cargo run --release -p aspis-r1-cost-probe --example mute_timing_quick --features prover,release-quick
```

**Run a payment on devnet.** The live demo at [aspis.djbmaths.uk/demo](https://aspis.djbmaths.uk/demo/) runs on Solana devnet with the Solflare wallet; sign the [key derivation message](docs/OVERVIEW.md#wallet-keys-and-recovery) only on `aspis.djbmaths.uk`, because anyone holding that signature can derive the corresponding Aspis keys.

## Repository layout

- `programs/` and `crates/` hold the on-chain verifier and pool programs together with the Rust crates for the Circle STARK prover, statement constraints, M31 extension-field arithmetic, wallet and relayer.
- `proofs/` and `build/` hold the Charon and Aeneas translations of the Rust source, the Lean 4 security and custody theorems, and the reproducible build scripts.
- `review/` holds the public test proofs, recorded devnet transaction, LiteSVM compute-unit profiler and devnet authority check (`python3 review/authorities.py`).
- `demo-solflare-browser/` holds the WebAssembly browser prover and devnet page.
- `docs/` and `history/` hold the [verifier paper](docs/verifier.pdf), [end-to-end soundness summary](docs/end-to-end/README.md), [compute-unit engineering history](docs/ENGINEERING.md), [soundness exposition](docs/SOUNDNESS.md), [theorem coverage table](docs/COVERAGE.md), [system overview](docs/OVERVIEW.md), [earlier papers](history/papers/) and the [July 2026 mainnet archive](history/v5-mainnet-release/).

## Deployment and branches

On Solana devnet, the verifier, registry and upload programs are deployed without an upgrade authority and rebuild byte for byte from this repository; the pool program keeps an upgrade authority during V1 development. The end-to-end soundness theorems cover native SOL and legacy SPL Token pools across single-instruction campaign transactions. The [`v2128bit`](https://github.com/DJBarker87/aspisZK/tree/v2128bit) branch holds V2, a 128-bit-class verifier with 65 KB proofs that verifies and settles in one transaction.

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
