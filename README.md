# Aspis ZK

Aspis is a shielded pool for private SOL and SPL token payments on Solana. Your browser computes a 55,815-byte Circle STARK over M31 in about five and a half seconds, a relayer uploads it in fifteen pieces so your Solana address never appears on the payment, and a Solana program verifies the STARK directly and settles the payment atomically in one transaction, with no Groth16 wrapper and no trusted setup. On a [devnet withdrawal](review/devnet.json#L44-L56) the verifier used 1,148,227 compute units within a 1,200,779 compute-unit transaction (out of Solana's 1,400,000 limit); an earlier design settled a private spend [on Solana mainnet](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta) in 1,334,452 compute units.

I used Charon and Aeneas to translate the Rust source of the verifier, the browser prover and the pool program into Lean 4 across more than ten thousand modules, and proved 100-bit knowledge soundness in the random-oracle model without proof-of-work for the deployed verifier, honest-verifier zero-knowledge and multi-payment privacy for the browser prover, copied-proof resistance across the payment page and verifier, fresh-wallet first-payment completeness, and vault custody and double-spend prevention on the pool program for SOL and SPL tokens.

For a full explanation of how Aspis works and a short film of a devnet run, see [aspis.djbmaths.uk](https://aspis.djbmaths.uk/).

| | |
| :--- | :--- |
| **Proof** | Circle STARK over M31, 22 queries, 55,815 bytes, ~5.5 s in Chrome; SHA-256 and Poseidon2, no setup ceremony |
| **On-chain settlement** | 1,200,779 / 1,400,000 CU on devnet (1,148,227 CU in the verifier), under 20 s end to end via relayer; [per-operation breakdown](review/profile/README.md) |
| **Note encryption** | X-Wing (X25519 combined with post-quantum ML-KEM-768) |
| **Soundness** | `(Q + k)/2^100 + 6(Q + 1111k)²/2^256` in the random-oracle model without proof-of-work, proved on the translated Rust verifier ([exposition](docs/SOUNDNESS.md)) |
| **Zero-knowledge & privacy** | Masked algebraic part of every proof simulated with zero error; `(q + k + n + p)/2^100` across up to `2^20` payments, proved on the [translated browser Rust prover](proofs/privacy/real-prover/release/Rel2RelBrowser.lean#L185-L287) |
| **Copied proofs** | `(work + submissions + honest proofs)/2^100` plus public-data secret recovery across up to `2^20` fixed payments, proved on the [translated payment page and verifier](docs/COVERAGE.md#copied-proofs-and-running-time) |
| **Custody & completeness** | Vault accounting and no-double-spend across arbitrary transaction sequences on the translated pool Rust (SPL tokens and native SOL); fresh-wallet first-payment completeness (`≤ 33/10,000` retry exhaustion) |
| **Documentation & proofs** | [Fifteen-minute reviewer guide](REVIEWERS.md) · [Theorems and hypotheses](docs/COVERAGE.md) · [Trust boundary](TRUST.md) · [Verifier paper (PDF)](docs/verifier.pdf) · [CU engineering history](docs/ENGINEERING.md) |

## Quick start

**Check the proofs and test payments locally.** With stable Rust and Python 3.10 or later, run `./review.sh` from the repository root to verify a transfer and a withdrawal against both the baseline and optimised verifiers, confirm that tampered statements and proof bytes are rejected, and check the recorded devnet logs. Run `./review.sh --sources` to verify all 10,335 selected Lean source hashes and their import graph without installing Lean. Follow [`REVIEWERS.md`](REVIEWERS.md) to trace the deployed devnet verifier to its Aeneas translation and Lean declarations, or [`review/README.md`](review/README.md) to rebuild the Lean objects and Solana binaries from source.

**Try a live payment on devnet.** The payment page at [aspis.djbmaths.uk/demo](https://aspis.djbmaths.uk/demo/) runs on Solana devnet and has so far been tested with the Solflare wallet; only sign the [key derivation message](docs/OVERVIEW.md#wallet-keys-and-recovery) on `aspis.djbmaths.uk`, because anyone holding that signature can derive your Aspis keys.

**Benchmark the prover.** To time three transfers and three withdrawals on your own machine:

```sh
cargo run --release -p aspis-r1-cost-probe --example mute_timing_quick --features prover,release-quick
```

## Repository layout

- `programs/` and `crates/` hold the Solana programs (verifier, pool, registry and upload) and the Rust crates for the prover, payment statement, field arithmetic, wallet and relayer.
- `demo-solflare-browser/` holds the WebAssembly browser prover and devnet payment page.
- `proofs/` and `build/` hold the Charon and Aeneas translations of the Rust source, the Lean 4 security and custody theorems, and the reproducible build scripts.
- `review/` holds the public test proofs, recorded devnet transaction, LiteSVM compute-unit profiler, and devnet authority check (`python3 review/authorities.py`).
- `docs/` and `history/` hold the [system overview](docs/OVERVIEW.md), [soundness exposition](docs/SOUNDNESS.md), [theorem coverage table](docs/COVERAGE.md), [verifier paper](docs/verifier.pdf), [compute-unit engineering history](docs/ENGINEERING.md), [earlier papers](history/papers/) and the [July 2026 mainnet archive](history/v5-mainnet-release/).

## Status before mainnet

On devnet, the verifier, registry and upload programs are deployed without an upgrade authority and rebuild byte for byte from this repository, while the pool program retains a development upgrade key that will be removed before mainnet. Before Aspis holds real funds, I still need to prove running-time bounds for the soundness extractor and for the public-data spending-secret attacker in copied proofs, prove in Lean that the wallet accepts the payments it builds (and extend completeness beyond a fresh wallet's first payment), update the circuit so each nullifier belongs to a single note rather than depending only on the owner's key and a sender-chosen salt, and complete an independent external audit.

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
