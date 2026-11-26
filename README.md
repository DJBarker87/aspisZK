# Aspis, one-transaction version: proof artefact

This branch holds the Lean sources, build recipes and records for the one-transaction version of Aspis, a private payment protocol on Solana, together with the Rust workspace at the pinned source revision. It is a research artefact. The protocol has run on a test network only. It has not been audited and must not be used with real funds.

The earlier versions, their paper and their documentation are on the `main` branch.

## What can be said today

The release target is at least 100 bits of classical security for the actual spend path. **That target is not yet established.** What exists is a set of theorems about Lean models, compiled from the sources on this branch, and a partial connection from those models to the Rust code.

- **Soundness.** `AspisRR.RoundKSC5.campaign_D4_final`: for an attacker who makes at most Q reads of the hash oracle and submits k ≥ 1 proofs one after another, seeing each verdict before the next, the probability that some submitted proof is accepted while the extractor returns no witness for it is at most (Q + k) / 2^100. A witness the extractor returns satisfies the spend relation (`AspisR1.GSByteJointSpendExtractor.returned_valid`). The only premises are k ≥ 1 and the read budget. This is a theorem about the Lean model of the verifier at the current node layout; it compiles from a fresh clone with the axioms `propext`, `Classical.choice` and `Quot.sound`. The attacker in this theorem is not given honest proofs. Not stated: the extractor's running cost. Not shown by this theorem: that the model verifier accepts honest proofs, or that the deployed verifier behaves as the model. Statement, game and limits: `docs/research/future-version/ONE-TRANSACTION-GAME.md` and `docs/research/future-version/refine/ROOT-SWITCH-20261125-RECORD.md`.
- **Privacy.** The privacy results and, at the same length, their gaps are stated in `evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md`. The theorems cover the proof transcript. They do not cover the encrypted notes, whose confidentiality rests on X25519.
- **Fund safety.** Per-execution and sequence theorems about the Pool program's emitted Lean code, with the emitted external declarations of the Solana libraries as axioms: `docs/research/future-version/JOIN-STATEMENT-20261118.md` and the records it cites, including the findings that say what is suspended.
- **Redirect resistance of observed proofs and hiding of leaf salts are not established. The soundness theorem's attacker is not given honest proofs. Both are conditions for use with real funds.** Status: `docs/research/future-version/REDIRECT-RESISTANCE-STATUS-20261126.md`.
- **Model and code.** The link from the Rust implementation to the Lean models is partial. A missing refinement proof is not a cryptographic assumption; it is unfinished work, listed in the documents above.

Corrections to earlier statements are kept in `docs/research/future-version/refine/LANDING-CORRECTIONS.md`. Decisions of the project owner that fix the security contract are in `docs/research/future-version/OWNER-DECISIONS-*.md`.

## Rebuilding

Everything compiled here is rebuilt from this branch and from public pins.

1. `artefact/build/base/` builds the library layer: the Lean release, Mathlib and its dependencies, and the Aeneas library at its pin with one committed change. Its result file records that all 9,371 library objects were reproduced.
2. `artefact/selection/SELECTION.tsv` names one source file for each of the 6,392 project modules, with its sha256.
3. `artefact/build/unified/` stages those sources into one tree and compiles each module once against the library. `RESULT.md` there records the run of 26 November 2026: 6,392 of 6,392 modules compiled, and the headline audits (the five campaign statements, 34 privacy headlines, six fund headlines) agree with the recorded outputs. It also records what failed on the way and what the run does not show.

Compiling proves nothing by itself: what each theorem says, and which of its hypotheses hold for the implementation, is the business of the documents above.

## Layout

- `artefact/`: the selection, the build recipes and their records; `artefact/sources/previous-format-not-built/` holds retained counterexamples that are not compiled.
- `docs/research/future-version/`: the game, the pin record, owner decisions, lane records and the soundness and fund-safety Lean sources (`lean/refine/`).
- `lean/` and `evidence/`: privacy sources and records; emitted Lean code of the pinned programs; extraction records.
- `crates/`, `programs/`, `xtask/`: the Rust workspace, byte-identical to the pinned source revision. README files inside it are part of the pin and may point to documents that live on `main`.

Licensed under either of the Apache License 2.0 or the MIT license, as on `main`.
