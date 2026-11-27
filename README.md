# Aspis ZK

Aspis is a private payment protocol on Solana in which a spend is proved with a Circle STARK and verified on chain in a single transaction. This repository holds the Lean proofs about that protocol, the recipes that rebuild them from public sources, and the Rust workspace at the pinned source revision. This version has run on a test network. It has not been audited and is not for use with real funds.

## What is proved

The proofs are machine-checked in Lean 4, and all of them compile together, one source file per module, in the build recorded under `artefact/build/unified/`. They are theorems about Lean models of the verifier, the prover and the Pool program.

**Soundness.** An attacker who makes Q queries to the hash oracle and submits k proofs one after another, seeing each verdict before choosing the next, gets some proof accepted while the extractor returns no witness for it with probability at most (Q + k)/2^100. The extractor works from the record of hash queries and answers, and whenever it returns a witness, that witness satisfies the spend relation for the statement it was run on (`AspisR1.GSByteJointSpendExtractor.returned_valid`). The theorem is `AspisRR.RoundKSC5.campaign_D4_final`. Its only premises are k ≥ 1 and the query budget, and it depends on Lean's three standard axioms. The attacker in it starts from nothing and is not handed other users' proofs, which is the setting of the paragraph on redirection below. The game is set out in `docs/research/future-version/ONE-TRANSACTION-GAME.md`, and the record of the theorem at the current node layout is `docs/research/future-version/refine/ROOT-SWITCH-20261125-RECORD.md`.

**Privacy.** For one spend, a simulator that is given only the public statement produces output that an observer cannot tell from a real spend except with advantage at most Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 56/2^190, where Q1 and Q2 count the observer's hash queries before and after the spend is published. The bound is proved for the Lean model of the prover (`privacy_one_spend_final`) and is at most (Q1 + Q2 + 1)/2^100 for every Q1 and Q2. The general step from one spend to many is proved as well. The theorems cover the proof and what is published with it. The notes delivered to recipients in the same transaction are encrypted with X25519, and their secrecy rests on that scheme. The statement, its assumptions and the remaining work are in `evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md`.

**Fund safety.** The Lean translation of the Pool program is the subject of theorems about single executions and about sequences of them, with the functions of the Solana libraries and of the Rust standard library that it calls taken as stated axioms. `docs/research/future-version/JOIN-STATEMENT-20261118.md` gives the statements, and the records it cites include the findings that suspend parts of them.

**Redirecting an observed proof.** A spend proof is published before it settles, so anyone watching the chain can copy it, and the question is whether a copy can be made to pay somewhere else. A proof is tied to the whole statement it was made for, which includes the note's nullifier, where the payment goes, the pool and the deployment, and for a withdrawal the amount. The statement is hashed into the transcript from which every challenge is derived, so a proof presented with a different destination is asked different questions. To answer them from the copy, the 22 query positions drawn for the new statement would all have to lie among the at most 264 positions, out of 262,144, that the original proof opened, which has probability about 2^-219 for each attempt. That figure comes from the design. Part of the argument is machine-checked in a test setting in which the honest proofs are all for one fixed, empty statement. There, with n honest proofs in view, a proof is accepted with no extractable witness with probability at most (Q + k + n)/2^100 + n(n-1)/2^257, so each observed proof costs the attacker's bound one unit; copying an honest proof's commitment roots adds nothing to that bound; and the argument about copied openings is reduced to a single remaining step. The theorem for live spends, together with the hiding of the leaf salts that the openings rely on, is the next piece of this work. Its state is recorded in `docs/research/future-version/REDIRECT-RESISTANCE-STATUS-20261126.md`.

## What remains

The release target is at least 100 bits of classical security for the deployed spend path, and it is not yet established. The work still to be done is this. For privacy across many spends, the prover has to be shown to meet the one-spend condition of the general step. The theorem on redirecting observed proofs and the hiding of leaf salts have to be proved; both come before any use with real funds. The soundness theorem does not bound the extractor's running time, and it does not show that the model verifier accepts honest proofs. Parts of the fund-safety statements are suspended, and their join to the payment-level statement has premises still to discharge; the records cited above say which. Last, the correspondence between the Rust implementation and the Lean models is partial; completing it is ordinary proof work and introduces no cryptographic assumption.

Corrections to earlier statements are kept in `docs/research/future-version/refine/LANDING-CORRECTIONS.md`. Decisions of the project owner that fix the security contract are in `docs/research/future-version/OWNER-DECISIONS-*.md`.

## Rebuilding

Everything compiled here is rebuilt from this repository and from public pins.

1. `artefact/build/base/` builds the library layer: the Lean release, Mathlib and its dependencies, and the Aeneas library at its pin with one committed change. Its result file records that all 9,371 library objects were reproduced.
2. `artefact/selection/SELECTION.tsv` names one source file for each project module, with its sha256.
3. `artefact/build/unified/` stages those sources into one tree and compiles each module once against the library. `RESULT.md` there records the full run of 26 November 2026, in which all 6,392 modules then selected compiled and the headline audits agreed with the recorded outputs, together with what failed on the way and what the run does not show. The one-spend privacy proof was added afterwards by incremental runs against the same objects, which compiled every new module and audited its headline theorems.

Compiling proves nothing by itself: what each theorem says, and which of its hypotheses hold for the implementation, is the business of the documents above.

## Layout

- `artefact/`: the selection, the build recipes and their records; `artefact/sources/previous-format-not-built/` holds retained counterexamples that are not compiled.
- `docs/research/future-version/`: the game, the pin record, owner decisions, lane records and the soundness and fund-safety Lean sources (`lean/refine/`).
- `lean/` and `evidence/`: privacy sources and records; emitted Lean code of the pinned programs; extraction records.
- `crates/`, `programs/`, `xtask/`: the Rust workspace, byte-identical to the pinned source revision. README files inside it are part of the pin and may point to documents of earlier versions that are no longer in this tree.
- `paper/`, `release/` and `docs/v5-mainnet-demo.md`: the earlier versions' papers and the mainnet record described below.

## Earlier versions

An earlier version of Aspis has already verified a private spend on Solana mainnet. In July 2026 its verifier checked a 75,358-byte zero-knowledge proof, advanced the pool and marked the nullifier spent, all in one finalized transaction of 1,334,452 compute units: [`EJviPgF…R3vJ2fE`](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta). The record is in [`docs/v5-mainnet-demo.md`](docs/v5-mainnet-demo.md), with the release bundle and an archive of the RPC responses under [`release/`](release/). The papers on the earlier versions are under [`paper/`](paper/), and their complete source trees are kept under the repository's release tags.

## About

I built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff). The code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
