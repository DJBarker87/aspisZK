# Aspis ZK

Aspis is a private payment system for Solana. A payment is proved on the user's own device with a Circle STARK, a proof system whose security rests on hash functions alone, and the proof is checked on chain inside a single Solana transaction, without a trusted setup and without wrapping it in a pairing-based SNARK. This version runs on Solana devnet against the deployed verifier and pool programs.

Soundness and payment privacy are both proved in Lean 4 at the 100-bit level of classical security. An attacker who evaluates the hash function Q times and submits k proofs gets a payment accepted without a valid spend with probability at most (Q + k)/2^100, and an observer who evaluates it Q times can tell a real payment from one simulated without any secret with advantage at most (Q + 1)/2^100. Both are machine-checked theorems about Lean models of the verifier and the prover, compiled together with the proofs about the program that holds the funds, about seven thousand Lean modules in all, from this repository and from public sources.

## Soundness

An attacker who evaluates the hash function Q times and submits k proofs gets a payment accepted without knowing a valid spend with probability at most (Q + k)/2^100. The attacker may submit one proof after another and see each verdict before choosing the next, and no proof-of-work credit is used to reach the figure. The argument is by extraction: from the hash queries behind an accepted proof a witness can be read off, and every witness obtained that way is proved to be a valid spend of the statement the proof was made for. The theorem relies on nothing beyond Lean's standard axioms. Its attacker works from scratch, and the case of an attacker who can also watch other people's proofs is taken up under copied proofs below.

## Privacy

The proof and the data published with it reveal nothing about which note was spent, how much it held or, for a transfer, who receives it, beyond what the payment's public statement says. The transactions that carry a payment are paid for by the user's own Solana account, which is visible on chain, so in this version a payment is hidden in its contents but can be linked to the account that sent it; separating the two, with a relayer that pays the fees and is repaid from inside the proof, is part of the next version. The theorem compares a real payment with the output of a simulator that sees only the public statement, and shows that an observer who evaluates the hash function Q1 times before the payment is published and Q2 times afterwards tells them apart with probability at most Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 56/2^190, which stays below (Q1 + Q2 + 1)/2^100 however the observer spends that effort. It covers the prover as it actually runs, including the retries that follow a rejected attempt, and it includes the proof that a valid payment never trips the prover's own internal checks. The theorem is about one payment. The general step from one payment to many is proved, and showing that the Aspis prover meets the condition that step needs is the work now under way. The notes delivered to recipients in the same transaction are encrypted separately with X25519, and their secrecy rests on that scheme.

## The funds

The program that holds the pool's funds is translated from its Rust source into Lean, and the theorems about it describe both its individual executions and sequences of them, taking the functions it calls from the Solana and Rust libraries as stated assumptions.

## Copied proofs

Because a proof is posted on chain before its payment settles, anyone watching can copy it, and the question is whether the copy could be made to pay someone else. Each proof is bound to its whole statement, including the nullifier of the note being spent, where the payment goes, the pool and the deployment, and that statement feeds every challenge the proof has to answer. A copy presented with a different destination therefore faces new challenges, and answering them from the copy would need 22 freshly drawn positions to fall among the few hundred, out of 262,144, that the original proof revealed, which happens with probability about 2^-219 on each try. Part of the machine-checked argument for this is in place, in a setting where the watched proofs are all made for one fixed test statement; the theorem for real payments, together with the hiding of the random salts in the proof's openings, is the next stage and comes before Aspis handles real funds.

## Where things stand

The aim is at least 100 bits of security for the deployed payment path. The work between here and there is privacy across many payments, the theorem on copied proofs and the salt hiding, a bound on how long the extractor takes, a proof that the verifier accepts honest proofs, the parts of the fund-safety results that are suspended for now, and the line-by-line correspondence between the Rust code and its Lean models, which is ordinary proof work and adds no new assumption. An external audit follows before any use with real funds.

## Earlier versions

An earlier version of Aspis verified a private spend on Solana mainnet in July 2026. Its verifier checked a 75,358-byte proof, advanced the pool and marked the nullifier spent, all in one finalized transaction of 1,334,452 compute units: [`EJviPgF…R3vJ2fE`](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta). The record of that run is in [`docs/v5-mainnet-demo.md`](docs/v5-mainnet-demo.md), with its release bundle and an archive of the RPC responses under [`release/`](release/), the papers on the earlier versions are under [`paper/`](paper/), and their full source trees are kept under the repository's release tags.

## Rebuilding and references

The library layer, meaning Lean, Mathlib and the Aeneas library at their pinned versions, is rebuilt by the recipe in `artefact/build/base/`, and `artefact/build/unified/` then compiles every project module once against it from the sources named in `artefact/selection/SELECTION.tsv`; its `RESULT.md` records each run and the comparison of the headline theorems with their expected statements.

The soundness theorem is `AspisRR.RoundKSC5.campaign_D4_final`, with the game set out in `docs/research/future-version/ONE-TRANSACTION-GAME.md`. The privacy theorem is `privacy_one_spend_final`, and `evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md` gives its statement, its assumptions and the work that remains. The fund-safety statements are in `docs/research/future-version/JOIN-STATEMENT-20261118.md`, the state of the work on copied proofs is in `docs/research/future-version/REDIRECT-RESISTANCE-STATUS-20261126.md`, corrections to earlier statements are kept in `docs/research/future-version/refine/LANDING-CORRECTIONS.md`, and the decisions that fix the security contract are in `docs/research/future-version/OWNER-DECISIONS-*.md`. The Rust workspace under `crates/`, `programs/` and `xtask/` is byte-identical to the pinned source revision, so README files inside it may point to documents of earlier versions.

## About

I built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
