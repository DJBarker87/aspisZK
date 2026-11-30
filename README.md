# Aspis ZK

Aspis is a private payment system for Solana. You put tokens into a shared pool, and from then on you can pay someone or take tokens back out without anyone who watches the chain being able to see which of the pool's funds were yours, how much moved or who received it. Each payment carries a zero-knowledge proof made on your own device, a Circle STARK over the field M31 of integers modulo 2^31 − 1, and the Solana program checks that proof itself, inside a single transaction. There is no trusted setup and the proof is not wrapped in a pairing-based SNARK, so the cryptography a user relies on comes down to a hash function.

What sets the project apart is that its security is proved in Lean 4, a proof checker that accepts a theorem only when every step has been verified by machine. Soundness is proved at the 100-bit level of classical security, which means a forged payment is accepted with probability at most (Q + k)/2^100 for an attacker who evaluates the hash function Q times and submits k proofs. The privacy bound is proved at the same level, at most (Q + 1)/2^100, and its conditions have been checked one by one against a real payment made by the prover. The program that holds the funds has its own theorems, and the proof that honest payments are always accepted is well under way.

## What happens when you pay

A deposit is an ordinary transaction that moves tokens into the pool and creates a note, which is a private record of an amount and the key that owns it. The pool stores only a commitment to each note, a hash that fixes its contents without showing them. Deposits and withdrawals are the public edge of the system, so the amount going in or coming out is visible there, and what happens between them is hidden.

To pay someone, your wallet takes one of your notes and proves four things about it without revealing it: that the note is in the pool, that you hold its key, that it has not been spent before, and that the amounts add up, so that the note's value equals the payment plus the fee plus the change. Making the proof takes about sixteen seconds in a browser. The proof is 55,815 bytes, which is far more than one Solana transaction can carry, so it is first written to a temporary account in fifteen pieces.

Your wallet does not send any of this to the chain itself. It hands the proof to a relayer, which submits it and pays the Solana fees, and the proof fixes both the relayer's fee and the account the fee is paid to. The fee is taken in the token being paid. Your own Solana account therefore never appears on a payment and signs nothing, and a relayer can deliver a payment or drop it but cannot change the amount, the recipient or its own fee.

One transaction then does everything that matters. The verifier program checks the proof, using about 1.27 million of the 1.4 million compute units Solana allows, and in the same transaction the pool records the spent note's nullifier, a serial number that stops the note being spent twice without identifying it, adds the two new notes for the recipient and the change, pays the relayer its fee out of the spent note, and for a withdrawal sends the tokens out. Either all of that happens or none of it does. The recipient's note travels in the same transaction as a message encrypted to their key, and a hash of that message is part of what the proof proves, so it cannot be swapped on the way. A payment is nineteen transactions from start to finish, all of them sent by the relayer.

The choice of proof system is what makes the single transaction possible. Arithmetic modulo 2^31 − 1 fits in one machine word and reduces with a shift and an add, which keeps the verifier inside Solana's compute limit, and the circle x^2 + y^2 = 1 over that field has exactly 2^31 points, which supplies the large power-of-two domains a STARK needs and that the field's own multiplicative group lacks. The verifier's random challenges are drawn from extensions of M31 with about 2^124 and 2^248 elements, since a field of two billion elements is far too small to hide a challenge in.

## What is proved

The soundness and privacy theorems and the theorems about the pool are checked by Lean together, in one build of about seven thousand modules, and that build can be repeated from this repository.

### Nobody can spend what is not theirs

A payment the pool accepts can only have come from someone who holds a real note and its key. The theorem considers an attacker who can do anything at all, who may submit one proof after another and see each verdict before choosing the next, and who is limited only by the number of hash evaluations it makes. If it evaluates the hash Q times and submits k proofs, the probability that the verifier accepts a submission that is not backed by a valid spend is at most

    (Q + k) / 2^100

In plain terms, every unit of work the attacker does, whether one hash evaluation or one submitted proof, buys at most one chance in 2^100 of forging a payment, and 2^100 is about a million million million million million. An attacker who managed a billion billion hash evaluations (2^60) and a million submissions would still succeed less than once in a trillion tries. That is what 100 bits of security means. Backed by a valid spend has a precise meaning here: from the attacker's own hash queries the proof recovers a note that is in the pool, the key that owns it, and amounts that add up as whole numbers, each below 2^30, so value cannot be created by wrapping around. The hash function is modelled as a random function, which is the standard setting for proofs of this kind, the figure takes no credit for proof-of-work, and Lean accepts the proof with its three standard axioms and nothing else.

### Nobody learns what you paid

What a payment publishes is the proof and a small amount of bookkeeping. The privacy theorem sets a real payment's published output beside a stand-in constructed in the proof, and bounds how well any observer can tell the two apart. For an observer who evaluates the hash Q1 times before the payment appears and Q2 times afterwards, the advantage is at most

    Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 56/2^190

which stays below (Q1 + Q2 + 1)/2^100 however the observer divides its effort, and is about 2^-108 for an observer who does no hashing at all. In plain terms, someone who studies everything a payment published learns no more from it than from the stand-in, except by a margin of at most one part in 2^100 for each hash they are able to compute, so the same billion billion hash evaluations would buy an edge of less than one in a trillion. The first two terms are the chance of guessing one of the prover's hidden values by hashing, the third is the chance that a challenge lands on a degenerate point, and the last two cover an accidental collision between unrelated hash inputs and a coincidence among the wallet's keys. The prover sometimes rejects its own attempt and tries again with fresh randomness, up to eight times, and the theorem covers that whole loop.

The theorem asks certain things of a payment, and every one of them has been checked in Lean against the data of a real payment produced by the prover, across all 1,024 rows of its trace, so its conditions are known to be met by a payment the prover really made. Beyond the random hash function, the theorem assumes that the wallet's randomness is sound, meaning that the keys and seeds it draws for each attempt are independent and unpredictable, and the check on the real payment takes as given that three functions of Rust's standard library behave as documented.

### Honest payments go through

A verifier that turned away honest payments would be safe and useless, so the third property is that a payment made by the real prover from a valid note is always accepted. This is stated in Lean and partly proved. The checks on the proof's Merkle openings pass for every payment and every hash function, and the verifier's choice of positions to open fails with probability at most 2^-454. The arithmetic checks are proved to pass given a short list of facts about what the prover writes into its trace, and those facts are being established now as part of matching the prover's code to its Lean model. In testing, more than four hundred honest proofs have been made and verified, and none of them needed a second attempt.

### The pool keeps the funds straight

The program that holds the pool's tokens is translated from its Rust source into Lean by the Charon and Aeneas tools, and the theorems about it are therefore about the code itself. Over any sequence of the pool's transactions, the tokens in the vault at the start plus everything deposited never exceed the tokens left at the end plus everything the pool paid out, which is to say that tokens leave the vault only through payments the pool itself records. Each kind of instruction is also proved, for a single execution, to move exactly the amounts it states. These results take the behaviour of the Solana and Rust library functions the program calls as stated assumptions, and the withdrawal case of the result about sequences is still being completed.

### A copied proof cannot be pointed somewhere else

A proof is posted on chain before its payment settles, so anyone watching can copy it, and the question is whether a copy could be made to pay someone else. Every proof is bound to its whole statement, including the note's nullifier, the destination, the fee, the pool and the deployment, and that statement feeds every challenge the proof has to answer. A copy presented with a different destination faces new challenges, and answering them from the original would need 22 freshly drawn positions to fall among the few hundred, out of 262,144, that the original revealed, which happens with probability about 2^-220 on each try. The machine-checked argument is in place for watched proofs of one fixed test statement, and the theorem for real payments is the next stage.

## From the theorems to the code

The soundness and privacy theorems are about mathematical models of the verifier and the prover, written in Lean. The programs themselves are Rust, and proving that each Rust function does what its model says, so that the theorems become statements about the deployed code, is the largest piece of work in progress. Both programs have already been translated into Lean mechanically, the verifier deployed on devnet is immutable and rebuilds byte for byte from the source in this repository, and the matching of functions to models has begun on both sides. The pool program can still be changed by one project key while development continues, and it will be locked when development is finished.

## What is left

The aim is at least 100 bits of security for the whole deployed payment path. The relayer is built and tested and is the next thing to go to devnet, and the proofs are being moved onto the payment statement that carries its fee. On privacy, the last step of the argument is to show in Lean that the stand-in is built from a payment's public data alone, which is what turns the bound into the statement that a payment reveals nothing else, and after it comes privacy across many payments by the same wallet. The rest is the completion of the honest-payment proof, the theorem on copied proofs for real payments, a bound on the running time of the procedure that recovers a spend from an attacker's queries, and the matching of the Rust code to the models. An independent audit comes before any use with real funds.

## Earlier versions

An earlier version of Aspis verified a private spend on Solana mainnet in July 2026. Its verifier checked a 75,358-byte proof, advanced the pool and marked the nullifier spent, all in one finalized transaction of 1,334,452 compute units: [`EJviPgF…R3vJ2fE`](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta). The record of that run is in [`docs/v5-mainnet-demo.md`](docs/v5-mainnet-demo.md), with its release bundle and an archive of the RPC responses under [`release/`](release/), the papers on the earlier versions are under [`paper/`](paper/), and their full source trees are kept under the repository's release tags.

## Rebuilding and where to look

Lean, Mathlib and the Aeneas library are rebuilt at their pinned versions by the recipe in `artefact/build/base/`, and `artefact/build/unified/` then compiles every project module once against them from the sources listed in `artefact/selection/SELECTION.tsv`. Its `RESULT.md` records each run and compares the main theorems with their expected statements.

The game behind the soundness theorem is set out in `docs/research/future-version/ONE-TRANSACTION-GAME.md`. The privacy theorem, its assumptions and the check against a real payment are described in `evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md`. The theorems about the pool program are in `docs/research/future-version/JOIN-STATEMENT-20261118.md`, and the work on copied proofs in `docs/research/future-version/REDIRECT-RESISTANCE-STATUS-20261126.md`. Corrections to earlier statements are kept in `docs/research/future-version/refine/LANDING-CORRECTIONS.md`. The Rust workspace under `crates/`, `programs/` and `xtask/` is byte-identical to the source revision the proofs refer to.

## About

I built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
