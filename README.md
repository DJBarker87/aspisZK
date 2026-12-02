# Aspis ZK

Aspis is a private payment system for Solana, built as a shielded pool. Tokens are deposited into a shared pool, and from then on they can be paid privately without revealing which funds were spent, how much moved or who received it, or withdrawn to any account. A payment is authorised by a zero-knowledge proof generated on the user's device, a Circle STARK over the Mersenne field M31 (p = 2^31 − 1), and a Solana program verifies that proof natively in a single transaction. The proof is 55,815 bytes, and verifying it uses about 1.27 million of the 1.4 million compute units a transaction is allowed. The proof system is transparent and relies only on hash functions, which are SHA-256 for the transcript and the Merkle trees and Poseidon2 over M31 inside the statement. There is no trusted setup and no pairing-based wrapper around the proof.

The security analysis is machine-checked in Lean 4, in a build of about seven thousand modules on top of Mathlib. Knowledge soundness is proved at 100 bits of classical security in the random-oracle model. An adversary that makes Q hash queries and adaptively submits k proofs gets a payment accepted, without an extractor recovering a valid spend from its queries, with probability at most (Q + k)/2^100, and the bound uses no proof-of-work. The zero-knowledge bound is proved at the same level. A distinguisher that makes Q hash queries separates a real payment's published data from a simulation computed without any of the payment's secrets with advantage at most (Q + 1)/2^100, so two payments with the same public statement, made from the same wallet state, are indistinguishable up to twice that. That bound covers the prover's whole retry loop, and its hypotheses have been checked in Lean against the trace of a real payment.

The pool program that holds the funds is translated from Rust into Lean with Charon and Aeneas and has custody theorems of its own. The verifier's Rust code is tied to its Lean model by a proved refinement theorem, so an acceptance by the deployed verifier is an acceptance by the model, apart from a rare event that the soundness bound already counts. The same refinement for the prover is in progress, and completeness is partly proved. The sections below go through a payment step by step and then through each theorem, with the exact bounds.

## How a payment works

A user starts with a deposit. A deposit is an ordinary Solana transaction that transfers tokens into the pool, and in return the pool records a note for the user. A note is a private record that states how many tokens it is worth and which key owns it. The pool does not store the note itself. It stores a commitment, which is a hash of the note. Nobody can work out a note from its hash, and nobody can later claim that the hash belongs to a different note. Deposits and withdrawals are public, so anyone can see how much went in and how much came out, and everything between the two is hidden.

To make a payment, the wallet selects one of the user's notes and computes a proof about it. The proof establishes four things without revealing the note. The note is in the pool, the user holds its key, the note has not been spent already, and value is conserved, which means the note is worth exactly the payment plus the fee plus the change. Computing the proof takes about five and a half seconds in a browser on a recent laptop.

The wallet does not send the payment to Solana itself. It sends the proof to a relayer, and the relayer submits every transaction and pays the Solana fees. Because the relayer sends every transaction, the user's own Solana account does not appear on the payment and signs nothing. The relayer charges a fee for the service, in the token being paid. The verifier hashes the fee, the account it is paid to, the amount and the recipient together with the other details of the payment, and it uses that hash to choose the random checks the proof must pass. If a relayer changed any of those values, the verifier would choose different checks, and the proof was not computed to pass those. The section on copied proofs below gives the numbers and says how much of this argument is machine-checked. A relayer can refuse to send a payment, and in that case the wallet sends it through a different relayer.

The proof is 55,815 bytes, which is more than one Solana transaction can hold, so the relayer first uploads it to a temporary account in fifteen pieces. One transaction then verifies the proof and settles the payment. The verifier program uses about 1.27 million of the 1.4 million compute units that Solana allows a transaction, and in the same transaction the pool performs four actions.

- It records the nullifier of the spent note. A nullifier is a serial number derived from a note and its key. It stays secret until the note is spent, and it does not reveal which note it belongs to. The pool rejects a payment whose nullifier it has already recorded, so no note can be spent twice.
- It creates a note for the change and, for a transfer, a note for the recipient.
- It pays the relayer its fee out of the spent note.
- For a withdrawal, it transfers the tokens out of the pool.

Settlement is atomic, which means the transaction performs all of these actions or none of them. The same transaction delivers the recipient's note to them as a message encrypted with X25519, which only the recipient's key can decrypt. A hash of that message is part of the payment's statement, and the pool rejects a delivered message that does not match it. A complete payment is eighteen transactions, and the relayer sends all of them.

### Why a Circle STARK over M31

The proof system was chosen so that verification fits in one transaction. A STARK does its arithmetic in a finite field, and most of the cost of verifying a proof is the cost of that arithmetic. In M31 a number fits in one 32-bit machine word. The product of two such numbers has up to 62 bits and has to be reduced modulo p, and for most primes that needs a division. For p = 2^31 − 1 it does not, because 2^31 leaves remainder 1 when divided by p, so a product h·2^31 + l is congruent to h + l. The reduction is one shift to separate the two halves, one addition, and at most one subtraction of p. Because each multiplication is this cheap, the verifier uses fewer compute units than Solana allows one transaction.

A STARK also needs large sets of evaluation points whose size is a power of two. The nonzero elements of M31 form a group of size 2^31 − 2, which is divisible by 2 only once, so that group has no large subgroups of power-of-two size. The circle x^2 + y^2 = 1 over M31 has exactly 2^31 points, so Aspis takes its evaluation points from the circle, and that is what the name Circle STARK refers to. A field of two billion elements is also too small for the verifier's random challenges, because a cheating prover could guess them, so the challenges are drawn from larger fields built on top of M31, with about 2^124 and 2^248 elements.

## What is proved

Lean checks the soundness theorem, the privacy theorem and the theorems about the pool together, in one build of about seven thousand modules. Anyone can repeat that build from this repository.

### Soundness: nobody can forge a payment

If the verifier accepts a payment, then except with the small probability given below, the person who made it really did hold a note and the key to it. That is what soundness means here.

The theorem is about an attacker who wants a payment accepted without holding a valid note. The attacker can do anything it likes. It can submit one forged proof after another, and it sees whether each one was accepted before it chooses the next. It works from scratch and is not given other people's proofs, and the case of an attacker who copies proofs from the chain is treated in the section on copied proofs. The only limit is how much work it does, and work is counted in two numbers. Q is how many hash queries the attacker makes, and k is how many proofs it submits. The theorem says the attacker succeeds with probability at most

    (Q + k) / 2^100

In plain language, each hash query and each submitted proof gives the attacker at most one chance in 2^100, and 2^100 is about a million million million million million. Suppose an attacker computed a billion billion hashes (2^60) and submitted a million forged proofs. It would still succeed less than once in a trillion tries. This is what 100 bits of security means.

The proof works by showing that an attacker who succeeds must already know a valid note. Lean constructs a procedure, called an extractor, that looks at the hash queries the attacker made and reads a note and its key out of them. When a payment is accepted, the extractor finds a note under the tree root that the payment's statement names, the key that owns the note, and amounts that add up. The bound above is the probability that the verifier accepts a payment and the extractor fails. The pool program checks separately that the tree root is one of the pool's own past roots. The amounts add up as whole numbers, each below 2^30, so nobody can create tokens by making a sum wrap around. The theorem proved today is for a payment without the relayer's fee. With the fee, the circuit checks the balance in two steps with a range-checked intermediate value, and that version of the theorem is among the proofs being redone.

Of the results on this page, this is the one I consider most settled. The finer form of the bound, given in [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md), shows that each hash query is really worth about one chance in 2^105, so the headline has a margin of about five bits.

The figure does not rely on proof-of-work. Some systems reach their security level partly through proof-of-work, which makes each attempt expensive for the attacker. Aspis reaches 100 bits without proof-of-work. The hash function is treated as a random function, which is the standard assumption in security proofs of hash-based proof systems, and apart from that the proof uses only Lean's three standard axioms.

### Privacy: what a payment reveals

A payment publishes a proof and a few other values on chain, and the privacy question is whether any of that data tells an observer something about the note, the amount or the recipient.

Lean constructs a simulation of the data a payment publishes. The simulation is computed from the payment's public statement and from the wallet's own bookkeeping (which attempts it has already used, and the hash answers seen so far), and from nothing about the note, the amount, the recipient or the keys. The theorem bounds how well an observer can distinguish a real payment's data from the simulated data. The observer's only limit is the number of hash queries it makes, which is Q1 before the payment appears and Q2 afterwards. The quantity bounded is the observer's advantage, which is the difference between the probabilities that it answers "real" when shown the real data and when shown the simulated data, and it is at most

    Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 56/2^190

This is always below (Q1 + Q2 + 1)/2^100, and for an observer who computes no hashes it is about 2^-108. In plain language, an observer learns almost exactly as much from a real payment as from the simulation. Each hash query improves the observer's advantage by at most one part in 2^100, so a billion billion hash queries would give an advantage of less than one in a trillion. Because the simulation uses no secrets, two payments with the same public statement, made from the same wallet state, cannot be told apart, whatever notes, amounts and recipients lie behind them, except with advantage at most twice the bound above.

The first two terms of the formula are the chance that the observer guesses one of the prover's hidden values by hashing. The third term is the chance that a random challenge lands on a degenerate value. The fourth is the chance that two unrelated hash inputs collide by accident, and the fifth is the chance that two of the wallet's keys coincide.

Sometimes the prover rejects its own first attempt and tries again with new randomness. It can do this up to eight times, and the theorem covers every attempt, including the rejected ones. The theorem applies to payments that meet certain conditions, so those conditions were checked in Lean against a real payment, one that was made on devnet through the relayer and carries its fee. All of them hold, across every one of the 1,024 rows of that payment's data. The Rust prover exports the data, and a script checks that the exported bytes are the ones Lean reasons about.

The theorem makes two assumptions beyond the random hash function. The wallet's random numbers must really be random, so the keys and seeds it draws for each attempt have to be unpredictable and independent of each other. The check against the real payment also assumes five facts about the machine and Rust's standard library, namely the word size and the documented behaviour of four library functions.

### Completeness: honest payments are accepted

A verifier that rejected every payment would satisfy the soundness theorem, so a third property has to be proved as well. It says that when an honest user makes a payment from a valid note, the verifier accepts it, and it is called completeness.

Completeness is the newest part of the work. The verifier does two kinds of checking. It opens a set of positions in the proof and checks them against Merkle trees, and it checks arithmetic relations between the opened values. Both kinds are proved to pass for every honest payment and every hash function, from a short list of facts about how the prover writes the proof and how the verifier reads it. Those facts are being proved now, as part of matching the prover's Rust to its model, and the completeness proof joins the main build when they are done. The verifier's choice of positions to open fails with probability at most 2^-454.

In a test run of 400 honest proofs, 399 succeeded at the first attempt and one at the second.

### Custody: the pool program

The pool program holds the tokens. It is written in Rust, and two tools called Charon and Aeneas translate that Rust into Lean, so the theorems about the pool are theorems about the program's own Rust code.

The main theorem is about sequences of pool transactions. For each kind of transaction it states the conditions under which that kind executes, and it proves that over any sequence of such transactions tokens leave the pool's vault only through payments that the pool itself records. In numbers, what the vault held at the start plus everything deposited is never more than what it holds at the end plus everything it paid out. Each kind of instruction is also proved, for a single execution, to transfer exactly the amounts it specifies.

The theorems take the documented behaviour of the Solana and Rust library functions the pool calls as given, and the withdrawal case of the sequence theorem is the part still in progress.

### Copied proofs

Proofs are uploaded to the chain before the payment settles, so anyone can copy one, and the relayer holds a copy by design. The protocol is designed so that a copied proof cannot send the money to a different destination. The verifier hashes all the details of a payment, which are the nullifier of the note being spent, the destination, the fee and the pool, and it uses that hash to choose the random checks the proof must pass.

If someone changes the destination, the checks change too. To pass the new checks using only the copied proof, 22 randomly chosen positions would all have to land among the few hundred positions the original proof happened to reveal, out of 262,144. The chance of that is about 2^-220 per try.

Part of this is machine-checked. In a simplified setting where every watched proof is for one fixed test statement, watching proofs is proved not to help an attacker forge. The theorem that a copy of a real payment cannot be redirected comes next.

## What was hard

Five parts of this work were harder than the rest, and they are the parts I would point a reader to first.

**Fitting the verifier into one transaction.** Solana allows a transaction 1.4 million compute units, and a STARK verifier normally needs far more than that. An earlier design of Aspis needed two transactions, with a checkpoint written between them, which meant a payment could be half verified. The current verifier does everything in one transaction, using about 1.25 million units. Getting there took a field with the cheapest possible arithmetic and a proof with only 22 queries.

**Tying the deployed verifier's Rust to the model.** A soundness proof about a mathematical model says nothing about a program until the two are connected. The verifier's Rust was translated into Lean mechanically, and a theorem whose proof draws on about two thousand Lean modules shows that whenever the translated code accepts a proof, the model accepts it too, apart from a rare event. The theorem holds for the verifier program that ran on devnet in November, and it is checked in the same build as the soundness theorem.

**Reaching 100 bits with 22 queries and no proof-of-work.** Fewer queries make a proof cheaper to verify and weaker. Many STARK systems recover the lost security in one of two ways. Some add proof-of-work, which makes each forgery attempt expensive. Others state their security under a conjecture about error-correcting codes that is widely believed and not proved. Aspis does neither. At its parameters a cheating prover's committed word can be close to several valid codewords at once, so the usual analysis, which assumes it is close to only one, does not apply. The soundness proof instead bounds how many codewords can be close, and then counts the bad challenges for every one of them. The result is a proved 100 bits, with no conjecture about codes and no proof-of-work.

**Proving privacy for the prover as it really behaves.** A textbook zero-knowledge proof is about an idealised prover. The real prover checks its own work, sometimes rejects an attempt and starts again with new randomness, and which attempt succeeded is visible on chain. The privacy theorem covers all of that. Checking the theorem against a real payment also turned out to matter. An earlier version of the theorem required a condition that looked harmless, and the check showed that the real payment being checked did not meet it at one particular challenge value. The condition was restated, the proof was repaired, and the correction is recorded in this repository.

**Doing it in Lean, at this size.** The proofs are about seven thousand Lean modules. Some steps are finite checks that are too large for Lean to evaluate in one piece, such as checking every constraint on all 1,024 rows of a real payment's trace. For those the Rust code exports the data, and Lean checks it in small pieces, using a lemma that is proved once and then applied to each row. The soundness theorem also had to be proved for an attacker who submits many proofs and learns from each verdict. A bound for a single proof gives this only with a loss of a factor of k, and the theorem proved here is additive, (Q + k)/2^100.

## How the proofs connect to the code

The soundness and privacy theorems are proved about models. A model is a description of the verifier or the prover written in Lean's own language, while the programs that actually run are written in Rust. A theorem about a model becomes a theorem about the running code only when a second theorem connects the two.

For the verifier, that second theorem is proved. Charon and Aeneas translate the verifier's Rust into Lean, and the theorem says that if the Rust entry point of the verifier that ran on devnet in November accepts a proof, the model accepts it too, apart from a rare event that the soundness bound already counts. It assumes six documented behaviours of Rust's standard library and that the SHA-256 the program calls is the hash function, and it is compiled in the same build as the other theorems. The same theorem is proved for the relayer version, which is the verifier on devnet now, and it is in the published build. That proof is about the Lean translation of the relayer verifier, and the Rust source it was translated from is not yet in this repository.

For the prover, the same connection is in progress. The prover's Rust has been translated into Lean, and the proofs that each function computes what its model specifies have started. Until they are finished, the privacy theorem is a statement about the model of the prover. The pool program does not need this step, because its theorems were proved about the translated code from the start.

The verifier programs on devnet cannot be changed by anyone. The verifier that ran on devnet in November can be rebuilt byte for byte from the source in this repository. The Rust source of the relayer version, which is on devnet now, has not been published yet. Its proofs are in the build, and the source will follow. The pool program can still be changed by one project key while development goes on, and it will be locked when development is finished.

## What is left, hardest first

The goal is at least 100 bits of security for everything on the path of a real payment. The remaining work is listed in the order I expect it to be difficult, with the reason for each.

**Matching the prover's Rust to its model.** This is the largest piece. For the verifier the match is proved, both for the one that ran on devnet in November and for the relayer version, which is the one on devnet now. The prover is about two and a half thousand functions in its translated form, and each one needs a proof that it computes what its model specifies. It is also the place where real differences are found. The work so far has found two. For one particular pair of challenge values, which occurs with probability about 2^-248, the Rust prover refuses and retries where its model continues. In the relayer version, the Rust code that validates a payment's statement did not check that the fee is below 2^30, which the model required. The verifier checked it at a later step, so nothing was unsafe, and the check has been added. Until this work is finished, the soundness and privacy theorems are statements about models.

**A copied proof of a real payment.** The soundness theorem gives the attacker no proofs to copy. What is machine-checked so far is that watching proofs of one fixed test statement does not help an attacker forge. Proving it for real payments needs a different kind of theorem, in which the attacker watches honest users and chooses which payments to watch. I regard this as the hardest mathematics left.

**Privacy across many payments.** The current theorem is about one payment. A wallet makes many, and an observer can compare them. The step from one payment to many is hard here because the simulation of each payment has to stay consistent with everything the observer has already learned from the hash function. The general argument is proved, and applying it to Aspis is in progress. The same theorem will cover the salts that hide the unopened positions of a proof, so those need no separate result.

**Completeness.** The proof needs facts about the prover that the Rust-matching work supplies, and it needs bounds on how often the prover rejects one of its own attempts. The bounds are the hard part. In testing the prover rejected one attempt in about four hundred. The rejection came from one of its guards, on an attempt that the slower full check would have accepted, so the guard is stricter than it needs to be and its rejection rate is what the bound has to capture.

**The relayer's fee.** The relayer is built and runs on devnet. It adds a fee to every payment. The soundness and privacy proofs were written before the fee existed, so they were redone with the fee included, and that is finished for one payment: the soundness theorem, the one-payment privacy theorem and its simulation are in the published build with the fee, and the check of the privacy theorem's conditions was repeated on a payment that carries a fee. The theorems that are still to come, for many payments and for copied proofs, are being written with the fee from the start.

**The extractor's running time.** The soundness proof works by reading the note's secret back out of the attacker's own hash queries. We have not yet proven a bound on the running time.

An independent audit comes before Aspis holds real funds.

## Earlier versions

An earlier version of Aspis verified a private spend on Solana mainnet in July 2026. Its verifier checked a 75,358-byte proof, advanced the pool and marked the nullifier spent, all in one finalized transaction of 1,334,452 compute units: [`EJviPgF…R3vJ2fE`](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta). The record of that run is in [`docs/v5-mainnet-demo.md`](docs/v5-mainnet-demo.md), with its release bundle and an archive of the RPC responses under [`release/`](release/), the papers on the earlier versions are under [`paper/`](paper/), and their full source trees are kept under the repository's release tags.

## Rebuilding and where to look

Every theorem described on this page can be rebuilt. The recipe in `artefact/build/base/` rebuilds Lean, Mathlib and the Aeneas library at their pinned versions. The recipe in `artefact/build/unified/` then compiles every project module against them, from the sources listed in `artefact/selection/SELECTION.tsv`.

The soundness theorem is stated and explained in [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md). The privacy theorem, its assumptions and the check against a real payment are described in [`evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md`](evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md). The Rust workspace under `crates/`, `programs/` and `xtask/` is the source code that the proofs refer to. Corrections to earlier statements are recorded in `docs/research/future-version/refine/LANDING-CORRECTIONS.md`.

## About

I built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
