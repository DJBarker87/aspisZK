# Aspis ZK

Aspis is a private payment system for Solana, built as a shielded pool. SOL or tokens are deposited into a shared pool, and from then on they can be paid privately without revealing which funds were spent, how much moved or who received it, or withdrawn to any account. A payment is authorised by a zero-knowledge proof generated on the user's device, a Circle STARK over the Mersenne field M31 (p = 2^31 − 1), and a Solana program verifies that proof natively in a single transaction. The proof is 55,815 bytes, and the transaction that verifies it and settles the payment uses about 1.27 million of the 1.4 million compute units that Solana allows. The proof system is transparent and relies only on hash functions, which are SHA-256 for the transcript and the Merkle trees and Poseidon2 over M31 inside the statement. There is no trusted setup and no pairing-based wrapper around the proof.

The security analysis is machine-checked in Lean 4, in one build of more than nine thousand modules on top of Mathlib. Knowledge soundness is proved at 100 bits of classical security in the random-oracle model. An adversary that makes Q hash queries and adaptively submits k proofs gets a payment accepted, without an extractor recovering a valid spend from its queries, with probability at most (Q + k)/2^100. The full bound is sharper, at about 2^-105 for each hash query, and it uses no proof-of-work.

Privacy is proved at the same level, for one payment and for many. In the theorem for many payments, an adversary watches proofs of honest payments from a list that is fixed in advance, and it chooses as it goes which payment is proved next. If it makes q hash queries, submits k proofs, sees n honest proofs and has p proofs made for payments of its own, then its advantage in distinguishing the prover from a simulation computed without any of the payments' secrets is at most (q + k + n + p)/2^100. A third theorem covers copied proofs. An adversary who has watched honest proofs gets a changed payment accepted, spending the same note as one of the honest payments, with probability at most (work + submissions + honest proofs)/2^101, plus the probability that one explicit attacker computes a spending secret from public data, which has no number yet.

The pool program that holds the funds is translated from Rust into Lean with Charon and Aeneas, and Lean proves custody theorems about the translated program, for pools of tokens and for pools of SOL. The verifier's Rust code is translated in the same way, and the soundness theorem is also proved for the translated verifier. For the prover, the way the Rust code draws its random numbers, its sumcheck and its checks on its own work have been proved to match the model, and the theorem that covers one whole payment attempt is in progress. Completeness is partly proved. The sections below go through a payment step by step and then through each theorem, with the exact bounds.

## How a payment works

A user starts with a deposit. A deposit is an ordinary Solana transaction that transfers SOL or a token into the pool, and in return the pool records a note for the user. A note is a private record that states how much it is worth and which key owns it. Amounts are counted in thousandths, so the smallest amount a note can hold is 0.001 SOL, or 0.001 of a token. The pool does not store the note itself. It stores a commitment, which is a hash of the note. Nobody can work out a note from its hash, and nobody can later claim that the hash belongs to a different note. Deposits and withdrawals are public, so anyone can see how much went in and how much came out, and everything between the two is hidden.

To make a payment, the wallet selects one of the user's notes and computes a proof about it. The proof establishes four things without revealing the note. The note is in the pool, the user holds its key, the note has not been spent already, and value is conserved, which means the note is worth exactly the payment plus the fee plus the change. Computing the proof takes about nine seconds in Chrome on a recent laptop.

The wallet does not send the payment to Solana itself. It sends the proof to a relayer, and the relayer submits every transaction and pays the Solana fees. Because the relayer sends every transaction, the user's own Solana account does not appear on the payment and signs nothing. The relayer charges a fee for the service, in the same SOL or token that the payment uses. The verifier hashes the fee, the account it is paid to, the amount and the recipient together with the other details of the payment, and it uses that hash to choose the random checks the proof must pass. If a relayer changed any of those values, the verifier would choose different checks, and the proof was not computed to pass those. The section on copied proofs below gives the numbers and says how much of this argument is machine-checked. A relayer can refuse to send a payment, and in that case the wallet sends it through a different relayer.

The proof is 55,815 bytes, which is more than one Solana transaction can hold, so the relayer first uploads it to a temporary account in fifteen pieces. One transaction then verifies the proof and settles the payment. Verification and settlement together use about 1.27 million of the 1.4 million compute units that Solana allows a transaction. After the verifier has accepted the proof, the pool performs four actions.

- It records the nullifier of the spent note. A nullifier is a serial number derived from a note and its key. It stays secret until the note is spent, and it does not reveal which note it belongs to. The pool rejects a payment whose nullifier it has already recorded, so no note can be spent twice.
- It creates a note for the change and, for a transfer, a note for the recipient.
- It pays the relayer its fee out of the spent note.
- For a withdrawal, it transfers the SOL or tokens out of the pool.

Settlement is atomic, which means the transaction performs all of these actions or none of them. The same transaction delivers the recipient's note to them as a message encrypted with X25519, which only the recipient's key can decrypt. A hash of that message is part of the payment's statement, and the pool rejects a delivered message that does not match it. A complete payment is eighteen transactions, and the relayer sends all of them.

### Why a Circle STARK over M31

The proof system was chosen so that verification fits in one transaction. A STARK does its arithmetic in a finite field, and most of the cost of verifying a proof is the cost of that arithmetic. In M31 a number fits in one 32-bit machine word. The product of two such numbers has up to 62 bits and has to be reduced modulo p, and for most primes that needs a division. For p = 2^31 − 1 it does not, because 2^31 leaves remainder 1 when divided by p, so a product h·2^31 + l is congruent to h + l. The reduction is one shift to separate the two halves, one addition, and at most one subtraction of p. Because each multiplication is this cheap, the verifier uses fewer compute units than Solana allows one transaction.

A STARK also needs large sets of evaluation points whose size is a power of two. The nonzero elements of M31 form a group of size 2^31 − 2, which is divisible by 2 only once, so that group has no large subgroups of power-of-two size. The circle x^2 + y^2 = 1 over M31 has exactly 2^31 points, so Aspis takes its evaluation points from the circle, and that is what the name Circle STARK refers to. A field of two billion elements is also too small for the verifier's random challenges, because a cheating prover could guess them, so the challenges are drawn from larger fields built on top of M31, with about 2^124 and 2^248 elements.

## What is proved

Lean checks all the theorems on this page together, in one build of more than nine thousand modules and for one fixed version of the code. They are the soundness theorem, the privacy theorems for one payment and for many, the theorem on copied proofs, and the theorems about the pool and the verifier's Rust code. Anyone can repeat that build from this repository.

### Soundness: nobody can forge a payment

If the verifier accepts a payment, then except with the small probability given below, the person who made it really did hold a note and the key to it. That is what soundness means here.

The theorem is about an attacker who wants a payment accepted without holding a valid note. The attacker can do anything it likes. It can submit one forged proof after another, and it sees whether each one was accepted before it chooses the next. It works from scratch and is not given other people's proofs, and the case of an attacker who copies proofs from the chain is treated in the section on copied proofs. The only limit is how much work it does, and work is counted in two numbers. Q is how many hash queries the attacker makes, and k is how many proofs it submits. The theorem says the attacker succeeds with probability at most

    (Q + k) / 2^100

In plain language, each hash query and each submitted proof gives the attacker at most one chance in 2^100, and 2^100 is about a million million million million million. Suppose an attacker computed a billion billion hashes (2^60) and submitted a million forged proofs. It would still succeed less than once in a trillion tries. This is what 100 bits of security means.

The proof works by showing that an attacker who succeeds must already know a valid note. Lean constructs a procedure, called an extractor, that looks at the hash queries the attacker made and reads a note and its key out of them. When a payment is accepted, the extractor finds a note under the tree root that the payment's statement names, the key that owns the note, and amounts that add up. The bound above is the probability that the verifier accepts a payment and the extractor fails. The pool program checks separately that the tree root is one of the pool's own past roots. The amounts add up as whole numbers, each below 2^30, so nobody can create tokens by making a sum wrap around. The relayer's fee is included, so the note that is spent is worth exactly the payment plus the fee plus the change.

That bound is a rounded form. The theorem behind it counts each part of the protocol separately. Write N = Q + 1,111·(k + 1) for all the hashes computed in the attack, including the verifier's. Then the probability is at most

    12·N^2/2^256 + Q·C + k·V + k/2^126

The first term is the chance that two hashes collide. In the second term, C is the most that one of the attacker's hash queries can contribute. The answer to a query becomes a random challenge in the proof, and C is the largest probability that such a challenge lets a false claim pass. It is about 0.906/2^105. In the third term, V is the same quantity for the challenges that the verifier computes while it checks one submission, and it is at most 0.151/2^100. The last term is the chance that the extractor stops without an answer. One hash query is therefore worth about one chance in 2^105, which is more than thirty times less than the rounded bound allows, and one submitted proof is worth less than a sixth of a chance in 2^100.

Of the results on this page, this is the one I consider most settled. [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md) explains the theorem in more detail.

The figure does not rely on proof-of-work. Some systems reach their security level partly through proof-of-work, which makes each attempt expensive for the attacker. Aspis reaches 100 bits without proof-of-work. The hash function is treated as a random function, which is the standard assumption in security proofs of hash-based proof systems, and apart from that the proof uses only Lean's three standard axioms.

### Privacy: what a payment reveals

A payment publishes a proof and a few other values on chain, and the privacy question is whether any of that data tells an observer something about the note, the amount or the recipient.

Lean constructs a simulation of the data a payment publishes. The simulation is computed from the payment's public statement and from the wallet's own bookkeeping (which attempts it has already used, and the hash answers seen so far), and from nothing about the note, the amount, the recipient or the keys. The theorem bounds how well an observer can distinguish a real payment's data from the simulated data. The observer's only limit is the number of hash queries it makes, which is Q1 before the payment appears and Q2 afterwards. The quantity bounded is the observer's advantage, which is the difference between the probabilities that it answers "real" when shown the real data and when shown the simulated data, and it is at most

    Q1/2^186 + (Q2 + 1,256)/2^159 + 2^-108 + 2^-200 + 56/2^190

This is always below (Q1 + Q2 + 1)/2^100, and for an observer who computes no hashes it is about 2^-108. In plain language, an observer learns almost exactly as much from a real payment as from the simulation. Each hash query improves the observer's advantage by at most one part in 2^100, so a billion billion hash queries would give an advantage of less than one in a trillion. Because the simulation uses no secrets, two payments with the same public statement, made from the same wallet state, cannot be told apart, whatever notes, amounts and recipients lie behind them, except with advantage at most twice the bound above.

The first two terms of the formula are the chance that the observer guesses one of the prover's hidden values by hashing. The third term is the chance that a random challenge lands on a degenerate value. The fourth is the chance that two unrelated hash inputs collide by accident, and the fifth is the chance that two of the wallet's keys coincide.

Sometimes the prover rejects its own first attempt and tries again with new randomness. It can do this up to eight times, and the theorem covers every attempt, including the rejected ones. The theorem applies to payments that meet certain conditions, so those conditions were checked in Lean against a real payment, one that was made on devnet through the relayer and carries its fee. All of them hold, across every one of the 1,024 rows of that payment's data. The Rust prover exports the data, and a script checks that the exported bytes are the ones Lean reasons about.

The theorem makes two assumptions beyond the random hash function. The wallet's random numbers must really be random, so the keys and seeds it draws for each attempt have to be unpredictable and independent of each other. The check against the real payment also assumes three facts about the machine and Rust's standard library, namely the word size and the documented behaviour of two library functions.

A wallet makes many payments, and an observer can compare them, so a second theorem covers many payments together. It starts from a list of honest payments, with their secrets, that is fixed before the attack begins. The list can be as long as you like, as long as no two payments on it have the same public data. The attacker then chooses which payment is proved first and sees the proof. After every proof it chooses which payment is proved next, and it can ask for a new proof of a payment it has already seen, up to 2^20 honest proofs in all. During the attack it can also compute hashes, submit proofs to the verifier, and have proofs made for payments of its own.

Lean again constructs a simulation, and this time the simulation receives only the public data of the honest payments. The attacker sees either proofs from the prover or proofs from the simulation, and it has to tell which. Let q be the number of hash queries it makes, k the number of proofs it submits, n the number of honest proofs it sees, and p the number of proofs made for its own payments. Its advantage is at most

    (q + k + n + p) / 2^100

Each hash query, each submitted proof and each proof it sees or asks for therefore adds at most one part in 2^100. An attacker who computes a billion billion hashes (2^60), watches a million honest proofs and submits a million proofs of its own still has an advantage of less than one in a trillion. The theorem also covers the checks that the prover makes on its own work before it publishes a proof. Lean applies the theorem to two concrete payments, each with a relayer's fee, which shows that its conditions can be met. The theorem makes the same assumptions as the theorem for one payment, and it takes the documented behaviour of a few more functions of Rust's standard library as given.

The theorem bounds what the proofs reveal beyond the public data of a payment. Some things are public by design, namely the amount and the recipient of a withdrawal, the relayer's fee and the time of the payment. If you deposit an unusual amount and withdraw the same amount later, an observer can guess that the two belong together. The contents of the payments are fixed before the attack begins, so a payment whose contents you decide after looking at earlier proofs is outside the theorem.

### Completeness: honest payments are accepted

A verifier that rejected every payment would satisfy the soundness theorem, so a third property has to be proved as well. It says that when an honest user makes a payment from a valid note, the verifier accepts it, and it is called completeness.

Completeness is the newest part of the work. The verifier does two kinds of checking. It opens a set of positions in the proof and checks them against Merkle trees, and it checks arithmetic relations between the opened values. Both kinds are proved to pass for every honest payment and every hash function, from a short list of facts about how the prover writes the proof and how the verifier reads it. Those facts are being proved now, as part of matching the prover's Rust to its model, and the completeness proof joins the main build when they are done. The verifier's choice of positions to open fails with probability at most 2^-454.

In a test run of 400 honest proofs, 399 succeeded at the first attempt and one at the second.

### Custody: the pool program

The pool program holds the deposited tokens or SOL. It is written in Rust, and two tools called Charon and Aeneas translate that Rust into Lean, so the theorems about the pool are theorems about the program's own Rust code.

The main theorem is about sequences of pool transactions. It covers deposits, withdrawals, private transfers and the relayer's fee, for pools of tokens and for pools of SOL. For each kind of transaction it states the conditions under which that kind executes, and it proves that over any sequence of those transactions funds leave the pool's vault only through payments that the pool itself records. In numbers, what the vault held at the start plus everything deposited is never more than what it holds at the end plus everything it paid out. Each kind of instruction is also proved, for a single execution, to transfer exactly the amounts it specifies.

For a SOL pool, the vault is an account that is owned by the pool program and holds lamports directly. Outsiders can add SOL to that account and cannot remove any, and the account always retains the minimum balance that Solana requires.

The theorems take the documented behaviour of the Solana and Rust library functions the pool calls as given.

### Copied proofs

Proofs are uploaded to the chain before the payment settles, so anyone can copy one, and the relayer holds a copy by design. The protocol is designed so that a copied proof cannot send the money to a different destination. The verifier hashes all the details of a payment, which are the nullifier of the note being spent, the destination, the fee and the pool, and it uses that hash to choose the random checks the proof must pass.

If someone changes the destination, the checks change too. To pass the new checks using only the copied proof, 22 randomly chosen positions would all have to land among the few hundred positions the original proof happened to reveal, out of 262,144. The chance of that is about 2^-220 per try.

An attacker does not have to reuse the copied proof as it is. It could change the proof, or combine several proofs, and it could change the recipient, the amount or any other public detail. A theorem about the models of the prover and the verifier covers all of these attacks. It starts from a list of up to 2^20 honest payments with different public data, fixed with their secrets before the attack begins. The attacker chooses which of them are proved, how often and in what order, up to 2^20 honest proofs in all, and it sees every proof. It succeeds if the verifier accepts a payment that no honest user made and that spends the same note as one of the honest payments. If work is the number of hash queries the attacker makes, the probability of that is at most

    (work + submissions + honest proofs) / 2^101

plus one more term. The proof constructs an explicit attacker who sees only the public data of the payments, and the extra term is the probability that this attacker computes the secret that spends a note. That term has no number yet. It gets one when we have proved a bound on this attacker's running time, under the assumption that nobody can compute a nullifier's secret from its hash.

The same bound holds on average when the list of payments is itself drawn at random, as long as the attacker and the simulation depend only on the public details of the payments. The notes' secrets have to be random for the bound to be useful, because otherwise the extra term can be large. An attacker who also has the honest prover make proofs for payments of its own is not covered yet.

## What was hard

Five parts of this work were harder than the rest, and they are the parts I would point a reader to first.

**Fitting the verifier into one transaction.** Solana allows a transaction 1.4 million compute units, and a STARK verifier normally needs far more than that. An earlier design of Aspis needed two transactions, with a checkpoint written between them, which meant a payment could be half verified. The current version verifies the proof and settles the payment in one transaction, using about 1.27 million units. Getting there took a field with the cheapest possible arithmetic and a proof with only 22 queries.

**Tying the deployed verifier's Rust to the model.** A soundness proof about a mathematical model says nothing about a program until the two are connected. The verifier's Rust was translated into Lean mechanically, and a theorem shows that whenever the translated code accepts a proof, the model accepts it too, apart from a rare event. The theorem holds for the verifier program that is on devnet now. Together with the soundness theorem it gives a bound for an attacker who submits its proofs to the translated Rust code. The proof of that bound draws on about three and a half thousand Lean modules, and the next section states it.

**Reaching 100 bits with 22 queries and no proof-of-work.** Fewer queries make a proof cheaper to verify and weaker. Many STARK systems recover the lost security in one of two ways. Some add proof-of-work, which makes each forgery attempt expensive. Others state their security under a conjecture about error-correcting codes that is widely believed and not proved. Aspis does neither. At its parameters a cheating prover's committed word can be close to several valid codewords at once, so the usual analysis, which assumes it is close to only one, does not apply. The soundness proof instead bounds how many codewords can be close, and then counts the bad challenges for every one of them. The result is a proved 100 bits, with no conjecture about codes and no proof-of-work.

**Proving privacy for the prover as it really behaves.** A textbook zero-knowledge proof is about an idealised prover. The real prover checks its own work, sometimes rejects an attempt and starts again with new randomness, and which attempt succeeded is visible on chain. The privacy theorem covers all of that. Checking the theorem against a real payment also turned out to matter. An earlier version of the theorem required a condition that looked harmless, and the check showed that the real payment being checked did not meet it at one particular challenge value. The condition was restated, the proof was repaired, and the correction is recorded in this repository. The step from one payment to many was hard for a different reason. The simulation of each payment changes some answers of the hash function, and every later simulation has to stay consistent with everything the attacker has already seen.

**Doing it in Lean, at this size.** The proofs are more than nine thousand Lean modules. Some steps are finite checks that are too large for Lean to evaluate in one piece, such as checking every constraint on all 1,024 rows of a real payment's trace. For those the Rust code exports the data, and Lean checks it in small pieces, using a lemma that is proved once and then applied to each row. The soundness theorem also had to be proved for an attacker who submits many proofs and learns from each verdict. A bound for a single proof gives this only with a loss of a factor of k, and the theorem proved here is additive, (Q + k)/2^100.

## How the proofs connect to the code

The soundness, privacy and copied-proof theorems are proved about models. A model is a description of the verifier or the prover written in Lean's own language, while the programs that actually run are written in Rust. A theorem about a model becomes a theorem about the running code only when a second theorem connects the two.

For the verifier, that second theorem is proved. Charon and Aeneas translate the verifier's Rust into Lean, and whenever the translated code accepts a proof, the model accepts it too, apart from a rare event. Combined with the soundness theorem, this gives a bound for the translated Rust verifier itself. An attacker makes up to Q hash queries and submits up to k proofs, each one chosen after it has seen the earlier verdicts. The probability that the verifier accepts a proof from which the extractor does not obtain a valid spend is at most

    (Q + k) / 2^100 + 6·(Q + 1111·k)^2 / 2^256

The second term is the chance that two of the hashes collide, because the verifier computes up to 1,111 hashes for each proof it checks. The proof assumes six documented behaviours of Rust's standard library, and it treats SHA-256 as a random function. Lean also constructs an example that the translated verifier accepts, with a payment, the accounts it needs and a hash function made for the example. The example takes the documented behaviour of the Solana and Rust functions it calls as given.

For the prover, the same connection is in progress. The prover's Rust has been translated into Lean. The way the code draws its random numbers, its sumcheck and its checks on its own work have been proved to match the model. The theorem that covers one whole payment attempt is in progress, and until it is proved the privacy theorems and the theorem on copied proofs are statements about the model of the prover. The theorem on copied proofs also still has to be joined to the verifier's Rust. The pool program does not need this step, because its theorems were proved about the translated code from the start.

This repository contains the Rust source of the verifier, the pool and the prover that the proofs refer to. Nobody can change the verifier on devnet, and anyone can rebuild it byte for byte from that source. The pool program can still be changed by one project key while development goes on, and it will be locked when development is finished.

## What is left, hardest first

The goal is at least 100 bits of security for everything on the path of a real payment. The remaining work is listed in the order I expect it to be difficult, with the reason for each.

**Joining the prover's Rust to its model.** This is the largest piece. For the verifier the match is proved. The prover is about two and a half thousand functions in its translated form. Each stage of an attempt has to be proved to compute the same values as the model, and one theorem has to join the stages into a whole payment attempt, with its retries and every way in which the attempt can fail. It is also the place where real differences are found. The work so far has found two. For one particular pair of challenge values, which occurs with probability about 2^-248, the Rust prover refuses and retries where its model continues. In the relayer version, the Rust code that validates a payment's statement did not check that the fee is below 2^30, which the model required. The verifier checked it at a later step, so nothing was unsafe, and the check has been added.

**Running times.** The soundness proof works by reading the note's secret back out of the attacker's own hash queries, and the theorem on copied proofs constructs an attacker who looks for a spending secret in public data. We have not yet proved a bound on the running time of either procedure. With such bounds, and the assumption that nobody can compute a nullifier's secret from its hash, the theorem on copied proofs would have a number for its last term.

**Completeness.** The proof needs facts about the prover that the Rust-matching work supplies, and it needs bounds on how often the prover rejects one of its own attempts. The bounds are the hard part. In testing the prover rejected one attempt in about four hundred. The rejection came from one of its guards, on an attempt that the slower full check would have accepted, so the guard is stricter than it needs to be and its rejection rate is what the bound has to capture.

An independent audit comes before Aspis holds real funds.

## Earlier versions

An earlier version of Aspis verified a private spend on Solana mainnet in July 2026. Its verifier checked a 75,358-byte proof, advanced the pool and marked the nullifier spent, all in one finalized transaction of 1,334,452 compute units: [`EJviPgF…R3vJ2fE`](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta). The record of that run is in [`docs/v5-mainnet-demo.md`](docs/v5-mainnet-demo.md), with its release bundle and an archive of the RPC responses under [`release/`](release/), the papers on the earlier versions are under [`paper/`](paper/), and their full source trees are kept under the repository's release tags.

## Rebuilding and where to look

Every theorem described on this page can be rebuilt. The recipe in `artefact/build/base/` rebuilds Lean, Mathlib and the Aeneas library at their pinned versions. The recipe in `artefact/build/unified/` then compiles every project module against them, from the sources listed in `artefact/selection/SELECTION.tsv`. The script `artefact/build/programs/build-programs.sh` builds the four Solana programs and compares them with the expected hashes.

The soundness theorem is stated and explained in [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md). The privacy theorems, their assumptions and the check against a real payment are described in [`evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md`](evidence/pv-ptheory-20261118/artefact/PRIVACY-CLAIMS-AND-GAPS.md). The Rust workspace under `crates/`, `programs/` and `xtask/` is the source code that the proofs refer to. Corrections to earlier statements are recorded in `docs/research/future-version/refine/LANDING-CORRECTIONS.md`.

## About

I built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
