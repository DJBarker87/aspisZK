# Aspis ZK

Aspis verifies a Circle STARK directly in a Solana program, in one transaction, with no Groth16 wrapper and no trusted setup.

The verifying transaction also settles a private payment from a shielded pool for SOL and SPL tokens, all inside Solana's limit of 1.4 million compute units. Lean 4 proves 100-bit knowledge soundness for the Rust verifier that runs on chain, with no proof-of-work and no conjectures, and zero-knowledge with 100-bit privacy for the Rust prover that runs in the browser. A whole payment takes under 20 seconds on devnet, from the start of proof generation in the browser to settlement on chain.

| | |
| :--- | :--- |
| **Proof system** | Circle STARK over M31 (`p = 2^31 − 1`), 22 queries, 55,815 bytes, computed in about five and a half seconds in Chrome |
| **On-chain verification** | Direct in a Solana program; one atomic transaction verifies the proof and settles the payment in about 1.27M of 1.4M compute units |
| **Speed** | Under 20 seconds for a whole payment on devnet, from proof generation in the browser to settlement on chain |
| **Setup and hashes** | Transparent, with no setup ceremony and no Groth16 wrapper; SHA-256 and Poseidon2 |
| **Soundness** | 100-bit knowledge soundness in the random-oracle model, `(Q + k)/2^100`, with no proof-of-work, proved in Lean 4 for the translated Rust verifier |
| **Zero-knowledge** | Honest-verifier zero-knowledge proved in Lean, with the masked algebraic part of every proof simulated exactly |
| **Privacy** | 100-bit simulation bound across many payments, `(q + k + n + p)/2^100`, proved for the translated Rust prover that the browser runs |
| **Notes** | Encrypted to the recipient with X-Wing (X25519 with post-quantum ML-KEM-768) |
| **Formal verification** | Lean 4 on Mathlib, more than ten thousand modules compiled from source against one frozen version of the code |


## Try it

An explanation of how Aspis works, with a short film, is at [aspis.djbmaths.uk](https://aspis.djbmaths.uk/).

The payment page at [aspis.djbmaths.uk/demo](https://aspis.djbmaths.uk/demo/) runs on Solana devnet and has so far been tested with the Solflare wallet. A deposit, a private payment and a withdrawal each prove in the browser and settle in one transaction. To time the prover on a local machine:

    cargo run --release -p aspis-r1-cost-probe --example mute_timing_quick --features prover,release-quick

The command proves a transfer and a withdrawal three times each and prints the time of each proof.

## Verifying a STARK in one Solana transaction

Most of the work in verifying a STARK is finite-field arithmetic, so I chose a field in which that arithmetic is cheap. Every element of M31 fits in one 32-bit machine word, and because 2^31 leaves remainder 1 when divided by p, a 62-bit product h·2^31 + l is congruent to h + l modulo p, so the verifier reduces a product with a shift, an addition and at most one subtraction of p. A STARK also needs evaluation domains whose sizes are large powers of two. The nonzero elements of M31 have no large power-of-two subgroups, but the circle x^2 + y^2 = 1 has exactly 2^31 points over M31, and a Circle STARK takes evaluation domains from the circle. The verifier draws random challenges from extension fields of roughly 2^124 and 2^248 elements and opens 22 positions out of 262,144. Lean proves 100 bits of soundness at 22 queries with no proof-of-work and without assuming any conjecture about error-correcting codes. The proof system needs only two hash functions, SHA-256 for the transcript and the Merkle trees and Poseidon2 over M31 inside the payment statement.

A 55,815-byte proof does not fit in one Solana transaction, so a relayer uploads the proof to a temporary account in fifteen pieces, and then one transaction verifies the proof and settles the payment. Solana runs the verifying transaction atomically, so either the verifier accepts the proof and the pool settles the whole payment, or nothing changes. The verifier checks one statement, that a payment from the Aspis pool is valid. Nobody can alter the verifier deployed on devnet, and anyone can rebuild the deployed verifier byte for byte from this repository. In July 2026 an earlier version verified a 75,358-byte proof and settled a private spend on Solana mainnet in a single transaction of 1,334,452 compute units, which is [on the explorer](https://explorer.solana.com/tx/EJviPgF12i9iK2CveVaQSMeFQqDMFPQ1iPRUYEwNQE3zGquTUZNJXPZEENorcQtsnQj1orFmH1TPsgdbR3vJ2fE?cluster=mainnet-beta).

## The payment system

The proof authorises a payment from a shielded pool for SOL and SPL tokens. When you deposit, the pool adds a commitment to the pool's Merkle tree, where a commitment is a Poseidon2 hash of a private note that records an amount, an asset, a random salt and the public key that owns the note. To pay someone, your wallet picks one of your notes and computes the proof in your browser. The proof shows, without revealing the note, that the note's commitment is in the pool's tree, that you hold the note's secret key, that the note is worth the payment plus the relayer's fee plus your change, and that you computed the note's nullifier correctly. A nullifier is a serial number that your wallet gets by hashing the note's secret key and salt, and the pool records every spent nullifier and rejects a payment whose nullifier is already recorded, so nobody can spend a note twice.

A relayer submits the transactions, pays the Solana network fees and takes a fee out of the note you spend, so your Solana address never appears on a payment. The verifier chooses the 22 positions to open by hashing the recipient, the amount and the fee with the rest of the payment details, so if a relayer altered the recipient, the amount or the fee, the verifier would open different positions and reject the proof. Your wallet encrypts the recipient's note with X-Wing, which runs X25519 and the post-quantum scheme ML-KEM-768 together, and the pool delivers the encrypted note in the settling transaction. Anyone can see a deposit or a withdrawal, but when you pay someone inside the pool, nobody watching the chain can see which note you spent, how much you paid or who you paid.

## What Lean proves

Lean 4 checks the theorems below in one build of more than ten thousand modules on top of Mathlib, against one frozen version of the code, and anyone can reproduce the build from this repository. Charon and Aeneas translate the Rust code of the verifier, the prover and the pool program into Lean, so each theorem is about the code that runs. The theorems treat SHA-256 as a random function and assume the documented behaviour of the library functions that the code calls.

### Soundness

Soundness means that nobody can spend funds they do not hold. In the theorem an attacker makes Q hash queries and submits k proofs one after another, and the attacker learns whether the verifier accepted each proof before choosing the next proof. Lean constructs an extractor, a procedure that reads the attacker's hash queries and recovers a spend witness, and a spend witness is a note under the tree root named in the payment with the note's secret key. The probability that the translated Rust verifier accepts a proof from which the extractor fails to recover a witness is at most

    (Q + k) / 2^100 + 6·(Q + 1111·k)^2 / 2^256

where the second term is the chance of a SHA-256 collision. An attacker who computed 2^60 hashes and submitted a million forged proofs would succeed less than once in a trillion attempts. I go through the theorem in full in [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md).

### Zero-knowledge and privacy

Privacy means that someone who reads the published proofs cannot work out which note was spent, how much moved or who was paid. The theorem is about the Rust prover that runs in the browser. An attacker watches n honest proofs from a list of payments fixed in advance and chooses after each proof which payment on the list is proved next, while the attacker also makes q hash queries, submits k proofs to the verifier and asks for p proofs of the attacker's own payments. Lean builds a simulation that receives only the public data of the honest payments, and the attacker's advantage in telling the Rust prover from the simulation is at most

    (q + k + n + p) / 2^100

The proof system is honest-verifier zero-knowledge, and Lean proves the property for the Rust prover at every random challenge. A simulator that sees only the public data reproduces the masked algebraic part of every proof exactly, so the only terms in the bound come from SHA-256 and from the wallet's random keys. The theorem assumes that the wallet's random keys and seeds are unpredictable and independent of one another, and the full statement is in [`docs/privacy/PRIVACY-CLAIMS-AND-GAPS.md`](docs/privacy/PRIVACY-CLAIMS-AND-GAPS.md).

### Copied proofs

A proof is public before the payment settles, so an attacker can copy the proof, edit the copy or splice several proofs together and try to send the funds somewhere else. The theorem is about the Rust code of the payment page and of the verifier. An honest user holds up to 2^20 payments, fixed in advance, and the attacker chooses which payments the page proves and sees every proof. If the attacker makes `work` hash queries and sends `submissions` proofs to the verifier, the probability that the verifier accepts a payment that no honest user made, and that spends the same note as one of the honest payments, is at most

    (work + submissions + honest proofs) / 2^100

plus the probability that one explicit attacker, which Lean constructs in the proof, works out a note's spending secret from public data alone.

### Custody

For SPL token pools, Lean proves across any sequence of deposits, withdrawals, private transfers and fee payments that funds leave the pool's vault only through payouts that the pool records, so what the vault held at the start plus everything deposited is never more than what the vault holds at the end plus everything the vault paid out. For native SOL pools, Lean proves the same accounting across any sequence of Solana transactions. Across any sequence of transactions, Lean also proves that the pool accepts each nullifier at most once, so no note is spent twice.

### Completeness

Lean proves completeness for the first payment from a new wallet, where the translated Rust prover fails to publish a proof with probability at most 33 in 10,000 and the translated Rust verifier accepts every proof that the prover publishes.

## What is left

I want at least 100 bits of proved security for everything on the path of a real payment. The copied-proofs bound ends in a term for an attacker who works out a spending secret from public data, and I can put a number on the spending-secret term once I have proved bounds on the running time of the spending-secret attacker and of the soundness extractor. The completeness theorem covers a wallet's first payment and assumes that the wallet accepts the payment the wallet has built, and I still have to prove the wallet's acceptance in Lean. A sender chooses the salt of the note they send, so a sender can make a second note with the same nullifier as a note the recipient already holds, and the pool lets only one of two notes with the same nullifier be spent. Nobody can steal funds with a duplicate nullifier, and the wallet counts notes that share a nullifier once and warns when a duplicate arrives, but I plan to change the circuit so that each nullifier belongs to one note. I will have Aspis audited independently before Aspis holds real funds.

## Where to look

I explain the whole system at length in [`docs/OVERVIEW.md`](docs/OVERVIEW.md), where I follow a payment step by step, give every theorem with the full bound and assumptions, and show how the proofs connect to the Rust code. The Rust source that the proofs are about is under `crates/`, `programs/` and `xtask/`. The scripts in `build/base/` rebuild Lean, Mathlib and the Aeneas library at their pinned versions, `build/proofs/` compiles the Lean modules listed in `build/proofs/selection/SELECTION-HVZK-20261210.tsv`, and `build/programs/build-programs.sh` builds the four Solana programs and checks the four builds against the expected hashes. The record of the July 2026 mainnet run is in [`history/v5-mainnet-release/`](history/v5-mainnet-release/), and the papers on the earlier designs are in [`history/papers/`](history/papers/).

## About

I teach mathematics and built Aspis as a solo research project with AI-assisted engineering. Citation details are in [CITATION.cff](CITATION.cff), and the code is licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
