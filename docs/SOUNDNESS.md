# The soundness theorem

Soundness is the property that nobody can spend a note they do not hold. This page states the theorem that Aspis proves in Lean, explains each part of it, and says where to find it in the repository.

## The setting

A payment is accepted when the verifier accepts its proof. The theorem is about an attacker who wants the verifier to accept a proof although the attacker does not know a valid spend.

The attacker is not restricted in what it computes. It has two resources, and the bound is stated in terms of them.

- It makes hash queries. A hash query is one evaluation of SHA-256, and the attacker makes at most Q of them in total. The theorem models SHA-256 as a random function, which means that each new input receives an independent, uniformly random output. This is the random-oracle model, and it is the standard setting for proofs about hash-based proof systems.
- It submits proofs. The attacker submits k proofs, at least one, one after another. After each submission it learns whether the verifier accepted, and it may use that answer, and everything else it has seen, to prepare the next submission.

The verifier also evaluates the hash, at most 1,111 times for each submitted proof. Those evaluations are not counted in Q. The bound charges for them through k.

## The statement

For every such attacker, the probability that the verifier accepts some submission for which no valid spend can be recovered is at most

    (Q + k) / 2^100

The phrase "no valid spend can be recovered" has an exact meaning. The proof constructs a procedure called an extractor. The extractor reads the hash queries that the attacker made and tries to compute a spend witness from them. A spend witness for a payment consists of

- a note, with its amount, the secret key that owns it and its random salt,
- a path of 24 hashes from that note's commitment to the tree root that the payment names,
- the nullifier, which must be the one computed from that note's secret key and salt,
- the outputs, which are the change note and either the recipient's new note or, for a withdrawal, the amount withdrawn, such that the amount of the spent note equals the amount paid out plus the change plus the relayer's fee, as whole numbers, each below 2^30.

The theorem says that an accepted submission from which the extractor recovers no such witness occurs with probability at most (Q + k)/2^100. A second theorem says that every witness the extractor returns does satisfy the conditions above. Together they show that whoever gets a payment accepted knows a note under the named root and the secret key that owns it, except with that probability. Because the nullifier is computed from the note's key and salt, each note has exactly one nullifier, and the pool can stop a note being spent twice by rejecting a nullifier it has already recorded. The reverse does not hold yet. The sender chooses a new note's salt, so a sender can create a second note with the same nullifier as an earlier one, and only one of them can ever be spent. A wallet must therefore count notes that share a nullifier once, and not at all once that nullifier has been recorded. The wallet makes this check.

In plain language, each hash query and each submitted proof gives the attacker at most one chance in 2^100. An attacker that made 2^60 hash queries and submitted a million proofs would succeed with probability below 2^-39, which is less than one in a trillion.

The bound uses no proof-of-work. The Lean proof uses the three standard axioms of Lean and no others.

## Where the number comes from

The same development proves a finer bound, which shows the contribution of each part of the protocol. Write N = Q + 1,111·(k + 1) for the total number of hash evaluations, including the verifier's. The probability is at most

    12·N²/2^256 + Q·C + k·V + k/2^126

- The first term is the probability that two different hash inputs receive the same output, in the transcript or in the Merkle trees.
- In the second term, each of the attacker's hash queries is one step of a transcript, and its answer becomes a challenge. C is the largest probability, over the steps of a transcript, that one hash answer gives a challenge that lets a false claim pass. It is about 0.906/2^105.
- In the third term, V is the corresponding probability for the forty transcript steps that the verifier computes for one submission. It is at most 0.151/2^100.
- The last term is the probability that the extractor stops without an answer.

For Q and k up to 2^100 the probability is also at most (0.03·Q + 0.152·k + 0.1)/2^100, which is a separate theorem about the same event. Each hash query therefore gives the attacker about one chance in 2^105, and the headline bound of (Q + k)/2^100 is a rounded form of it.

The step that attains C is the query step. In that step the hash answer chooses 22 positions at random out of 262,144, and a false proof passes only if all 22 positions fall where it happens to agree with a valid one.

## The theorem for the verifier's Rust code

The theorem above is about a model of the verifier, written in Lean. The verifier that runs on Solana is written in Rust. Two tools called Charon and Aeneas translate that Rust into Lean, so that Lean can compare the translated program with the model. Whenever the translated program accepts a proof, the model accepts it too, unless two different hash inputs in the attack have received the same output.

Combining that comparison with the soundness theorem gives a bound for the translated program itself. The attacker is the same as before. It makes at most Q hash queries and submits k proofs, at least one, and after each submission it learns the verdict of the Rust verifier, which it may use to prepare the next one. Each submission is a whole Solana instruction with its accounts and data, and the attacker chooses all of it. The probability that the Rust verifier accepts some submission for which the extractor recovers no valid spend is at most

    (Q + k) / 2^100 + 6·(Q + 1111·k)^2 / 2^256

The second term is the probability of a hash collision, counted over the attacker's queries and the verifier's. As long as Q and k are at most 2^100, it is less than a billionth of the first term.

The proof assumes the documented behaviour of six functions of Rust's standard library, such as comparing two arrays or applying a function to each element of one. Lean states these six assumptions as explicit hypotheses of the theorem.

A verifier that rejected everything would satisfy any soundness theorem. Lean therefore also constructs a payment, the accounts it needs and a hash function for which the translated verifier accepts. The hash function is made for this example, and the example takes as given what the Solana and Rust functions called by the verifier are documented to do, for instance that Solana can derive the addresses of the accounts.

## What the theorems cover

Both theorems are for payments with a relayer's fee. The circuit checks the balance in two steps, with an intermediate value that is itself shown to be below 2^30, so that the sum of the payment, the change and the fee cannot wrap around the field modulus.

The attacker in these theorems computes its proofs from scratch. An attacker who first watches other users' proofs on the chain, and then tries to redirect one of those payments, is the subject of a separate theorem, which the README describes in the section on copied proofs.

We have not yet proven a bound on the running time of the extractor.

## Where to find it

The theorem for the model is `AspisRR.RoundKSC5.campaign_D4_final`, in `proofs/soundness/verifier-and-pool/refine/AspisRRKSC5Final.lean`. The finer bound is `campaign_count_final` in the same file. The theorem for the verifier's Rust code is `AspisBlitzRustClean.rust_campaign_soundness_final`, in the module `AspisBlitzRustCleanFinal`, and the example that the translated verifier accepts is `AspisBlitzRustNV.rust_verifier_nonvacuous_real`, in the module `AspisBlitzRustNV5Consistent`.

The definition of a valid spend is `Rspend` in the module `SpendRelation`, and the theorem that every witness the extractor returns is valid is `returned_valid` in the module `GSByteJointSpendExtractor`. The file `build/proofs/selection/SELECTION.tsv` gives the source file of every module.

The build prints each of these statements exactly as Lean checked it, together with the axioms it depends on. The recipe in `build/proofs/` rebuilds these theorems and the others that the README describes.
