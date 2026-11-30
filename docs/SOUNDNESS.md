# The soundness theorem

Soundness is the property that nobody can spend a note they do not hold. This page states the theorem that Aspis proves in Lean, explains each part of it, and says where to find it in the repository.

## The setting

A payment is accepted when the verifier accepts its proof. The theorem is about an attacker who wants the verifier to accept a proof although the attacker does not know a valid spend.

The attacker is not restricted in what it computes. It has two resources, and the bound is stated in terms of them.

- It makes hash queries. A hash query is one evaluation of SHA-256, and the attacker makes at most Q of them in total. The theorem models SHA-256 as a random function, which means that each new input receives an independent, uniformly random output. This is the random-oracle model, and it is the standard setting for proofs about hash-based proof systems.
- It submits proofs. The attacker submits k proofs, one after another. After each submission it learns whether the verifier accepted, and it may use that answer, and everything else it has seen, to prepare the next submission.

The verifier also evaluates the hash, at most 1,111 times for each submitted proof. Those evaluations are not counted in Q. The bound charges for them through k.

## The statement

For every such attacker, the probability that the verifier accepts some submission for which no valid spend can be recovered is at most

    (Q + k) / 2^100

The phrase "no valid spend can be recovered" has an exact meaning. The proof constructs a procedure called an extractor. The extractor reads the hash queries that the attacker made and tries to compute a spend witness from them. A spend witness for a payment consists of

- a note, with its amount, its owner's key and its random salt,
- a path of 24 hashes from that note's commitment to the tree root that the payment names,
- the two new notes, such that the amount of the spent note equals the amount paid plus the change, as whole numbers, each below 2^30.

The theorem says that an accepted submission from which the extractor recovers no such witness occurs with probability at most (Q + k)/2^100. A second theorem says that every witness the extractor returns does satisfy the conditions above. Together they show that whoever gets a payment accepted knows a note under the named root and the key that owns it, except with that probability.

In plain language, each hash query and each submitted proof gives the attacker at most one chance in 2^100. An attacker that made 2^60 hash queries and submitted a million proofs would succeed with probability below 2^-39, which is less than one in a trillion.

The bound uses no proof-of-work. The Lean proof uses the three standard axioms of Lean and no others.

## Where the number comes from

The same development proves a finer bound, which shows the contribution of each part of the protocol. Write N = Q + 1,111·(k + 1) for the total number of hash evaluations, including the verifier's. The probability is at most

    12·N²/2^256 + Q·C + k·V + k/2^126

- The first term is the probability that two different hash inputs receive the same output, in the transcript or in the Merkle trees.
- In the second term, C is the largest probability that one transcript produces a challenge that lets a false claim pass. It is about 0.906/2^105. Each of the attacker's hash queries can start one new transcript.
- In the third term, V is the corresponding probability for the forty transcript steps that the verifier computes for one submission. It is at most 0.151/2^100.
- The last term is the probability that the extractor stops without an answer.

For Q and k up to 2^100 this finer bound is below (0.03·Q + 0.152·k + 0.1)/2^100. Each hash query therefore gives the attacker about one chance in 2^105, and the headline bound of (Q + k)/2^100 is a rounded form of it.

The largest part of C is the query step. In that step the verifier opens 22 positions chosen at random out of 262,144, and a false proof passes only if all 22 positions fall where it happens to agree with a valid one.

## What the theorem covers

The theorem is about the mathematical model of the verifier, written in Lean. Proving that the verifier's Rust code computes exactly what the model specifies is separate work, and it is in progress.

The attacker in this theorem starts with nothing. An attacker who first watches other users' proofs on the chain, and then tries to reuse one, is treated in a separate theorem that is not yet complete for real payments.

The statement proved today is for a payment without a relayer fee. The version with the fee is being proved now. The circuit for that version checks the balance in two steps, with an intermediate value that is itself shown to be below 2^30, so that no sum of three amounts can wrap around the field modulus.

We have not yet proven a bound on the running time of the extractor.

## Where to find it

The theorem is `AspisRR.RoundKSC5.campaign_D4_final`, in `docs/research/future-version/lean/refine/AspisRRKSC5Final.lean`. The finer bound is `campaign_count_final` in the same file. The definition of a valid spend is in `evidence/aspis-extraction-20261112/x6-ported-src/SpendRelation.lean`.

The file `artefact/build/unified/audit/CampaignAudit.out` is the output of the build for these theorems. It shows each statement exactly as Lean checked it, together with the axioms it depends on. `artefact/build/unified/` contains the recipe that rebuilds every proof in the repository.
