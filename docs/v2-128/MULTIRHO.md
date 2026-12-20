# Privacy across payments with one master seed per payment

I proved in Lean that an adaptive observer's advantage in distinguishing the seeded campaign from one with fresh private digest words is at most $1.435 \times 10^{-40}$ at $n=2^{20}$ payments and $Q=2^{96}$ classical oracle queries. For comparison with the public simulator I obtained the same bound as in [the campaign privacy calculation](LEAN-P14.md), about $6.209004 \times 10^{-40}$ or 130.242762 bits. Both results assume one shared random oracle and independent uniform 32-byte master seeds. Applying the second result to the full Rust prover requires the implementation agreement described below.

## What the observer sees

Fix a family of public payments and a valid witness for each. At each step the observer can request a payment from the family or query the oracle on any byte string. The observer can choose the next step from all earlier answers, including repeated queries and repeated requests for the same payment. I compare the joint laws of the ordered record of queries, answers, payment choices and results. A result contains the published proof bytes and attempt index, or records a private sampling failure, a failed scan or exhaustion of all eight attempts. I use statistical distance in the form of a bound on the difference in acceptance probabilities for every randomised Boolean test of this record.

In the first comparison I replace the private words by independent uniform 256-bit strings. I keep the public oracle, field decoding, rejection rules and aborts. In the second comparison I use the simulator that takes only public inputs. I include all outcomes in both comparisons, so the bounds apply before conditioning on success.

## From one seed to the whole record

I first fix a function on all reachable oracle inputs and the sequence of master seeds. On each payment the prover takes the next seed $s$ for attempt zero. For attempts $i=1,\ldots,7$ it hashes the bytes of `UNPROVED:V2:F5W24:RETRY`, the 32 bytes of $s$ and the single byte $i$ in that order. I derived the nonce, entropy, leaf secret, attempt binding, tree seeds, private tags, expansion blocks and leaf salts from these inputs. At fixed oracle every private output of the scheduled computation depends on just one local random word, the master seed.

To test whether the prover stops at attempt $i$, I supply the true private values through $i$ and constants thereafter. I proved that the two tests agree for each fixed seed and oracle. At the first stop the two results agree, and on reaching the eighth attempt all private values are available. Induction over the observer's choices then gives the same law for the whole interaction. The equality concerns the published view. The prover need never compute the private hashes for later attempts.

To justify using a fixed function, I proved that sampling a uniform table once gives the same distribution as drawing an answer on the first read and remembering it. The table covers every reachable input on every branch. Each private address depends only on earlier values, and a repeated address retains its answer across requests, including requests from the observer. This argument also covers the empty byte string used for padding.

The prover advances the trace noise counter by one block when it accepts a word from that block. In the two-block model it advances by two otherwise. I proved a bijection on the 16,500 blocks used for 8,250 draws. After a first-block success I put the last unused block in the ignored second position and recurse on the middle blocks. Otherwise I keep the first two blocks together and recurse on the remainder. The first block determines which inverse to use, including on failure. I apply this rearrangement to each attempt's private values while keeping the original oracle addresses. Only after replacing the private reads by independent words do I use invariance of the uniform distribution under the bijection. This order preserves the dependence between the observer's answers and the private reads.

## Accounting for collisions and retries

Let $U=2^{256}$ be the number of possible digests and $m=151520064$ the number of scheduled positions in a payment. For the observer alone take $r=Q$. For the larger campaign budget take $r=Q+1369k+2^{28}p$. In either case let $L=r+2^{28}n$. I obtained the following bound for the first comparison.

$$C_n=\frac{n}{U}\bigl(m^2+200(1+L)\bigr).$$

The term $nm^2/U$ covers equal words within a payment. With distinct words the domain tags, field offsets and counters separate the private addresses. For each address one can recover a hidden 256-bit word from a specified field. There are 200 groups of such fields across eight attempts, counting 80 initial derivations, 16 tags, 24 trees, 40 expansion seeds and 40 streams. Several groups use the same secret. Guessing a field costs at most $nQ/U=2^{-140}$ per group at the stated budget. This includes guessing a master seed. The extra $200n/U$ covers zero checks.

I replace the last payment's private reads first and retain all earlier addresses. A collision with an earlier payment requires a match with a field of one of those addresses. The allowance $L$ covers $r+100665233n+(n-1)m$ for $n\ge1$, so it includes at most $200n(n-1)m/U$ for those earlier private positions. This already covers reuse of a private address caused by equal master seeds. Under independent draws the probability of any master seed repeat is at most $n(n-1)/(2U)$. I do not add that probability again. For later adaptive queries I use the fact that changing the hidden field leaves the sanitised output fixed. I therefore need no assumption that seeds remain independent after the observer sees a proof.

For the second comparison put $f=(2^{31}-1)^5$, $N=2^{21}$ and $G=\sum_{i=0}^7 g^i$, where $g$ is the [one-attempt guard bound](lean436/Priv/P12/Fibre.lean). I used $G\le109859241/10^8$. The following entries are additive, with $k=p=n=2^{20}$ and $Q=2^{96}$ in the last column.

| Contribution | Exact expression | Rounded value |
| --- | --- | ---: |
| Seeded derivation | $C_n$ | 1.434930 × 10⁻⁴⁰ |
| Private sampling over eight attempts | $n[8(3/U+29595/2^{496})+24576((U\bmod f)/U)^2]$ | 2.791697 × 10⁻⁶¹ |
| Equal words across the ideal campaign | $(nm)^2/U$ | 2.180024 × 10⁻⁴⁹ |
| Queries at disclosed tree boundaries | $126nr/U$ | 9.040057 × 10⁻⁴¹ |
| Queries at live transcript inputs | $491Gnr/U$ | 3.870069 × 10⁻⁴⁰ |
| Remaining tree events | $24nr[3(N/2)r+(N-1)+Nnm+Nr]/U^2$ | 6.177069 × 10⁻⁸³ |
| Campaign bound | Sum of the six entries | 6.209004 × 10⁻⁴⁰ |

I joined the comparisons at the distribution of fresh private words, so the total includes $C_n$ once. The simulator can report a failed scan or exhaustion. It never reports private sampling failure. I marked a campaign with a separate symbol if the capped run ever reported that failure. For any Boolean test, assigning the symbol first zero and then one bounds the acceptance probability of any continuation between the two resulting probabilities. Both tests have the same simulator probability. This permits arbitrary continuation after such a failure, including further draws, with the two-block tail already in the sampling term.

With $k=p=0$ I obtain $C_n\approx1.4349296274686198\times10^{-40}$ and a total of about $6.209003839649980\times10^{-40}$. With $k=p=n$ I obtain $C_n\approx1.4349296274686249\times10^{-40}$ and a total of about $6.209003839650002\times10^{-40}$. For either budget the exact rational sum $B$ satisfies

$$620900/10^{45}<B<620901/10^{45}<2^{-130}.$$

These inequalities enclose the upper bound. The distance itself can be smaller. I computed $-\log_2 B\approx130.242761971635$ in both cases. The [exact fractions](lean/P14-numbers.txt) include the larger budget, and the [arithmetic check](multirho/bounds.py) prints both.

## Assumptions and scope

**Randomness.** I assume `CSPRNGUniform`, the product of the uniform law on the oracle table and the uniform law on all $n$ seeds, conditional on the fixed family, client and auxiliary information. This requires successful fresh draws from the platform CSPRNG, including the browser entropy source. Success of the translated entropy call (`GetRandomOkSpec`) alone gives no distributional guarantee. I assume fresh independent output from `getrandom::fill` or `crypto.getRandomValues` on each invocation. The separate [wallet assumption](redirect2/OwnerGame.lean), `WalletKeysIndependentUniform`, concerns independent uniform keys when averaging over wallets. I fixed the witnesses here. Applying the result to that population requires the seed law conditional on those keys.

**Hashing.** I model all SHA-256 calls by one classical random oracle. For implementation agreement I assume correct byte encodings and agreement of the host, digest and accelerated functions with the same hash. The [browser premise](REFEREE-PROVER-REFINE2.md), `BrowserSha256Equiv`, requires all eight SIMD functions to agree with the scalar functions on valid inputs, including batches divisible by four, exact leaf buffers, start plus length below $2^{32}$ and reduction buffers of at least the arity times the next length.

**Arithmetic.** For the simulator comparison I require a valid online witness, a normal trace and the specified real masked arithmetic for every family member. The field bijection must match the implementation encoding. I used the translated 133-link copy helper twice and proved agreement with `rustActOf` on all 414 active entries, including poles. This requires the corresponding 24 trace columns, matching append index, canonical challenges that decode correctly and the array iterator specification. The [external specifications](PROVER-REFINE3.md) for the rest of the implementation cover digest and host hashing, fast hashing, array comparison, fresh set insertion, reverse bits, entropy, zeroising wrappers, range membership and boxed array conversion. Circle evaluation also requires functional correctness of bit reversal.

**Agreement with Rust.** I require `RefinesUntilFailure` for the chosen observable view. For each fixed table and seed sequence, the conditional law of the implementation's view must agree with the capped run unless that run reports private sampling failure. For the full record this premise applies to the client that records every event. I have yet to prove this premise for the pinned prover. The [outstanding obligations](REFEREE-PROVER-REFINE3.md) include public encoding (`hpub`), the three nonzero guards (`hn1` to `hn3`), the legacy 16-try mask expander and nonce material (`hmat`), trace and balancing invariants, both commitments, helper state and padding, sumcheck, circle extension, folding, openings, challenge and rank checks, final encoding and error handling. Any extra error outside the monitored event needs a proof of agreement or a separate probability bound. I assume successful allocation and that the caller hides private timing, rejection counts, internal ranks and any extra error detail.

Target not yet established for more than 128 bits of classical security without grinding and at most 1,300,000 CU after staging. In addition to the prover obligations, the overall claim requires soundness and extraction, concrete circle geometry, the hash assumptions, verifier and pool correctness, and the combined cost of verification and settlement in one transaction. I made no CU measurements here.

## Evidence and reproduction

The two main statements are [runningJoint](multirho/CampaignView.lean) for the full interaction and [ownerSourcePrivacy](multirho/Helper.lean) for the conditional implementation bound. In the [two-payment example](multirho/Example.lean) the observer asks for the hash of the empty string, requests the same withdrawal twice and makes a second query between the payments using the first result. I proved that every first digest occurs in the support, that the observation is non-constant and that both privacy bounds hold for this observer. I also instantiated the agreement premise with the capped model itself.

I used [V2-PIN-2](V2-PIN-2.md) on branch `v2-128-multirho` with Lean sources at `1084009b2e4`. The verifier ELF, pool ELF and prover translation hashes begin with `86bd5702`, `af42551c` and `4dced9af` respectively. Both pin checks passed. In an isolated Lean 4.36.0-rc2 Lake workspace, copy the contents of [multirho](multirho/) to `src`, put the cached prover refinement passes 3 and 2, pinned prover translation, privacy library, soundness library, Aeneas and its dependencies on `LEAN_PATH` in that order, and set `SOURCE_REVISION` to the full source revision in the [run record](multirho/runs.tsv). Run `bash src/check.sh` with an empty output directory. From the repository root run `python3 -B docs/v2-128/multirho/bounds.py` for the fractions.

I measured 31.83 seconds summed across the 13 single-file checks, with maximum reported RSS of 4,301,144 KiB and zero swaps. Every check exited successfully under 6 GiB soft and 8 GiB hard limits with swap disabled. I [audited 129 declarations](multirho/axioms.tsv). Five use the three existing array iterator externs. All other dependencies reported by `#print axioms` were among `propext`, `Classical.choice` and `Quot.sound`. I added no axioms.
