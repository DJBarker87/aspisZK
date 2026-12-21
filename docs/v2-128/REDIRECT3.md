# Redirects after adaptive requests for payments

I proved a conditional campaign bound for [V2-PIN-3](V2-PIN-3.md) and the [D1 salt proposal](SALT-OPTIONS.md). An attacker can receive a transfer, inspect the proof and request a spend of the sender's change. At 2²⁰ requests and 2⁹⁶ units of work, the illustrative upper bounds on the probability of a redirect or a failure of recovery are approximately 2<sup>−5.415</sup> for PIN-3 and 2<sup>−37.602</sup> for D1. The difference comes from the information that I grant the recipient in each ideal permutation experiment. The D1 calculation also requires simulation soundness for the proposed proof system.

The [MODEL4 payment theorems](model4/Redirect3.lean) extend the [PIN-3 composition](redirect3/Secure.lean) and the [D1 composition](redirect3/D1.lean) to comparisons against every requested payment. The original static theorem remains available to existing callers. The adaptive statements have no fixed list of public salts and no static owner preimage assumption.

## Requests and authorisation

A [note path](redirect3/Game.lean) starts at a deposit position in one of eight lanes, with index below 2²⁰. A wallet derives the salt of the next note by applying the selected salt function to the output role, the previous spending key and the previous salt. The next note can have a different owner. The [two-hop example](redirect3/Example.lean) starts with a transfer under key zero. After a successful proof and a delivery the client requests the change under key one. After exhaustion the client requests a retry. I proved the two branches and the input of the second nullifier symbolically.

The client can interleave SHA-256 queries with up to 2²⁰ honest proof requests. Each payment continuation receives the public statement and either proof bytes with the successful attempt number or a failure result. A transfer recipient also receives the derived recipient salt and the wallet's plaintext bytes. The client can base later queries and requests on any of these values. As in [SIMSOUND](SIMSOUND.md), the model indexes a tree by its request counts. The final submission function reads the initial public information, the recorded hash queries and answers, the request indices and their disclosures. Further proof-dependent choices must be represented in the recorded view. The client's separate terminal return value is absent from that view.

The wallet authorises the public bytes of a requested payment for a particular note origin. The attacker wins if any accepted offer consumes an honest note without that authorisation. I compare the offer with the wallet's nullifier and, after extraction, with the note commitment. The second comparison covers a spend under a different nullifier. The registry must identify every created note whose owner digest matches an honest wallet key, including a deposit or change that the attacker never asked the wallet to spend. The recipient's own notes are outside the honest key set. Authorisation refers to the requests in the recorded view. A chronological application must evaluate an acceptance against the requests already made at that point.

I also compare every accepted offer with every requested payment of the same nullifier. The comparison covers payment type, withdrawal destination or amount, transfer recipient commitment, fee and fee payout. A private transfer commits to the recipient and value together. If the wallet authorises conflicting instructions for a single origin, replaying either can differ from the other. I charge the probability C of that conflict on the realised request list. Two branches that never occur together incur no charge.

## Recovery and the ledger

For PIN-3 I applied [running-counter privacy](redirect3/Pin.lean) separately at each wallet key vector and averaged over independent uniform keys. The public statements can depend on the keys. The simulator needs the statements and the client, so the wallet can spend change without enumerating the possible salts in advance.

For a [fresh accepted offer](redirect3/Reduction.lean) the batch extractor returns twenty words, comprising a spending key and a salt. If the input agrees with the wallet's input, the extractor recovered a wallet key. If the inputs differ and the nullifiers agree, the reduction returns a nullifier collision. For a replay I compare the two origins. Equal inputs at distinct origins imply a repeated salt, so the [FGRED search](fgred/Reduction.lean) returns a collision between distinct tagged salt inputs. I charge repeated salts anywhere in the ledger.

I constructed the [PIN-3 ledger](redirect3/Ledger.lean) from authenticated deposits, prior spends and the submission slots that the pool settled. Fresh slots use the extracted trace and replays use a matching honest trace. Given distinct deposit positions and the pool's nullifier checks, I proved ledger validity. A single supported simulator tape must explain the whole view, all fresh accepted batches of size at most k and the ledger, with nonempty commitments and no unauthorised consumption. Failure to find a common explanation counts as a loss.

If an extracted input commitment agrees with an honest commitment and the nullifiers differ, the two key and salt inputs must differ. I [return the two openings](redirect3/Consumption.lean) for the function that hashes the key to an owner digest and then commits to the owner, value, asset and salt. The bound for this additional collision game is B. Each final pair check costs six permutations.

## Key recovery in the ideal permutation model

I model the width-24 permutation as a single uniform permutation over the field of order p = 2³¹ − 1. The public computation can use forward and inverse calls. Replaying every recorded answer must reproduce the public computation. The wallet must choose each input using only previously available answers. The [PIN-3 reader](redirect3/Offset.lean) and [D1 reader](unlink/Campaign.lean) allow adaptive assignment of independent keys to the private rows. Each reader reserves one distinct key slot per spending input. Additional requests can reuse an already computed input. General reuse of a key across distinct inputs requires a separate justification of the row model.

For PIN-3 the recipient can subtract the public offset from the received salt to recover the change salt. I grant the reader all ten capacity words of the final nullifier state. The reader also knows the ten nullifier words. I reserve lanes 10 through 13 as a hidden coordinate and four words of each key. The three private rows per key are the owner hash and the two nullifier blocks. For D1 I reuse the six private rows and six hidden words in the [adaptive routing model](UNLINK.md), including the two different output squeezes and the change commitment. The recipient knows the recipient salt in both models.

For m private rows and at most q public permutation calls I exclude at most 2mq + 2m² + 1 assignments per hidden coordinate in the FGRED count. For fixed public replies each comparison of a candidate prefix with a wallet prefix fixes at most one value of a key coordinate. Summing over k candidates and h keys adds kh exclusions. I [counted the whole list](redirect3/Lists.lean) on a common transcript. There is no factor k on the permutation history or on the campaign recovery error.

The [projection premise](redirect3/Owner.lean) requires equality of the joint laws of all key prefixes and all extracted candidate prefixes with a mixture of the ideal experiments, for every test of those vectors. The independent mixture can fix public coins and prover simulator tapes. The row count gives a bound inside the ideal experiment. Applying the count to the fixed Poseidon2 model requires the projection premise. In particular an arbitrary function of secret keys in the initial view cannot be assumed to satisfy the premise.

## Probability and work

Following [WORK.md](WORK.md), Q counts SHA-256 compression blocks and width-24 permutations, including preprocessing, repeated calls, rejected verifier prefixes and pool calls. A complete SHA request on b bytes costs 1 + floor((b + 8)/64). I proved that the recorded PIN-3 client has exactly r SHA replies and n wallet requests, so a complete caller log of cost at most Q gives r ≤ Q. The separate allowance u must cover setup, simulation, extraction, the history and searches on every reduction path. Set t = Q + u and require t + 6 < 2¹²⁸. There is no grinding credit.

Write A(n,Q) for the [shared recovery error](model4/SoundWork.lean), including privacy, programming, algebra and the shared SHA birthday and digest-guess terms. Set q = t − m. For PIN-3 take (m,d,c) = (3h,4,4), and for D1 take (6h,6,6). The [key term](redirect3/Instances.lean) is

    K = (2mq + 2m² + 1 + kh) / pᵈ.

For b(z) = p¹⁴/(p²⁴ − z), the two assumed collision curves within the work limit are

    N(z) = min(1, z² b(z))
    S(z) = min(1, (9 binom(z,2) + 2z) b(z)).

N covers distinct nullifier inputs and S covers the selected salt family, including deposit versus spend collisions. The same-nullifier bound is min(1, A + K + N(t+4) + S(t+c)). For the joint event including commitment matches and changes against every requested instruction, I proved

    Pr[loss] ≤ min(1, A(n,Q) + K + N(t+4) + S(t+c) + B(t+6) + C).

The reductions share a campaign. I used a union bound and assumed no independence between their successes. The nullifier search can tabulate at most k plus the number of target entries before comparing stored fields. The model requires complete primitive receipts for all three pair searches, including the cost of constructing the lists.

### Calculated examples

I chose n = h = k = 2²⁰, u = 2⁶⁴, C = 0 and B = S for illustration. The allowance and the commitment curve are hypotheses. I calculated [18 cases](redirect3/grid.csv) with exact rational arithmetic, rounding only the logarithms. For an upper bound P below one, the work-normalised column gives log₂(Q/P).

| Q | PIN-3 −log₂ P | PIN-3 work-normalised | D1 −log₂ P | D1 work-normalised |
|---:|---:|---:|---:|---:|
| 2⁶⁴ | 36.415037 | 100.415037 | 69.601650 | 133.601650 |
| 2⁹⁶ | 5.415037 | 101.415037 | 37.601650 | 133.601650 |
| 2¹⁰² | 0 | — | 31.601650 | 133.601650 |
| 2¹²⁷ | 0 | — | 1.375958 | 128.375958 |

**Proved in Lean.** At Q = 2⁹⁶, the [key term](redirect3/Numbers.lean) lies between 2⁻⁶ and 2⁻⁵ for PIN-3 and between 2⁻⁶⁷ and 2⁻⁶⁶ for D1. For B(t+6) below 2⁻¹¹⁵ and C = 0 the joint bounds are below 2⁻⁵ and 2⁻³⁶ respectively. At Q = 2¹⁰² the PIN-3 key term exceeds one. Saturation limits the estimate and gives no lower bound on an attacker's success.

## Remaining obligations

Target not yet established. The objective remains more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement in one transaction after proof staging. The PIN-3 estimate falls short. Plonky3 0.6.1 specifies eight full and 22 partial rounds at a 128-bit design level. The ideal calculations require separate justification for the fixed permutation, including the projection and collision assumptions. The SHA-256 birthday limit remains.

A full application still requires honest wallet and registry instances for the adaptive histories, seed and masking evidence, complete primitive logs and correspondence with PIN-3 source and settlement. The two-hop example establishes the request logic. I have no end-to-end instance of all the premises for a chain. For D1 the simulation inequality, extracted spends and ledger correspondence remain explicit premises for the candidate proof system. The PIN-3 proof-system derivation applies only to PIN-3.

## Reproduction

I used Lean 4.36.0-rc2 at source revision `a3ad04f02d0` on `v2-128-redirect3`. The [source order](redirect3/sources.sha256) extends the cached PIN-3 MODEL4, FGRED and UNLINK modules. From this directory run

```sh
python3 -B replay/build_manifest.py --check
sha256sum -c fgred/manifest.sha256
sha256sum -c unlink/manifest.sha256
sha256sum -c redirect3/manifest.sha256
sha256sum -c redirect3/sources.sha256
python3 -B redirect3/grid.py --check
python3 -B redirect3/audit.py
```

For the focused replay, copy the listed files and the source manifest under `src/` in a fresh Lake workspace, preserving relative paths. Set `LEAN_PATH` to the cached dependencies and run [check.sh](redirect3/check.sh) from the workspace. Pass the resulting logs directory to `audit.py --logs`.

**Measured.** All [16 single-file checks](redirect3/checks.tsv) exited zero in 38.12 seconds total. Peak RSS was 4,748,372 KiB and swap count was zero. I used separate systemd scopes with 6 GiB high, 8 GiB maximum and zero swap, with `lake env lean -j1 -M7000 -DElab.async=false`. The [54 axiom reports](redirect3/axioms.tsv) contain only propext, Classical.choice and Quot.sound or a subset. I made no Rust, overlay, toolchain or on-chain changes and no new CU measurement.
