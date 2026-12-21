# One spending key across successive D1 change notes

I proved a conditional [adaptive campaign theorem](d1route/Adaptive.lean) for the [PIN-4 candidate](V2-PIN-4.md) with any positive number of accounts. A single account can spend a deposit, receive change and spend the change with the same key. For two spends and two submitted offers, I proved the key recovery term is at most (22t + 3)/p⁶ for t ≥ 11, where p = 2³¹ − 1 and t counts the caller's work and the reduction's additional work.

## Routing and the key law

The [earlier theorem](d1sound/Adaptive.lean) required as many account indices as spend rows and an injective assignment. In the new ideal experiment the wallet assigns each of m rows to any of h accounts. A row can start from a public salt or from an earlier change note. The wallet must preserve the change value and owner across the second kind of transition. Each row balances input, payment, change and fee. Two rows cannot consume the same change, or the same public salt under the same account.

I adapted the UNLINK2 routing and the count of permutation calls. If two rows share the same account and the first four words of the salt, the wallet computes the same intermediate nullifier state. I count the intermediate state once and keep the state hidden. There are at most h owner calls and five calls per spend. The [count for the complete candidate list](d1route/Counting.lean) excludes at most kh further assignments per hidden coordinate for k submitted offers. The [projection](d1route/Owner.lean) retains the first six words of every account key and of every recovered candidate together. I proved equality between sampling the ideal run and counting the consistent transcripts for every test of this projection. I assume equality between the projected wallet law and the mixture of ideal experiments. A refusal contributes an empty candidate list.

The wallet draws all h keys independently and uniformly from ten-word M31 digests. Before the first client interaction the [wallet](d1route/Wallet.lean) tests word nine of the selected input, change and any enabled recipient commitment for every request in the menu. The client can choose requests adaptively from the menu. A zero in a required position causes a visible refusal before proving. The guard covers the whole menu, including requests that the client might never choose.

Write G(x) for passing this preflight. The game still specifies public requests and their correct nullifiers for all key vectors x. Only when G(x) holds must the wallet supply the honest traces, geometry, opening and input amount equalities, uniform randomness and masking evidence. The [meter](d1route/Transfer.lean) requires at least one passing vector and a complete caller log. I proved that each supported successful-branch outcome at a passing vector remains supported under the uniform law.

For any event E that excludes refusal, I proved the following average. The sum ranges over the original key space, so there is no division by the probability of passing.

    Pr[E] = p^(−10h) Σ_{x : G(x)} Pr[E | x]
    δ = Pr[refusal] = p^(−10h) |{x : ¬G(x)}|

## Exact bounds

The wallet receives n ≤ 2²⁰ requests and the client makes r hash queries. I proved r ≤ Q from the caller log. Q counts SHA-256 compression blocks and width-24 permutations. The additional allowance u includes setup, simulation, extraction, the ledger and the searches. Write t = Q + u, require t + 6 < 2¹²⁸ and put d = h + 5m. Each ideal slice pays d plus the reader's public permutation calls and the other recorded work, so d ≤ t. The request count n and the row count m refer to different experiments. Realising the projected law requires accounting for the rows used by the actual wallet.

Let D(n,q) be the transcript privacy bound below, B the assumed commitment binding curve, and C the probability that the client requests conflicting instructions for the same origin. I obtained the following [reduction](d1route/Reduction.lean) with U = 2²⁵⁶.

    a = ceil(U/p⁵)/U
    c = a/(1 − pa)
    f = max(1, (ap⁵)^58, (c(p⁵ − p))³)
    s = Q + 1124n
    A = D(n,Q) + 1369ns/U + sf·659/(1000·2¹³³) + (binom(s,2) + s(s+1))/U
    K = (2d(t−d) + 2d² + 1 + kh)/p⁶ = (2dt + 1 + kh)/p⁶
    b(z) = p¹⁴/(p²⁴ − z)
    N(z) = min(1, (2 binom(z,2) + z)b(z))
    S(z) = min(1, (9 binom(z,2) + 2z)b(z))
    R = min(1, A + K + N(t+4) + S(t+6))
    F = min(1, A + K + N(t+4) + S(t+6) + B(t+6))

N and S are the assumed nullifier and D1 salt collision curves over this work range. The [key count](d1route/Audit.lean) includes every candidate comparison on the shared history. The joint event includes failure to recover a valid ledger with distinct salts and nonempty commitments, or acceptance of an unauthorised spend matching a protected commitment or nullifier.

| Event or comparison | Proved upper bound under the hypotheses |
|---|---|
| Failure to explain the accepted offers | min(1, A) |
| Unauthorised redirect by nullifier | R |
| D1 ledger event and the stronger joint event, each | F |
| Joint event or change against any requested instruction | min(1, F + C) |
| Joint event or refusal | min(1, F + δ) |
| Transcript distance with the same public refusal signal | D(n,r) |
| Transcript distance against an always-running simulator | D(n,r) + δ |

For any safety bound L, counting refusal as failure costs at most min(1, L + δ). The matched simulator receives the refusal decision and, on success, the same public payment and disclosure interface. Applying a common function to the joint view preserves the privacy bound. The key vector in the joint distribution permits conditioning the comparison on the same keys. The privacy claim concerns simulation given these disclosures.

For the exact [privacy formula](model/Hypotheses.lean#L106-L123), put M = 2²¹ and j = 151,520,000. The retry factor g comes from the [four rank tests](lean436/Priv/P12/Fibre.lean#L70-L71).

    ρ = 188190/(M−20) + (15870/p)(ap⁵)^10(cp⁵)³ + (8192+54176+99566)c + 2a + 3(pa)^16 + 3c + 2^(−679)
    g = Σ_{i=0}^7 ρ^i
    λ = 8(3/U + 29591/2^496) + 24576((U mod p⁵)/U)²
    D(n,q) = n((j² + 200(1+q+2²⁸n))/U + λ) + ((nj)² + (126+491g)nq)/U + 24n(3(M/2)q² + (M−1)q + Mqnj + Mq²)/U²

## The two histories

In the [separate D1INST ledger](d1route/Chain.lean), the pool records a deposit of 1,000 in lane three at pair zero. The transfer pays 600 and a fee of 37, leaving 363. The withdrawal spends the 363 and pays 300 and a fee of 37, leaving 26. I proved both input links, the owner and amount assignments, all required sentinel checks, distinct nullifiers and four distinct salts. I constructed the [pool snapshot](d1route/Snapshot.lean) with both entries as authenticated prior spends. The observer records the latest request first, so the request list is [1,0] and the settlement order is [0,1].

I proved both registry conditions for the deposit and the two change notes. For [the corresponding family of ledgers](d1route/Family.lean) I also proved the registry conditions on every supported successful recovery tape assuming the linked input keys, salts, owners, ledger shape and request history. If the recipient owner equals the account owner at another draw, the wallet must include the recipient note too. I proved that the separate test ledger satisfies the link conditions and that its recipient has a different owner.

The archived chain starts at lane zero, includes seven setup deposits and pays 250 on withdrawal, leaving 76. I checked all 29 file hashes, compared the opened notes across both spends and imported both exact statements and proofs as sized byte lists. I proved that the two routes disagree on both final amounts. The [accepted-verifier witness](d1route/Linked.lean) requires both PIN-4 replays on a common recorded trace, the requested bytes, the change path and a supported wallet outcome recording both successful prover results. Given this witness and the initial deposit history, I proved how to insert both accepted indices in order and recover the two valid entries on a matching successful tape. Each payment verifies and settles in a single transaction after staging.

| Archived input | Statement SHA-256 prefix | Proof SHA-256 prefix |
|---|---|---|
| Transfer | `c50f8436ea193914` | `1a8abaacd0eb3b0e` |
| Withdrawal | `05187698280a371e` | `049373489fd484fb` |

## Remaining obligations

Target not yet established. The objective remains more than 128 classical bits without grinding within 1,300,000 CU for verification and settlement. Applying the theorem to the compiled candidate requires a uniform wallet instance with the stated preflight, seed and masking laws, the actual refusal mass, the linked accepted replays and recovery tapes, authenticated histories and registry coverage across the campaign, complete work records and the projected ideal law. The collision and binding assumptions, the SHA-256 birthday limit, and correspondence with the compiled prover, verifier and pool remain open. An implementation that first refuses after a visible payment needs a privacy argument for the preceding transcript. I made no new CU measurement.

## Reproduction

On branch `v2-128-d1route`, the theorem is `V2Model.D1Route.secureD1Adaptive`. The [source record](d1route/results.txt) identifies the Lean sources, UNLINK2 revision and linked fixture revision. Keep the Git objects from `archive/v2-128-unlink2` and `archive/v2-128-chainfix` available. The latter contains `docs/v2-128/CHAIN-FIXTURES.md` and `pin4/chain-fixtures.tsv`. I adapted the guarded averages from MODEL5 at `855b747206c`.

I ran the candidate pin check from the repository root. All 35 checks passed. With Lean 4.36.0-rc2 on Linux, all 16 [focused compiles](d1route/checks.tsv) exited zero. I measured 39.67 seconds summed over the final successful run of each target, peak individual RSS 4,780,912 KiB and zero swaps. The 67 [axiom reports](d1route/axioms.tsv) contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. I reused the D1SOUND and D1INST dependencies. Each single-file compile ran in its own user scope with 6 GiB high, 8 GiB maximum and zero swap allowance.

From `docs/v2-128`, set `WORK` to a fresh Lake workspace with its own absolute `lib` first on `LEAN_PATH`, followed by the [D1INST](D1INST.md) and [D1SOUND](D1SOUND.md) caches and their dependencies. The staging script emits the files in dependency order.

```sh
set -eu
python3 -B d1route/stage.py "$WORK/src" > "$WORK/targets.sha256"
python3 -B d1route/stage.py "$WORK/src" --check
cp d1sound/one.sh "$WORK/one.sh"
(
  cd "$WORK"
  while read -r digest target; do
    bash one.sh "${target%.lean}"
  done < targets.sha256
)
python3 -B d1route/receipts.py "$WORK/logs" d609880f234
```
