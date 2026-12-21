# Privacy of the PIN-3 prover model

In [the running campaign theorem](priv3/Secure.lean), I compare the distribution of a masked PIN-3 prover with that of a simulator which knows the public payments. Both distributions include the wallet keys, the trace of external oracle queries and replies, the sequence of honest payment requests and the client's final output. Keeping the keys in the joint distribution allows a comparison conditional on each key before averaging. The client receives the public challenge and chooses its next request from the replies so far.

The privacy conclusion (c) of `V2Model.secure` is now `Close μ_run μ_sim (pin3PrivacyBound n Q 0 0)`. Here `Q` already includes verification queries. I use the same running distribution for all five conclusions and the same simulator tape for extraction and the two collision reductions. In particular, honest replay uses the extra equations obtained from validity of the honest witness. The [earlier theorems](model/V2Model.lean) include `secure_pin2` and the previous combination of PIN-3 acceptance and PIN-2 privacy under the name `secure_bridge_pin2`. The source and translated variants still concern the earlier prover.

## What changes in the witness

I use the [139-link payment relation](model/Bridge/Air.lean) for the prover, the terminal calculation and extraction. The common interface has 133 indices for copy constraints. At each index I require the conjunction of all enabled equations over the 139 links. The helper itself sums over the 139 indices, with a zero contribution from a pole. The offsets on the recipient links occur inside the polynomial used at the source endpoint.

Links 133 and 134 constrain the ten change salt limbs in groups of four and six. For transfers, links 135 and 136 constrain the corresponding recipient limbs after addition of the public offset. Links 137 and 138 copy the last limbs of the input and change commitments to columns 0 and 2 of row 1019. Their products with columns 1 and 3 must both equal one. The [mask comparison](priv3/Payment.lean) covers all 1,024 rows. Four more helper rows are active, leaving 813 inactive rows per helper and 8,246 free base cells. The four [rank certificates](PIN3-RANK.md) give ranks 119, 209, 91 and 319 at the surviving points. The total degree allowance for the four minors is 188,190.

For a concrete [withdrawal](priv3/witness.py) I used a note of value 200, paid out 93, returned 70 as change and charged 37. The certified nonzero limbs for the input and change allow the two inverses. I checked the [copy equations](priv3/Links.lean) and the full masked witness on the payment geometry. A separate distributional example requests this payment twice, with a query between requests that depends on the first reply. The client requests two proofs without settling either payment. I also instantiated all five conclusions together on a ledger with a prior transfer, one rejected submission and no honest proof requests.

## What the observer learns

The [public encoding](lean436/P10/Public.lean#L35-L45) includes the nullifier, the change commitment and, for a transfer, the recipient commitment. It contains neither spend salt. A deposit salt is a public function of the lane and leaf index. I fix the same public data in both experiments. The proof of closeness works for every valid, normalised witness with the specified masking arithmetic. It requires fresh independent uniform master seeds conditional on the wallet keys, and one shared random oracle. It uses no entropy assumption on note salts.

Consequently the additional term for salt derivation in the proof transcript bound is zero. I [proved](priv3/Checks.lean) that adding the same deterministic function of the joint view to each experiment preserves the bound. This includes values computed from the keys and the fixed input schedule. This comparison gives no estimate for hiding the public commitments or unlinkability of payments. Under the [derivation rule](FAERIE-V2.md#24-privacy-note-on-derived-spend-salts), anyone who learns the recipient salt can subtract the public offset to recover the change salt. Disclosure of either salt reveals the other. With the spent key and input salt one can also derive both salts and check guesses for the owner and amount against a public commitment. A statement about conditional entropy given the nullifier alone would not cover these observations together with the commitments.

The owner experiment fixes an input salt schedule before drawing wallet keys. Its interpretation for a chain in which later input salts depend on earlier secret keys needs a separate argument. Wallet delivery, compromise, selection of payments after a rejected commitment and application retries also require an explicit observation model. The collision assumptions used for the ledger do not imply secrecy of these values.

## Exact bound

Let `D = 2^256`, `N = 2^21`, `m = 151520000` and `r = Q + 1369k + 2^28 p`, where `k,p` count the two optional extra query allowances. Write `g = ∑_{i=0}^7 c^i` for the retry sum with the exact one-attempt cost `c` in [the rational calculation](lean436/Pin3/campaign.py). The eight attempts use the running counter on 8,246 free cells. Each cell can consume a second block when the first eight candidates fail. I checked that the counter starts at zero for each attempt and reads at most 16,492 blocks from the same oracle. Reordering these blocks gives the same law as the independent pairs used for simulation in the fresh randomness experiment.

With `f = (2^31 − 1)^5`, the sampling loss is `L = 8(3/D + 29591/2^496) + 24576((D mod f)/D)^2`. The exact upper bound is

```text
n L + [n(m² + 200(1 + r + 2^28 n)) + (nm)² + (126 + 491g)nr]/D + 24n[(5N/2)r² + (N−1)r + Nrnm]/D².
```

At `n = 2^20` and `Q = 2^96`, the [proved enclosures](model/Bounds.lean#L285-L320) for both conventions are strictly between `620900/10^45` and `620901/10^45`, hence below `2^−130`. The following decimal values and negative base-two logarithms are rounded from the exact fractions.

| Extra allowances | Distance bound | Negative logarithm |
| --- | ---: | ---: |
| Both zero, as in (c) | 6.20900383964997759831 × 10⁻⁴⁰ | 130.242762 |
| Both 2²⁰ | 6.20900383964999965723 × 10⁻⁴⁰ | 130.242762 |

## Scope

Target not yet established. The logarithm measures the statistical distance bound. The objective of more than 128 bits of classical attack work without grinding still requires a justified binding analysis at the SHA-256 birthday scale, concrete bounds for the owner and collision assumptions with their work accounting, and implementation correspondence for the PIN-3 prover, verifier and pool. The cost requirement remains at most 1,300,000 CU for verification and settlement together in one transaction after staging. This model calculation adds no runtime measurement. The [current pin](V2-PIN-2.md) remains unchanged.

## Where this comes from

I checked the sources at `717a7478963` on `v2-128-priv3`, with the V2-PIN-2 verifier `86bd5702` and pool `af42551c` unchanged. The [generator](priv3/generate.py) checks all 205 [layout source hashes](lean436/Pin3/sources.sha256) before placing the specialised proofs in separate namespaces. I reused the [PIN-3 payment relation](model/Bridge/Air.lean) and retained the original PIN-2 sources. To reproduce the two numerical rows, evaluate `campaign(8246, 2**20, 2**96, 0, 0)` in [campaign.py](lean436/Pin3/campaign.py) and run the file with its default allowances.

I compiled each of the 319 [recorded targets](priv3-runs.tsv) separately on the build host with Lean 4.36.0-rc2, using the pinned dependency caches and at most three jobs at once. Each invocation of `lake env lean -j1 -M7000 -DElab.async=false -R src -o lib/<module>.olean src/<module>.lean` ran in a separate user scope with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`. All final runs exited with status zero and recorded zero swaps. The largest peak RSS was 6,274,832 KiB. I compared every source digest with the [manifest](replay/SELECTION-V2.tsv) and recorded the [axiom results](priv3-axioms.tsv). Every audited PIN-3 declaration used at most `propext`, `Classical.choice` and `Quot.sound`. The earlier translated theorem retains its host axioms. I ran `build_manifest.py --write`, `build_manifest.py --check` and `verify-v2.sh priv3 --check-only`, without a full replay.

Two preliminary compilations of [the withdrawal links](priv3/Links.lean) reached the Lean memory limit while reducing concrete trace entries. Both exited with status one and zero swaps, after 39.25 s at 7,168,692 KiB and 104.22 s at 7,168,636 KiB. I separated the two groups of salt limbs and the sentinel equations into lemmas and simplified the row selector before rewriting the entries. Under the same cap the file then compiled in 2.49 s at 4,536,684 KiB.
