# Privacy of an adaptive D1 payment chain

I proved a bound on the statistical distance between the running D1 prover and a simulator given the same public payments and recipient disclosures. Conditional on passing the sentinel checks, the bound at 2²⁰ payments and 2⁹⁶ external oracle queries is strictly below 2⁻¹³⁰. The wallet can spend change with the same key repeatedly, and the client can choose the next request after seeing the last proof or error.

The comparison concerns what the proof transcript adds to the disclosed information. I compare the joint laws of the keys, external oracle queries and replies, requested indices and final client output. A client can record every payment, delivery and prover result in its output. I retain the keys in the comparison to allow a different test at each key vector. The client receives the initial view specified by the [game](redirect3/Game.lean) and the replies to its requests.

## From the parent payment to the next input

In [PRIV3](PRIV3.md) the wallet selected input salts from a table fixed before drawing the keys. Here the wallet starts with a deposit salt or an externally supplied salt. If account j spends a note with salt s, the two possible successors have salts D1(false, xⱼ, s) for change and D1(true, xⱼ, s) for a transfer recipient. The wallet evaluates each step with the key of the parent spender. The new owner may use a different key at the next step.

I used the [D1SOUND](D1SOUND.md) specialisation of the running prover. The 141 copy links occupy 215 rows, leaving 809 inactive rows and 8,246 free base cells. I reused the equality of the payment and masking tables on all 1,024 rows, the running counter law and the four rank certificates. The earlier name `pin3PrivacyBound` remains in the code because the free cell count and the bound on retries are unchanged.

I proved that the [input and output salts](privd1/Paths.lean) in rows 28, 492 and 444 agree with the recursive path, including the salt delivered to an enabled recipient. Each salt spans two rows. For a [D1ROUTE](D1ROUTE.md) history I follow the parent indices back to the public source. Each parent index is smaller than the child's index, so the recursion terminates even if every spend uses the same account. When requests follow the route's account, amount, root and parent assignments, I proved that each child opens the parent's change salt with the assigned owner and value. The separate recipient rule applies to transfer outputs.

The wallet specifies a menu for each key vector before the dialogue. Request indices may encode the preceding history. The client selects an index after any sequence of hash replies, disclosures and proof results. I proved by induction on [both interpreters](privd1/Adaptive.lean) that a client following enabled output paths records the corresponding chain of witness salts on every supported run. The [privacy bound](privd1/Campaign.lean) applies to arbitrary dialogues, including interleaved requests. It also holds if I append the entire salt history in chronological order to the joint comparison, reading the real salts from the witnesses and computing their counterparts from the keys and paths. The public simulator itself takes the payment family and the compiled client.

In a [three-request example](privd1/Example.lean), the client queries the first proof bytes or an error code, uses the parity of the reply to choose change or recipient, then follows change. I checked the chain on both branches assuming a passing wallet with the specified paths. Separately, I checked the path against the [single-account ledger](d1inst/Ledger.lean) at its test key. The transfer spends 1,000, pays 600 and a fee of 37, and returns 363. The withdrawal spends the 363, pays 300 and a fee of 37, and returns 26.

## Conditioning and refusal

For each request in the menu the wallet tests word nine of the input and change commitments and, on transfer, the recipient commitment. If any required word is zero the wallet refuses before the first interaction. Write G(x) for passing the whole menu and μ for the original key law. The [refusal mass](privd1/Exact.lean) for h independent uniform ten-word keys over the field of order p = 2³¹ − 1 is

    δ = Prμ[¬G(x)] = |{x : ¬G(x)}| / p^(10h).

For δ < 1 the [conditional key law](privd1/Condition.lean) assigns μ(x)/(1−δ) to each passing x and zero elsewhere. For every randomised binary test T, I proved that the probability of passing and returning true under the original law equals (1−δ) times the probability of returning true under the conditional law. The per-key privacy bound holds for every passing vector, so averaging under the conditional law costs no factor of 1/(1−δ). I assume independent uniform master seeds and a shared random oracle conditional on each passing vector, together with valid normalised witnesses, the specified geometry, openings, input values and masking arithmetic in the [D1 wallet](d1route/Wallet.lean).

Let d be the actual conditional distance and D the proved upper bound below. For the joint laws I proved the [exact dependence on refusal](privd1/Distance.lean) as equivalences of bounds for every real threshold.

| Comparison | Distance | Proved upper bound |
| --- | ---: | ---: |
| Conditioned on passing preflight | d | D |
| Original law, simulator reports the same refusal | (1−δ)d | (1−δ)D |
| Original law, simulator always runs | δ + (1−δ)d | δ + (1−δ)D |

With a common refusal the two probabilities cancel on failing keys. Against an always-running simulator a test of the refusal flag alone has advantage δ. A test of the joint law can also inspect the key vector and choose the sign of its advantage on failing keys to agree with the sign on passing keys. This last equality concerns the joint comparison. Projecting away the keys preserves the upper bounds.

The [unconditional inequalities](privd1/Bounds.lean) also cover δ = 1, when the conditional experiment is undefined. Setting δ = 0 gives D against the always-running simulator. For a desired distance B at the full budget, the always-running upper bound is strictly below B exactly when δ < (B−D)/(1−D).

## Exact campaign bound

Write n for the number of requests and r for external hash queries. The [caller log](d1route/Transfer.lean) gives r ≤ Q when the work allowance Q includes the verification queries. I set both extra query allowances to zero. For n ≤ 2²⁰ and r ≤ 2⁹⁶, I used the following expression with U = 2²⁵⁶, N = 2²¹, f = p⁵ and m = 151,520,000 internal hash calls per payment as an upper bound.

```text
a = ceil(U/f)/U
c = a/(1−pa)
ρ = 188190/(N−20) + (15870/p)(af)^10(cf)^3 + (8192+54176+99566)c + 2a + 3(pa)^16 + 3c + 2^(-679)
g = ∑_{i=0}^7 ρ^i
L = 8(3/U + 29591/2^496) + 24576((U mod f)/U)^2
D(n,r) = nL + [n(m² + 200(1 + r + 2^28 n)) + (nm)² + (126 + 491g)nr]/U + 24n[(5N/2)r² + (N−1)r + Nrnm]/U²
```

The sum g accounts for up to eight attempts. The preflight refusal precedes all attempts. I proved D(n,r) ≤ E = D(2²⁰,2⁹⁶) and

    620900/10^45 < E < 620901/10^45 < 2^(-130).

I also proved the [exact expression](privd1/Exact.lean) for E as a rational constant plus 491g/2¹⁴⁰. Evaluating the fractions gives E ≈ 6.20900383964997759831 × 10⁻⁴⁰ and −log₂ E ≈ 130.242762. These are rounded calculations of a distance bound.

## Scope

Target not yet established. The objective remains more than 128 bits of classical attack work without grinding, with verification and settlement in one transaction within 1,300,000 CU after staging. Applying the model to the compiled candidate requires an implementation of the wallet and its preflight, the actual refusal mass or elimination of refusal, the seed and masking laws, and correspondence with the compiled prover, verifier and pool. A refusal after a visible prefix would require accounting for the prefix. Unlinkability of the published commitments and nullifiers, delivery confidentiality and key compromise are separate questions. The overall security argument still needs the permutation and binding assumptions, including the SHA-256 birthday limit, and complete work accounting. I made no runtime change or CU measurement.

## Where this comes from

I checked [V2-PIN-4](V2-PIN-4.md) on branch `v2-128-privd1`. All 35 checks passed. The main declarations are `V2Model.PrivD1.campaign` and `V2Model.PrivD1.distance`. The [receipts](privd1/results.txt) identify the checked revision and the hashes of the [compile records](privd1/checks.tsv) and [axiom reports](privd1/axioms.tsv). I compared the cached sources with the 361 D1SOUND and 19 D1ROUTE records and regenerated the 24 D1 dependency sources for comparison with the D1PATH cache.

| Artefact | SHA-256 prefix |
| --- | --- |
| Verifier ELF | `ac8ac849` |
| Pool ELF | `f1eb3289` |
| Verifier, prover and pool translations of Funs.lean | `ece31aa1`, `24c8e54d`, `d9243c1d` |

I measured 20.58 seconds summed over the eight final single-file compiles with Lean 4.36.0-rc2. Each exited zero, with peak individual RSS 4,746,252 KiB and zero swaps. The 49 axiom reports contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. I reused cached dependencies. Each compiler invocation ran in a separate user scope with 6 GiB high, 8 GiB maximum and zero swap allowance.

From `docs/v2-128`, set WORK to a fresh build workspace with the [D1PATH](D1PATH.md) Lake environment. Put the workspace's absolute lib directory first on LEAN_PATH, followed by the coherent D1PATH library and its D1INST and D1SOUND dependencies.

```sh
set -eu
mkdir -p "$WORK/src/privd1" "$WORK/lib"
cp privd1/*.lean "$WORK/src/privd1/"
cp d1sound/one.sh "$WORK/"
(
  cd "$WORK"
  for name in Condition Bounds Paths Campaign Adaptive Example Exact Distance; do
    bash one.sh "privd1/$name"
  done
)
python3 -B privd1/receipts.py "$WORK/logs" 81270f1d704
python3 -B privd1/calculate.py
python3 -B privd1/calculate.py --fraction | sha256sum
```

The SHA-256 digest of the reduced ASCII numerator and denominator separated by a slash, without a newline, is `9c7153d9edce95121852f33e6974fe5edb37685f4401a7970f98fa87207448a7`.
