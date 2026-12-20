# A finite probability model for V2 soundness

For a single transcript with independent uniform challenges I proved a conditional soundness theorem for the abstract V2 verifier. Outside the fifteen charged events, acceptance implies that a unique joint list member agrees with the three out-of-domain answers. I proved that the extractor recovers all 27 base columns and that the trace satisfies the abstract algebraic intermediate representation (AIR). The [hypotheses](#hypotheses-of-the-acceptance-theorem) specify the bases, the polynomial identities and the relation between the row equations and the AIR.

For the earlier probability model, I proved in Lean that the probability of losing an algebraic discrepancy, confusing two candidates at all three out-of-domain points or missing joint interpolation is at most R, the sum of the fifteen charges in [PROOF128](PROOF128.md). In [Record.lean](lean/Sound/Record.lean) I obtained

    Pr[model failure] ≤ R < 2⁻¹³³.

The probability bound for the earlier event covers any adaptive strategy in the model below and assumes [BCH+25, Theorem 4.6, pp. 28–29](https://eccc.weizmann.ac.il/report/2025/169/download/#page=28) with the numerical specialisation below. I obtained −log₂ R ≈ 133.546341 by exact rational arithmetic followed by a rounded logarithm in [proof128.py](proof128.py). There is no grinding factor.

## The fields

In [Field.lean](lean/Sound/Field.lean) I proved primality of p = 2³¹ − 1 by the Lucas–Lehmer test. I counted p⁵ elements in the quotient of M[X] by X⁵ − X − 6, where M = Fₚ. To prove irreducibility, suppose a monic factor of degree one or two exists. An irreducible divisor of this factor gives a root x in a field of size p or p². In either case x^(p²) = x. Since 2⁶² + 1 = 2³² + p², for x ≠ 0 I can cancel x in x^(2⁶²) · x = x^(2³²) · x^(p²) to obtain

    x^(2⁶²) = x^(2³²).

For x = 0 both sides vanish. I ruled out the equality for every root by computing an inverse of the difference modulo the quintic. In increasing order of degree the inverse has coefficients (912288033, 1247353118, 84641672, 69890101, 236138597).

In [QuinticStep.lean](lean/Sound/QuinticStep.lean) I proved the multiplication rule for five coefficients in any field of characteristic p at a root. The product has degree at most eight, so replacing X⁵ by X + 6 once in each high term suffices. In [Powers.lean](lean/Sound/Powers.lean) I applied the rule to 62 squarings and two products with the inverse. Each numerical equality concerns a single reduced product. The two final products differ by one. I initially compared the left side with x times the right side. I corrected the exponent identity and regenerated the inverse before applying the degree argument.

In [Quintic.lean](lean/Sound/Quintic.lean) I proved irreducibility of the quintic and hence obtained the field F. Since p⁵ is 3 modulo 4, −1 is a nonsquare in F. Applying the earlier quadratic result gives the field G = F[Y]/(Y² + 1) of order p¹⁰. The original tower theorem takes quintic irreducibility as an argument. The new field result supplies the proof.

## The joint list

Fix injective evaluation nodes and a received vector at each node. A tuple of polynomials of degree at most d qualifies if every column agrees with the received vector on at least T common nodes. In [Johnson.lean](lean/Sound/Johnson.lean) I chose T matches for each of s distinct tuples. Two tuples differ in some column, so by the polynomial root bound their chosen sets intersect in at most d nodes. If cᵢ counts the chosen sets containing node i, then Σ cᵢ = sT. Counting ordered pairs in Σ cᵢ² and applying Cauchy–Schwarz gives

    (sT)² ≤ n Σ cᵢ² ≤ n s (sd + T − d).
    T² > nd  ⇒  s ≤ ⌊n(T − d)/(T² − nd)⌋.

An infinite family would contain a finite subfamily larger than the bound. I therefore obtained the entire list as a finite set, for any number of columns. In [ListCaps.lean](lean/Sound/ListCaps.lean) I evaluated the three floors.

| Domain | n | d | T | T² − nd | List cap |
|---|---:|---:|---:|---:|---:|
| Circle in rational coordinates | 8,388,608 | 1,024 | 101,951 | 1,804,071,809 | 469 |
| First line | 2,097,152 | 255 | 25,488 | 114,864,384 | 460 |
| Second line | 524,288 | 63 | 6,372 | 7,572,240 | 436 |

At the out-of-domain stage of the field model, the strategy specifies a received word with 30 columns over F before the triple is drawn. I construct the full list over F from the word. The generic list bound applies over G as well. For the other stages I allow up to 469 discrepancy polynomials per candidate test. This limit is part of the message type. For the early copy tests the relevant list is the projection onto the first commitment, since the prover chooses the two helpers later.

## The challenge sequence

In [Transcript.lean](lean/Sound/Transcript.lean) I take a uniform element of the finite product of the fifteen challenge spaces in transcript order. At a given stage the prover chooses the message as a function of the earlier coordinates. For a group of successive rounds the strategy specifies a function of the prefix within the group. The current and later coordinates in this prefix are replaced by fixed values. For the simultaneous batch I can fix the other 28 coefficients when testing any one direction.

In [Sampler.lean](lean/Sound/Sampler.lean) I sum over the other coordinates of a product to pass from a fixed message to an adaptive strategy. A draw in F has mass 1/p⁵ and a draw in G has mass 1/p¹⁰. I proved that both masses fit the earlier charges

    a = ⌈2²⁵⁶/p⁵⌉/2²⁵⁶,     b = a²,     c = a/(1 − pa).

For the out-of-domain parameters I take three independent draws in F outside the image of M. Each atom has mass 1/(p⁵ − p) ≤ c. For two distinct tuples to agree at all three parameters, all three must be roots of the same nonzero column difference. I derived the product law and applied [OOD.lean](lean/Sound/OOD.lean) to obtain C(469,2)(1024c)³ = 109746(1024c)³ before duplicate rejection.

For the queries I take one uniform 21-element subset of the 2,097,152 first-line positions. Given a common success set of size at most 25,487 fixed before the draw, the chance of sampling only successes is at most H = C(25487,21)/C(2097152,21). The rounded value of −log₂ H is 133.624793. In [Numbers.lean](lean/Sound/Numbers.lean) and [Charges.lean](lean/Sound/Charges.lean) I bounded H by 0.659 · 2⁻¹³³ and the other fourteen charges together by 0.04 · 2⁻¹³³.

### What counts as failure

For a fixed strategy p and tape w, write tᵢ for the message p chooses from the coordinates strictly before i. In [Failure.lean](lean/Sound/Failure.lean) I define the event by

    failure(p,w) ⇔ (∃ i, lostᵢ(tᵢ,wᵢ)) ∨ miss(t_batch,t_fold₀,t_fold₁,t_queries,g,α₀,α₁,q).

In the first disjunct I count the two copy cancellations together, the scalar and successive polynomial cancellations, a false initial masked sum propagated to a correct terminal value, a triple coincidence, and either affine projection cancellation. The fold terms here count only polynomial cancellation. The query term is false.

In the second disjunct q must lie in the proposed support S. There must exist a constant column, 29 further columns, their affine combination B, a first line word V and a final polynomial f of degree at most 63. The batch directions must have the stated slopes and value B at g. The two pointwise tests must hold throughout S. I require the two implications from channel interpolation to word interpolation, on every parent set for V and on S for B. Under these conditions I count a miss if 4|S| < 101,951 or some column has no degree-1,024 ambient interpolant on the four children of S.

The union of the fifteen charges also counts exceptional lifts on unrelated sets and masked cancellations in intermediate rounds. I proved inclusion in that union. Even when all thirty columns interpolate, a failure to interpolate the channels of V on the parents of S can prevent recovery of the final message. The original miss predicate alone gives no channel conclusion in this case.

A strategy supplies discrepancy polynomials subject to the degree and candidate limits in the table. Cancellation means that a nonzero polynomial evaluates to zero. For the two copy tests on a projected candidate I allow a degree-3,192 polynomial in λ and a degree-532 polynomial in χ chosen as a function of λ. These degrees correspond to 133 differences of degree 24, then 267 excluded denominator values and a numerator of degree at most 265. The two pairs of challenges are independent and both tests must conceal the same candidate. In [Trials.lean](lean/Sound/Trials.lean) I proved the resulting squared bound.

For the ten masked rounds I compare the sent polynomial with each true partial sum. Starting with unequal Boolean sums, suppose unequal outputs imply unequal Boolean sums at the next round. If the final evaluations agree, some round had unequal Boolean sums and equal evaluations. Applying [Rounds.lean](lean/Sound/Rounds.lean) to this round and summing over the candidates costs 270La, with L = 469.

| Group | Discrepancy or sampling event | Upper bound |
|---|---|---:|
| Copy | Cancellation in each pair for the same candidate | L(3724a)² |
| θ | Degree 32 per candidate | 32La |
| Equality | Ten successive linear tests per candidate | 10La |
| μ | Degree four per candidate | 4La |
| η | Linear per candidate | La |
| Masked sum | Ten rounds of degree at most 27 | 270La |
| Out-of-domain | Two candidates agree at all three points | 109746(1024c)³ |
| Affine batch | 29 exceptional directions and two linear tests per candidate | (29K₀ + 2L)b |
| κ | Degree seven per candidate | 7La |
| First fold | Exceptional cubic and degree six per candidate | (K₁ + 6L)b |
| Second fold | Exceptional cubic and degree six per candidate | (K₂ + 6L)b |
| Queries | All sampled positions in a small common success set | H |
| Residuals | Two degree-20 polynomials | 40a |
| Final batch | One linear test | a |
| Final rounds | Six quadratic tests | 12a |

For joint interpolation failure I require that both fold tests pass on the sampled positions, yet the 30 columns lack joint ambient interpolation on the common success set at the required threshold. The event includes the affine decomposition, the degree-63 bound for the final polynomial and the two reconstruction implications for four-point fibres. For at least 25,488 successes there are at least 6,372 distinct parents. Interpolation on the parents followed by reconstruction on their children permits interpolation on the first line. The corresponding circle set has at least 101,951 points. I then subtract the 29 interpolants from the batch to recover the constant column. In [Failure.lean](lean/Sound/Failure.lean) I used this argument to locate a failure in the query, fold or affine events. Together with the discrepancy and ambiguity cases this proves inclusion in the union of the fifteen events.

For the three exceptional sets I use the explicit hypothesis `BCH25_Theorem_4_6` in [Query.lean](lean/Sound/Query.lean). Outside at most K exceptional parameters, interpolation of a degree-D combination on any set of at least T positions implies interpolation of every component on the same set. The set may depend on the parameter. The Reed–Solomon dimension is d + 1. With ρ = d/n, γ = 1 − T/n and h = 10 + 1/2, the numerical specialisation is

    K = ⌊D((2h⁵ + 3hγρ)n/(3ρ) + h)/√ρ⌋.

For D = 1, 3, 3 in the order of the list table the caps are 529212457110552515, 399246391137247107 and 101599241861691146. The hypothesis includes these values. I checked the arithmetic separately with proof128.py. In [Opening.lean](lean/Sound/Opening.lean) I also allow two affine discrepancies per candidate, for the circle subspace and the functionals. Each has a chosen direction before sampling and a linear polynomial after fixing all the other coefficients.

## From acceptance to a trace

In [Decision.lean](lean/Sound/Decision.lean) I model the commitments as functions. A first line index consists of a parent in a set of size 524,288 and a child in a set of size four. The 2²¹ first line indices each have four circle points. I store the circle symbols after multiplication by the common rational denominator. The inverse transform on a fibre includes the corresponding rescaling.

The prover fixes 27 base columns and D before the copy draws and the two helpers before θ. The verifier checks the Boolean boundary sums of the ten degree-27 polynomials and the terminal equality on the first four claim vectors. The prover supplies the three further vectors after the simultaneous draw and before the 29 free coefficients in G. The inactive value can depend on the batch. The verifier uses κ to combine all eight claims, checks the reconstructed coefficient in each fold and checks two weighted query equations, the second through six quadratic rounds. I use the complete polynomials after reconstruction and a fixed enumeration of the uniform 21-element subset. Each prover message can depend only on preceding challenges, including the earlier coordinates within a group of rounds.

For the event of false acceptance I require acceptance and the absence of a joint tuple in the circle code satisfying the endpoint, row, helper and link equations. The verifier never consults the list or any discrepancy table. In [Guarantee.lean](lean/Sound/Guarantee.lean) I also count any acceptance for which extraction fails, yields an invalid trace or disagrees with the uniquely identified tuple. If no valid AIR witness exists, every acceptance belongs to this second event.

### The support and the two folds

Write S for the set where both pointwise fold equations hold. In [Support.lean](lean/Sound/Support.lean) I extend the earlier failure event to include a query set contained in S for which any of the following conditions fails.

* S has at least 25,488 members.
* On the parents of S, interpolation of the second cubic combination implies interpolation of each of its four channels.
* On S the same implication holds for the first cubic combination.
* On the four children of S each of the 29 affine combinations admits the corresponding implication for its constant and linear terms.

The extra cases are contained in the existing query, fold and affine charges. I proved the enlarged event is contained in the union without adding another query term. The original event and its bound remain available in [Failure.lean](lean/Sound/Failure.lean). The implication from false acceptance concerns the enlarged event.

I construct S, both channel words, the affine directions and the complete ambient OOD list from their respective prefixes in [Prefixes.lean](lean/Sound/Prefixes.lean). To prove that all queried indices belong to S, I first recover the two final claims by working backwards through the six quadratic rounds and the linear batch. Both degree-20 residual polynomials then vanish at ρ. Outside the residual charge both are zero as polynomials, so every coefficient vanishes. This argument in [QueryBinding.lean](lean/Sound/QueryBinding.lean) allows several queried indices to have the same parent.

Outside the enlarged failure event the 64 final coefficients give the interpolant on the parents of S. There are at least 6,372 parents, so equality there determines a polynomial of degree at most 63. In [Reconstruction.lean](lean/Sound/Reconstruction.lean) I reassemble four channel interpolants using the inverse on each fibre. Uniqueness identifies the folded coefficients with the given message. Applying the same argument on S recovers a circle polynomial matching the batch on all 4|S| points. Subtracting the other 29 interpolants gives the constant column. The first line word agrees with the first fold throughout S.

For field descent I interpolate on d+1 matching nodes in the smaller field. Mapping the polynomial into the extension preserves every chosen value, so uniqueness identifies the original interpolant. I applied the argument from G to F on all thirty columns and from F to M on the 27 base columns. The common set has at least 101,952 circle points, one more than the list threshold.

### Opening and semantic constraints

The affine projection of the batch to the quotient by the circle subspace is zero. Outside the projection charge every column has zero projection. For the inner product I multiplied the primal cubic by the dual with weights in order 0, 3, 2, 1 divided by four. In [Product.lean](lean/Sound/Product.lean) I proved that four times the sum of coefficients zero and four equals the incoming inner product. Applying the identity twice recovers the original inner product. Equality of the κ polynomials then fixes the seven batched evaluations, and a second affine test fixes every entry. I made no assumption about the inactive value of an individual column. In [Binding.lean](lean/Sound/Binding.lean) I proved uniqueness among all ambient candidates matching the three endpoints.

In [Semantic.lean](lean/Sound/Semantic.lean) I substituted the bound claims into the terminal equation. An incorrect initial sum would then give a lost masked sum. The coefficient of η in the initial discrepancy vanishes, so the μ polynomial also vanishes outside its charge. Its four higher coefficients are the helper sums. Its constant is the result of ten successive affine interpolations of the table batched by θ. I inverted these interpolations one coordinate at a time and recovered the zero polynomial of 33 residuals at every Boolean row.

For copy equality I project the tuple onto just the 27 base columns, since only these columns enter the endpoints. A broken producer differs from its own consumer as a polynomial and from the other consumers by the tag. If no difference vanishes at the first draw, the producer value has a pole in the signed reciprocal sum. In [Copy.lean](lean/Sound/Copy.lean) I collect repeated values before clearing denominators. The multiplicity of a producer lies between one and 133 even if other producers take the same value. Evaluation at its pole proves the numerator is nonzero. For a broken link, vanishing row residuals and helper sums therefore require a cancellation in both trials for the same projected candidate.

### Extraction and arithmetic cost

In [Extraction.lean](lean/Sound/Extraction.lean) I scan the fibres in any order without replacement and take the first 256 successes. For each of 27 columns I invert the four symbols at each success and interpolate the four channels separately. Each has degree at most 255, so the 256 nodes suffice. I proved that the resulting unpermuted base trace is exactly the trace of the pinned tuple. The extractor checks the 31 non-helper lanes and 133 link differences before returning the trace. Any returned trace satisfies the abstract relation, even on an exceptional tape.

For the algorithm in [PROOF128](PROOF128.md#cost-of-extraction) I proved in [Count.lean](lean/Sound/Count.lean) the following arithmetic bound on any scan prefix of length m.

    447m + 47,798,272 + 210,372 ≤ 985,435,588.

The terms count the two tests per fibre, a 256-row solve with 108 right-hand sides, and a transfer check. This is an analytical field-operation count. I specified the unique linear solution by Lagrange interpolation and an inverse basis map in Lean. I used the Gauss–Jordan and transfer-check counts in PROOF128. I have not verified the running time of an executable solver or included log processing in the field-operation count.

### Hypotheses of the acceptance theorem

I proved the deterministic implication in [Core.lean](lean/Sound/Core.lean) and applied the prefix construction in [Registered.lean](lean/Sound/Registered.lean). The main hypotheses have the following meanings.

| Hypothesis | Mathematical input and reason |
|---|---|
| Codes | The nodes are distinct on each domain, the circle parameters come from M and four is invertible in G. The line bases span the specified degree spaces injectively. The four-symbol inverses evaluate individual channels of an encoded block, and the circle map has degree at most 1,024. The linear parity test vanishes on the image and the coefficient reader inverts zero-parity F polynomials and respects the base embedding. These local identities specify the abstract change of basis. |
| Tables | A single strategy of the earlier probability model must supply the indicated discrepancies for every tape. Each message has the earlier degree and list limits. For a nonzero table the strategy need only register a nonzero row. For an affine discrepancy it supplies a free direction of nonzero slope unless only the constant survives. These conditions allow the previously bounded cancellations to apply to the actual equations. |
| FinalTests and SemanticTests | The true partial sums have the stated initial, consecutive and terminal equalities. The semantic total uses the mask total and the four helper sums. The final weights evaluate the last line polynomial. These equations are inputs because the terminal functions and selectors are abstract. |
| EndpointLaw | The last three weight vectors evaluate a circle polynomial at the sampled parameters after multiplication by (1+t²)⁵¹². The law applies to true evaluations independently of the prover's answers. |
| CopyTests | Each enabled link has a shared tag distinct from other tags. The two copy lanes give the cleared signed reciprocal equations away from excluded denominators. Total minus inactive gives each active sum. Positive multiplicities up to 133 are nonzero in the field. The tests use only the projected candidate for selecting a broken link. |
| RowLayout | After the row permutation the 31 public row functions and link differences agree with the abstract AIR on base columns for arbitrary mask and helper data. This connects the challenge-dependent checks to a relation independent of the challenges. |

The final, semantic, endpoint and copy equations are part of Tables. In the probability theorem the accounting strategy is fixed before the uniform tape is drawn. Choosing different tables after seeing each tape would invalidate the probability argument.

For one uniform tape I proved the conditional bound on acceptance without consistent extraction, at most R < 2⁻¹³³. The counting step assumes BCH+25 Theorem 4.6 as above. The field specialisation in [Guarantee.lean](lean/Sound/Guarantee.lean) uses the proved field orders and excludes the image of M from the three draws. The deterministic argument needs no bound on the number of exceptional parameters.

## Campaign and scope

The original [campaign theorem](lean/Sound/Campaign.lean) takes an arbitrary failure set, an inclusion in the event union, bounds for each submission and weighted bounds for external reads. I left all earlier theorem statements unchanged. For one fresh transcript I proved the inclusion for the model event and derived all fifteen probabilities. For Q = 0 and k = 1 I also applied the original theorem with a separate binding error event at each call.

For general Q and k, [FreshCampaign.lean](lean/Sound/FreshCampaign.lean) assumes that for each trial the uniform space can be written as a fresh transcript tape times a space of side information. The strategy may depend on the side information. For an external read the side information selects a single group or none. I proved that the probabilities of these choices sum to at most one and that the probability of a selected error is at most its selection probability times its row charge. For submissions I sum over the entire tape. The experiment counts any selected read error, any model failure on a submission and any binding or ordering error. With S = Q + 1369k, I assume an error probability at call i of at most (i + 2(i+1))/2²⁵⁶, starting at zero. Summing the linear and quadratic charges gives

    J(S) = (C(S,2) + S(S+1))/2²⁵⁶.
    Pr[campaign failure] ≤ Q · (659/1000) · 2⁻¹³³ + k · (7/10) · 2⁻¹³³ + J(S).

Target not yet established. For the specified payment constraints I still need to instantiate the basis and functional identities, construct the bounded tables for every prover, and derive the spend relation from the concrete AIR, including the payment selectors and copy layout. The fresh-tape experiment also needs transport from the shared hash log, including retries, repeated reads and rejected prefixes. The campaign theorem above uses the earlier failure event. Historical and ownership claims require the assumptions in [PROOF128](PROOF128.md). The implementation claim additionally requires compiled correspondence, a shared read count and a worst-case bound within 1,300,000 CU for verification and settlement in one transaction after staging, without grinding.

## Reproduction and measurements

I used Lean 4.32.0 with the built Mathlib cache in AspisFormal. From the worktree root, run the following commands. If the built project is in another checkout, change to its AspisFormal directory inside the subshell.

```sh
set -e
dir="$PWD/docs/v2-128/lean"
python3 -B "$dir/Sound/quintic_certificate.py" --check
(
  cd AspisFormal
  export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
  for name in Rounds OOD Query Numbers Charges Campaign Field Proximity \
    Sampler Trials Opening Transcript Failure QuinticStep Powers Quintic \
    Johnson ListCaps Record FreshCampaign \
    Decision Reconstruction Support QueryBinding Product Binding Semantic \
    Copy Core Extraction Count Guarantee Prefixes Registered
  do
    /usr/bin/time -l lake env lean -j2 -M6144 --root="$dir" \
      -o "$dir/Sound/$name.olean" "$dir/Sound/$name.lean"
  done
)
python3 -B docs/v2-128/proof128.py
```

The first table records the earlier targets compiled separately on macOS on branch `v2-128-lean-sound2`. Paths in the table are relative to `docs/v2-128/lean/Sound`. The revision identifies the measured source. I took wall time, maximum resident set size and swaps from each successful invocation of `/usr/bin/time -l`.

| Target | Revision | Exit | Wall seconds | Peak RSS bytes | Swaps | #print axioms |
|---|---|---:|---:|---:|---:|---|
| Rounds.lean | `0cbf6a9dec2a` | 0 | 11.09 | 1808826368 | 0 | A |
| OOD.lean | `0cbf6a9dec2a` | 0 | 2.36 | 1816985600 | 0 | A |
| Query.lean | `0cbf6a9dec2a` | 0 | 2.11 | 1800077312 | 0 | A |
| Numbers.lean | `0cbf6a9dec2a` | 0 | 2.39 | 1819115520 | 0 | A |
| Charges.lean | `0cbf6a9dec2a` | 0 | 2.26 | 1830879232 | 0 | A, B |
| Campaign.lean | `0cbf6a9dec2a` | 0 | 1.90 | 1801355264 | 0 | A |
| Field.lean | `0cbf6a9dec2a` | 0 | 7.28 | 2758344704 | 0 | A |
| Proximity.lean | `0cbf6a9dec2a` | 0 | 9.18 | 1802764288 | 0 | A |
| Sampler.lean | `d6f9181d380c` | 0 | 2.01 | 1818836992 | 0 | A |
| Trials.lean | `d6f9181d380c` | 0 | 1.97 | 1822097408 | 0 | A |
| Opening.lean | `d6f9181d380c` | 0 | 1.97 | 1819017216 | 0 | A |
| Transcript.lean | `d6f9181d380c` | 0 | 1.76 | 1808023552 | 0 | A |
| Failure.lean | `d6f9181d380c` | 0 | 1.78 | 1811365888 | 0 | A |
| QuinticStep.lean | `9112dd7815fc` | 0 | 2.42 | 2779037696 | 0 | A, C |
| Powers.lean | `9112dd7815fc` | 0 | 2.24 | 2762866688 | 0 | A |
| Quintic.lean | `9112dd7815fc` | 0 | 2.20 | 2759196672 | 0 | A |
| Johnson.lean | `ad6821d13aab` | 0 | 1.75 | 1789755392 | 0 | A |
| ListCaps.lean | `ad6821d13aab` | 0 | 1.76 | 1792491520 | 0 | A |
| Record.lean | `eb2226cf650a` | 0 | 7.85 | 2760179712 | 0 | A |
| FreshCampaign.lean | `e0282a93d288` | 0 | 1.84 | 1805631488 | 0 | A |

A denotes `[propext, Classical.choice, Quot.sound]`. The pair count in Charges.lean has B, `[propext]`, and the squaring step in QuinticStep.lean has C, `[propext, Quot.sound]`. The earlier [Model.lean](lean/Sound/Model.lean) and its original measurements are available at the base revision. The following SHA-256 digests identify the certificate and the two main results.

| File | SHA-256 |
|---|---|
| Powers.lean | `bc38a01a3085f658bce9dca9dfb434fa48e5b13e12963738292887159042dd81` |
| Record.lean | `48aa35b68734fe0ba65f014a79226de14c275ab35436d1b188503bb1e12ce8c0` |
| FreshCampaign.lean | `451d1ebeb38499b155088a9f9a7dc268292583af5780a84a642a155ecb387393` |

### Focused acceptance and extraction checks

I compiled the following files individually on macOS, on branch `v2-128-lean-sound3`. I used the existing Mathlib build and compiled only the missing local dependencies. The certificate check exited with status zero. The first group of measurements is for unchanged dependencies at `10a8c2bf8fd0`. I use the same axiom key as above. The order in the table follows the source dependencies.

| Target | Revision | Exit | Wall seconds | Peak RSS bytes | Swaps | #print axioms |
|---|---|---:|---:|---:|---:|---|
| Rounds.lean | `10a8c2bf8fd0` | 0 | 12.29 | 1806860288 | 0 | A |
| OOD.lean | `10a8c2bf8fd0` | 0 | 2.50 | 1817313280 | 0 | A |
| Query.lean | `10a8c2bf8fd0` | 0 | 1.92 | 1796636672 | 0 | A |
| Numbers.lean | `10a8c2bf8fd0` | 0 | 2.12 | 1819262976 | 0 | A |
| Charges.lean | `10a8c2bf8fd0` | 0 | 2.20 | 1829797888 | 0 | A, B |
| Campaign.lean | `10a8c2bf8fd0` | 0 | 1.82 | 1801256960 | 0 | A |
| Proximity.lean | `10a8c2bf8fd0` | 0 | 1.84 | 1802240000 | 0 | A |
| Sampler.lean | `10a8c2bf8fd0` | 0 | 1.94 | 1818083328 | 0 | A |
| Trials.lean | `10a8c2bf8fd0` | 0 | 1.85 | 1822310400 | 0 | A |
| Opening.lean | `10a8c2bf8fd0` | 0 | 1.93 | 1818771456 | 0 | A |
| Transcript.lean | `10a8c2bf8fd0` | 0 | 1.80 | 1808547840 | 0 | A |
| Failure.lean | `10a8c2bf8fd0` | 0 | 1.83 | 1810923520 | 0 | A |
| Johnson.lean | `10a8c2bf8fd0` | 0 | 1.75 | 1789394944 | 0 | A |
| ListCaps.lean | `10a8c2bf8fd0` | 0 | 1.69 | 1792344064 | 0 | A |
| Field.lean | `10a8c2bf8fd0` | 0 | 16.35 | 2748350464 | 0 | A |
| QuinticStep.lean | `10a8c2bf8fd0` | 0 | 2.88 | 2779004928 | 0 | A, C |
| Powers.lean | `10a8c2bf8fd0` | 0 | 2.53 | 2762702848 | 0 | A |
| Quintic.lean | `10a8c2bf8fd0` | 0 | 2.47 | 2760376320 | 0 | A |
| Record.lean | `10a8c2bf8fd0` | 0 | 2.55 | 2759573504 | 0 | A |
| Decision.lean | `aff62df80ab` | 0 | 11.41 | 1830912000 | 0 | A |
| Reconstruction.lean | `57a7f98bbaa` | 0 | 2.07 | 2021326848 | 0 | A |
| Support.lean | `06a21c63613` | 0 | 2.30 | 2034417664 | 0 | A |
| QueryBinding.lean | `8af7e212cba` | 0 | 2.84 | 2024177664 | 0 | A |
| Product.lean | `8af7e212cba` | 0 | 3.53 | 2026504192 | 0 | A |
| Binding.lean | `32aab35b6be` | 0 | 7.41 | 2050768896 | 0 | A |
| Semantic.lean | `478892640ad` | 0 | 5.58 | 2005270528 | 0 | A |
| Copy.lean | `d1e40f91916` | 0 | 14.21 | 2031255552 | 0 | A |
| Core.lean | `ec4a9e6e32f` | 0 | 2.89 | 2017411072 | 0 | A |
| Extraction.lean | `88792779633` | 0 | 2.64 | 2026602496 | 0 | A |
| Count.lean | `88792779633` | 0 | 2.01 | 2010906624 | 0 | A |
| Guarantee.lean | `fa630b67fd6` | 0 | 2.43 | 2761949184 | 0 | A |
| Prefixes.lean | `c2605683ea5` | 0 | 3.06 | 2773401600 | 0 | A |
| Registered.lean | `dda6c1c3e2a` | 0 | 2.24 | 2766651392 | 0 | A |

| File | SHA-256 |
|---|---|
| Decision.lean | `8803dd3ce1f446a135824bd923c933d3ffb85b8414ba81970fd7599901988a66` |
| Core.lean | `f9a2eef624f87e08fdc3d9d009b749711e502a3b4a6f01ace865e1bde02bc5f7` |
| Extraction.lean | `e1441b59c38e4af767fb2cf4cf8efa077d946ade408b1cb625338816f2460db7` |
| Count.lean | `e546c4283712bc4c6e8a81a5f9f0d4d5c8e3e6fc48ff07d9b17316560e5c7ab0` |
| Guarantee.lean | `bb6e09d9d37456826f859390b3590c894e7ce1a88308955b7a940a2b95b25eed` |
| Registered.lean | `556b5c753b3a9387e6ce5f7f736c5b793cee0259be4b642282f6ebe69e03d0dc` |
