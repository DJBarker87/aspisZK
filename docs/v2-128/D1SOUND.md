# Extracting a D1 payment in an adaptive campaign

I used the [PIN-4 candidate](V2-PIN-4.md) and the model of an adaptive wallet in [REDIRECT3](REDIRECT3.md). The client may receive a payment, read the proof and the recipient's delivery, then choose another request. I proved the extraction and privacy bounds for the same distribution of those interactions. In [the joint theorem](d1sound/Adaptive.lean), `V2Model.secureD1Adaptive`, I construct the simulation and the recovered spends from the D1 payment system.

## From the payment equations to a spend

The nullifier permutation ends on row 427. Its first ten words are public. I copy the full state to block 29 for change and, on a transfer, to block 32 for the recipient. Each block absorbs one domain word in lane zero and zeroes elsewhere. The domain words are `0x41530007` and `0x41530008` respectively. On withdrawal I require a zero initial state and a zero absorb vector in block 32. These cases affect both the [initial and padding equations](d1sound/Base.lean). Keeping the old zero initial state in block 29 would constrain the nullifier state.

For either enabled role let T be the resulting state. I proved that [the salt in the note](d1sound/Squeezes.lean.in) consists of words 10 through 13 of T followed by words 0 through 5. The recipient and change computations start at the same state. Neither uses the other's output. Distinct domain words alone give no disjointness guarantee for the two ten-word images.

I kept the first 133 copy links and added two state copies, four salt copies and two copies into row 1019. The columns there contain the input and first output sentinel limbs and their inverses. I proved [both directions](d1sound/Links.lean) between the 141-link predicate and the modified payment equations with these eight equalities and two inverse equations. Using the occupancy and output equations as well, I obtained nonzero sentinels for the input, the change and any transfer recipient. Given a validated public statement, the extracted witness satisfies `ProfileSpendRelation (FG.profile FG.d1)`. Its key, input salt and two output salt fields agree with the corresponding trace cells. The recipient salt equation applies only on transfer.

As in [BRIDGE](BRIDGE.md), each of the 20 append levels disables a distinct link. At most 121 links contribute, each of width at most 24. The comparison degree is at most 2,904, within 3,192. For the pole test I counted all 282 endpoints and the zero challenge. The reduced numerator has degree at most 241, so the product has degree at most 524, within 532. I therefore kept the same trial spaces and the same two-test charge 469(3,724a)² for maximum field atom a.

## Recovery and redirect

For a fresh acceptance I solve for the base trace using 256 fibres of the recorded transcript. The old off-chain extractor rechecked a payment relation that fixed block 29 to zero. I used the [metered solver](d1sound/port.py) up to the point where it reads the solution and proved validity from the D1 equations on the recovery event. The solver can return a candidate outside that event. I draw no validity conclusion there. The cost bound still includes the old allowance for the final check. A transcript of length t and k offers cost at most 5,912t + 99,014,419,355k model operations, including rejected offers. These are off-chain costs.

I used the PIN-4 magic `ASPIS5F4` and domain tag ending in `-fg4`. The initial hash input has 74 + 2,037 + 32 = 2,143 bytes. The first replay row has no payload, so I reserved four fewer trie steps there and proved the same upper bound of 906,120 operations for byte replay. I also proved rejection of the previous magic.

For an offer with the same public bytes as a requested payment, I transport the honest witness along equality of the normalised statements. For fresh offers I recover all batches on one simulator tape. A change of destination, amount, recipient, variant, fee or payout prevents a byte match with the instruction being compared. If the client requested conflicting instructions for the same origin, the submission may match a different one. I keep the probability of this conflict as a separate additive term when comparing with every request.

In the [adaptive reduction](d1sound/campaign.py) I use the D1 key term with 6h initial calls for h keys and six hidden words. Write t = Q + u for the total caller and auxiliary allowance, A for the shared simulation error, K for the key term, N and S for the nullifier and salt collision curves, and B for the commitment binding curve. I proved the following bound for the joint event including failure of extraction, an unauthorised redirect, or failure to recover a valid ledger with distinct salts and authorised consumption of honest notes.

```text
min(1, A(n,Q) + K(6h,h,k,t,6) + N(t+4) + S(t+6) + B(t+6))
```

The bound for a change against any requested payment adds the conflict probability and caps the sum at one. The ledger includes previous authenticated spends and accepted slots in settlement order. I proved that no created commitment in this ledger equals the empty value.

## Masking and privacy

I checked all 282 endpoints against the [PIN-4 schedule](pin4/faerie_v2_pin4.py). Rows 464, 475, 512 and 523 become active, giving 215 active rows and 809 inactive rows. In coefficient order I obtained 13 distinct inactive masks. Excluding the last row gives 1,023 + 2(809 − 1) = 2,639 live mask draws. The number of free base cells remains 8,246.

I regenerated the mask, helper and D minors and compared the matrices and right inverses with the [pinned certificate](v2-pin4-evidence/v2_pin4_rank_right_inverse_certificate.json). The trace minor uses the same 220 common rows. At the test points I proved ranks 119 for the trace, 209 for the helper and 91 for the mask restriction, together with rank 319 on the 744 spare D columns and rank 320 on all 1,024 columns. I used the resulting retry bound in the adaptive privacy argument.

For n honest requests and r hash queries the privacy term is the [same function of 8,246 free cells](model/Hypotheses.lean) as in PRIV3, with both extra query allowances zero. At n = 2²⁰ and r = 2⁹⁶ I bounded this expression strictly between 620900 / 10⁴⁵ and 620901 / 10⁴⁵, below 2⁻¹³⁰. This bounds the distance between the joint running and simulated distributions. I also proved that disclosing the same function of either view preserves the bound.

## Scope

Target not yet established. Applying the result to the release requires the D1 wallet and complete note registry, valid previous spends and pool markers, independent uniform keys, the seed and masking hypotheses, complete primitive work records and the stated permutation, collision and binding assumptions. The SHA-256 birthday term still saturates at 2¹²⁸ queries. Correspondence of the translated PIN-4 prover, verifier and settlement with these model inputs remains open, including the cost of verification and settlement in one transaction. I made no change to executable code or the pin.

## Measured checks

I compiled 361 focused modules with Lean 4.36.0-rc2. All exited with status zero. Summing one successful run per target gives 1,894.69 seconds, with a maximum individual peak RSS of 6,301,096 KiB and zero swaps. I recorded the [source revision and hashes](d1sound/results.txt), the [per-file measurements](d1sound/checks.tsv) and [1,212 axiom reports](d1sound/axioms.tsv). The combined theorem depends on `propext`, `Classical.choice` and `Quot.sound`. The measurements exclude exploratory checks and repeated prerequisites. I checked the existing replay manifest and the D1 selection, and all 35 candidate pin checks passed.

## Reproduction

I kept the existing names of the specialised Bridge and PRIV3 modules in an isolated source tree. The historical proofs remain in their original directories. In this tree the previous conditional theorem has the name `secureD1Conditional`. Its joint bound is a conjunct of the new theorem. The [selection](d1sound/selection.tsv) distinguishes focused modules from cached imports and four historical import boundaries. I used the MODEL4 wire refresh list for the changed literals and propagated the AIR and masking changes through their dependent proofs. I used the general trace equivalence and wallet hypotheses in place of the old concrete withdrawal example. I did not reuse the offset identity or claim a concrete PIN-4 wallet instance.

From `docs/v2-128`, use a fresh work directory and the prepared Lean 4.36.0-rc2 cache. The following commands regenerate the certificate inputs and check the focused selection. The optimised arithmetic step computes the three right inverses.

```sh
mkdir -p "$WORK"
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  rustc +1.94.1 --edition=2021 -O -C overflow-checks=yes p11_inverse.rs -o "$WORK/inverse"
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  python3 -B d1sound/certs.py "$WORK/inverse" "$WORK/certs"
python3 -B d1sound/stage.py "$WORK" --check
```

Extract `focused.tar.gz` in a fresh Linux Lake workspace. Put its absolute `lib` directory first in `LEAN_PATH`, followed by the prepared dependencies. Run `JOBS=2 python3 -B d1sound/check.py` there. Each compiler invocation has its own scope with 6 GiB high, 8 GiB maximum and no swap. To check an individual module and its predecessors, append the dotted module name. The [audit](d1sound/Audit.lean) includes the complete theorem type. From `docs/v2-128`, run `python3 -B d1sound/receipts.py "$LOGS" "$REVISION"` with the focused log directory and source revision.
