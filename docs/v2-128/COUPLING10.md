# Privacy of a payment campaign

Target not yet established. For the projected client view I obtained the following [upper bound on distance from the simulator](coupling10/Compose10.lean), with the same input validity and reverse bits hypotheses as in [COUPLING9](COUPLING9.md).

\[
d \le R+\varepsilon,\qquad R=\operatorname{privacyLimit}+2^{-211}<2^{-130.24},\qquad \varepsilon=\varepsilon_{\rm rank}+\varepsilon_{\rm stop}+\varepsilon_{\rm bytes}.
\]

I use an empty initial reservation ledger, at most \(2^{20}\) payments, eight attempts per payment and \(2^{96}\) external queries. The projection retains the key and public client output. The distance concerns this projection alone. I count each unmarked campaign at most once under the [priority rule](coupling9/Mass9.lean) for the three events.

I separated two cases of the rank event for which I can count exceptional sets under independent sampling. Write \(D\) for the probability of an unmarked campaign with a rank discrepancy admitting either of the following representations of the inactive indicator.

* All query coefficients vanish.
* At most ten query nodes have nonzero coefficients and all the circle coefficients vanish.

I average over keys as in the definition of \(\varepsilon\). Under the probability hypothesis for individual visits below, I proved in Lean that

\[
\varepsilon \le D+\varepsilon_{\rm stop}+\varepsilon_{\rm bytes}+\tfrac34\,2^{-130}.
\]

Consequently the [branch and publication hypotheses](coupling10/Compose10.lean) together with \(D\le\tfrac94\,2^{-130}\) and the individual visit bound suffice for \(\varepsilon\le3\cdot2^{-130}\). With these hypotheses the projected distance is less than \(2^{-128}\). Using the [rational upper bound on the first term](coupling9/ComposeCoupled.lean), the resulting upper bound is \(620901/10^{45}+2^{-211}+3\cdot2^{-130}\), approximately \(2.8250\cdot10^{-39}\).

## Where the randomness enters

Write \(M=\mathbb F_p\) for \(p=2^{31}-1\) and \(F=\mathbb F_{p^5}\). For each of the 1,024 positions I use the [119 entries](lean436/P5/Matrices.lean#L47) before the inactive rows are balanced. By the [rank criterion](coupling8/Rank8.lean), the obstruction is that one \(M\)-linear functional on these vectors takes value one at every inactive position and zero at every active position. Once the ten extension field challenges, three circle parameters and 21 query nodes have been fixed, every entry is fixed. There is no remaining draw of a mask in this test. In the wallet, masks can affect the challenges through the transcript. Treating the 1,024 vectors as independently sampled would change the probability space.

I count representations of the indicator as a linear combination of the 119 coordinate functions. A query is in the support if any of its four coefficients is nonzero. For the count I fix the ten challenges arbitrarily and use independent uniform inputs for the [three circle draws](lean436/P6/Circle.lean#L97) and the [64 scan words](lean436/P4/Scan.lean). A failed draw or scan contributes zero. By permutation symmetry the first 21 distinct indices, when obtained, form a uniform subset of size 21. The [map to nodes](lean436/Priv/P9/Nodes.lean#L67) is injective on the domain of size \(N=2^{21}\).

The argument linking the concrete rows to the counts below is mathematical. I checked the general support inequality, the transfer from set cardinality to scan probability, the numerical estimates and the union over visits in Lean.

### The space of possible representations

Write \(j=4n+c\), with \(0\le n<256\) and \(0\le c<4\). Put \(T(z)=2z^2-1\) and let \(L_n(z)\) be the product of the iterates \(T^i(z)\) over the set bits \(i\) of \(n\), starting with the identity at \(i=0\). A query at \(z\) contributes \(v_c L_n(z)\) for a vector \(v\) of four coefficients. Since \(L_n\) has degree \(n\) and nonzero leading coefficient, the first \(m\) polynomials form a basis in degrees below \(m\). By the Vandermonde determinant, evaluation vectors at any \(m\le256\) distinct nodes are independent. The same argument applies in each of the four coordinates over \(F\).

For a circle parameter \(t\), put \(a=(1-t^2)/(1+t^2)\) and \(b=2t/(1+t^2)\). Its weight at \(j\) is \(a^{\lfloor c/2\rfloor}b^{c\bmod2}L_n(T(a))\). Each of the five coordinate projections from \(F\) to \(M\) has the form \(y\mapsto\operatorname{Tr}_{F/M}(\lambda y)\) by nondegeneracy of the trace pairing. Expanding the trace gives at most five nodes, the Frobenius conjugates of \(T(a)\). The sampler excludes \(M\). If \(T(a)\) belonged to \(M\), first \(a\) and then \(t\) would have degree at most two over \(M\), impossible in an extension of prime degree five. The denominator cannot vanish for the same reason. Thus these orbits are disjoint from the query domain. A prescribed orbit allows at most 20 parameters, since each of its five nodes has at most four preimages.

After extending scalars to \(F\), the other four weights give at most 20 fixed coordinate functions. Together with the indicator they span a space of dimension at most 21. I represent a sum of node contributions by its four coefficients at each node, combining any repeated nodes. When some nodes are fixed, I take the quotient of the space of functions of \(j\) by all four contributions at each fixed node. In the quotient the image of each remaining coefficient vector in a representation lies in the image of the same space of dimension at most 21. On any set of variable nodes whose union with the fixed nodes has size at most 256, the evaluation map into this quotient is injective.

### Representations requiring at least eleven query nodes

Fix the three circle parameters too. In a representation with least query support, distinguish eleven nonzero query nodes and let \(B\) be the other ten sampled nodes. Some coefficients on \(B\) may vanish. Fix \(B\) and quotient out its ten nodes and the at most fifteen circle nodes. For each possible distinguished set choose one coefficient vector with precisely that support on the variable nodes. I bound the number of distinct supports by \(6400N\).

For a linear family of dimension \(d\), the number of supports of size \(s\) is at most \(\binom{s+d}{s}\). In [Count10](coupling10/Count10.lean) I proved this by splitting at a coordinate that can be nonzero. Setting it to zero lowers the dimension, and deleting it from a support containing it lowers the size. I then applied Pascal's identity, which also covers vector-valued coordinates. If the chosen vectors span dimension at most 21, there are at most \(\binom{32}{11}=129024480\) supports.

Otherwise every 22 independent chosen vectors cover at least 232 nodes. With at most 231 nodes their images would be independent in dimension at most 21. Extending any \(d\le22\) independent chosen vectors to 22 therefore gives a lower bound of \(11d-10\) on their union size.

Connect supports that intersect. In each connected component the rank is at most eleven. Indeed, start with one support and add a support meeting the union and introducing a new node until the component is covered. Each addition preserves independence and adds at most ten nodes. If necessary, extend to a basis from the same component after coverage. Twelve independent vectors obtained this way would cover at most 121 nodes, whereas the lower bound is 122. For a component of rank \(1\le d\le11\) covering \(m\) nodes, I checked \(\binom{11+d}{11}\le6400m\) using \(11d\le m+10\). Summing over disjoint components proves the count.

There are at most \(\binom N{10}6400N\) exceptional samples. Dividing by \(\binom N{21}\) and bounding the eleven factors in the denominator from below, I obtained the [scan probability bound](coupling10/Scan10.lean)

\[
\alpha=\frac{\binom{21}{11}11!\,6400N}{(N-20)^{11}},\qquad 2^{23}\alpha<0.65\cdot2^{-130}.
\]

### Representations using both kinds of node

Now suppose the least query support has size \(1\le k\le10\) and there is no representation counted by \(D\). At least one circle contribution is necessary. Write \(A\) for the [upper bound on the mass of one accepted parameter](lean436/P4/Blocks.lean#L49). I use the three independent draws before the distinctness check throughout.

The probability of any coinciding pair of circle orbits is at most \(60A\), by fixing one member of each pair. For any fixed triple the coefficient vectors on at most ten query nodes span dimension at most 21, since \(22\cdot10+15\le256\). A basis chosen among them covers at most 210 nodes and every vector vanishes outside this union. The scan must hit that union, so the contribution from coinciding orbits is at most \(60A\cdot210\cdot21/N\).

For distinct orbits, choose a circle with nonzero contribution in a least support representation and fix the two other parameters. There are three choices for the varying draw. I count across all its possible values and all scans together. For \(k\le6\) the variable part uses at most six query nodes and one orbit. For \(7\le k\le10\), mark a uniform four element subset of the 21 sampled nodes. The probability that all four belong to a chosen least support is at least \(\binom74/\binom{21}4=1/171\). Count only this event, fixing the four nodes and leaving a uniform sample of 17 from the other \(N-4\). There are again at most six variable query nodes.

In each of these families, 22 independent vectors would require more than \(22(6+5)+4+10=256\) nodes including the fixed ones. Hence a basis of at most 21 chosen vectors covers all possible variable orbits and query nodes. This leaves at most \(21\cdot20=420\) possible values of the varying parameter. For \(k=1\) a separate basis covers at most 21 query nodes. For \(2\le k\le6\) the scan must hit at least two of at most 126 nodes. In the marked case it must hit at least three of at most 126 among the remaining draws. These sets depend only on the fixed data. A union over pairs or triples and the factor 171 for marking give

\[
\beta=A\left[\frac{60\cdot210\cdot21}{N}+3\cdot420\left(\frac{21^2}{N}+\binom{126}{2}\left(\frac{21}{N-1}\right)^2+171\binom{126}{3}\left(\frac{17}{N-6}\right)^3\right)\right].
\]

Using \(Ap^5\le1+2^{-100}\), I [checked in Lean](coupling10/Mixed10.lean) that \(2^{23}\beta<0.1\cdot2^{-130}\) and \(2^{23}(\alpha+\beta)<\tfrac34\,2^{-130}\).

### Adaptive visits

The [campaign inequality](coupling10/Visits10.lean) requires that for each key, visit number and attempt number, the probability over the actual campaign tape of an unmarked rank discrepancy outside the two remaining cases is at most \(\alpha+\beta\). Absence of that visit contributes zero. I proved the length bound on the list of visits and used a union bound over the indexed events before averaging over keys. This step needs no independence between visits.

The independent count applies when the circle draws and scan have their fresh joint law given the preceding data. For an adaptive client one still needs to account for prequeried and repeated oracle inputs, or transfer the joint event with an explicit error. A comparison of the [observable client laws](lean436/Priv/P14/Measure.lean) alone does not transfer an internal rank event. I have no sufficient bound on \(D\) or on this transfer error.

## Wallet inputs and replay

I traced both successful branches of [wallet preparation](wallet/src/local_payment_v2.rs#L370) in the R3 source. After checking the checkpoint root and sequence, the wallet copies the master address and deployment domain into the snapshot and the payment. It copies the current tree index into both live counters. The [withdrawal](wallet/src/local_payment_v2.rs#L502) and [transfer](wallet/src/local_payment_v2.rs#L572) branches pass these values to the corresponding trace builders and retain the returned statement and trace. I use the values after Rust conversion, including the fee conversion at line 460.

Both [builders](../../crates/aspis-statement/src/pool_v1/f5w24_trace.rs#L378) call [payment validation](../../crates/aspis-statement/src/pool_v1/f5w24_types.rs#L337). Success implies a nonzero pool and domain, a fee below \(2^{30}\) and a zero payout address exactly when the fee is zero. Withdrawal also requires a nonzero destination and an amount strictly between zero and \(2^{30}\). The [append code](../../crates/aspis-statement/src/pool_v1/f5w24_trace.rs#L342) checks equality of the two counters. In [tree validation and append](../../crates/aspis-statement/src/pool_v1/f5w24_types.rs#L110) the source has empty entries at every absent level, an empty root at index zero and room for one further leaf.

I [proved the frontier invariant](coupling10/Prepare10.lean) for the loop with these guards. At entry to level \(j\), the carry has been set exactly when the first zero bit of the old index lies below \(j\). The loop clears lower entries, writes the current path value at that bit and preserves the higher entries. This implies [public validity](lean436/P7/Validation.lean#L42) under the field identifications above, including the canonical frontier of the incremented tree. The root condition at index zero is vacuous for the new tree.

For both variants the checked sum is \(\mathrm{paid}+\mathrm{change}+\mathrm{fee}=\mathrm{input}<2^{30}\), with the recipient value in the transfer case and the public amount in the withdrawal case. Zero change is allowed. I proved both conservation equations for the values in the [two auxiliary rows](../../crates/aspis-statement/src/pool_v1/f5w24_trace.rs#L220). The builders also check the selected commitment, the explicit occupancy bit, the membership path against the anchor, the nullifier and the output commitments. They use occupancy one for two outputs and zero for a single output.

The wallet and trace builders lie outside the pinned prover translation. The source argument identifies the guards for the Lean calculation. Applying [trace reconstruction](coupling9/Wallet9.lean) still requires canonical entries throughout the 27 columns, equality of the decoded public statement and validity of all trace constraints, including the permutation, path, range and copy constraints. Fixed vector lengths and the two conservation equations alone are insufficient.

For a live attempt after circle sampling, assume the log equations, the state at slot 192 and the actual payloads at transcript rows 31 through 34. I [derived the scalar calls](coupling10/Fold10.lean) and [followed them through the scan](coupling10/Replay10.lean) under one oracle.

| Row | Payload bytes | Reply slots for scalar coordinates | State after the call |
|---|---:|---|---|
| 31 | 40 | 194 | Reply 195 |
| 32 | 240 | 197, 198 | Reply 199 |
| 33 | 272 | 201, 202 | Reply 203 |
| 34 | 2,560 | Query scan | Parent of slot 221 |

The translated scan returns the exact serialised indices on success and a transcript error on exhaustion. For a successful layout whose indices agree with the scan, I derived the final 420 inverse hint bytes. The other [publication obligations](coupling7/Replay7.lean) are equality of the first 64,472 bytes and of the 480 certificate bytes for that same layout.

I proved [a sufficient branch rule](coupling10/Branch10.lean) allowing a rank discrepancy. A circle failure must give rejection, a failed scan after successful circle sampling must give a transcript error, and after both succeed the prover must publish exactly on passing the basis, joint and balanced tests, rejecting otherwise. Under this rule and the publication equalities on model wins, both other error terms vanish. The [single attempt bridge](coupling9/Bridge9.lean#L122) supplies a classification given execution and the library contracts. For the actual wallet one must still derive material construction, the trace state, zero sum, padded replay, the initial state and row payload equalities used here, the branch rule and the publication equalities on the same tape. I have no numerical estimate for either outstanding error term.

## One transaction and the shared oracle

I used [the closed withdrawal](compose6/Withdrawal.lean#L42) to obtain [a supported sample](coupling10/Joined10.lean) with a single spend, initial vault cash 970,000 and final cash 683,000. I retained its pool history and used [the tape embedding](compose4/Tape.lean#L37) with the same oracle extension to obtain a full client trace of length \(2^{96}\). The first 1,263 entries in newest first order are the frozen trace. The complete client and settlement history agrees with one oracle on every entry.

For the three surrounding digests I used [the captured byte strings](compose6/Hashes.lean) in source order. The pool [checks the carrier](../../programs/aspis-pool/src/pair_forest_w24.rs#L1737), [prepares the marker](../../programs/aspis-pool/src/pair_forest_w24.rs#L1763), [invokes the verifier](../../programs/aspis-pool/src/pair_forest_w24.rs#L1801) and [checks the binding](../../programs/aspis-pool/src/pair_forest_w24.rs#L1418) on return. I fixed this order from the source and proved the three hash equations and the [replay identity](coupling10/Pool10.lean) for the joined history. The inner requests come from execution of the translated verifier. Inclusion in the frozen trace bounds the number of distinct pairs, while [the execution count](coupling10/Meter10.lean) also charges repetitions and covers terminating verifier errors.

| Proved upper bound | Requests with repetitions | Distinct request and answer pairs |
|---|---:|---:|
| Inner verifier on this withdrawal | 1,369 | 1,263 |
| Including the three surrounding digests | 1,372 | 1,266 |

I derived this sample without a supplied transaction plan. I retained the SHA contract for the extension of the frozen log, verifier allocations, the SDK and external agreement hypotheses and the environment, account and liveness hypotheses of the closed withdrawal. The extension assigns zero away from the specified inputs. Its SHA contract is an explicit assumption.

For at most \(2^{20}\) such bounded histories and \(q\le2^{96}\) client reads I [proved](coupling10/Joint10.lean) the combined count is at most \(2^{96}+1369\cdot2^{20}+2^{28}\cdot2^{20}\). This charges the three surrounding requests against the last allowance. A campaign derivation still needs the actual pool order and cost for arbitrary submissions, transfers and aborts, with all uses of that allowance counted together. In the privacy comparison I erase a supplied interleaving when projecting to the client view. I have yet to derive that interleaving for a general campaign or to establish the overall target of more than 128 bits without grinding within 1,300,000 compute units for verification and settlement in one transaction after proof staging.

## Where this comes from

I used branch `v2-128-coupling10` at `1f322ac000f` with [V2-PIN-5](V2-PIN-5.md) and the [R3 client](pin8/client.sha256). Both pin checks passed. For the trace builder I used the [prover source hashes](pin5/pin5-prover-sources.sha256) and for the pool the [on-chain source hashes](pin5/pin5-sources.sha256). I changed only the experimental proof files and documentation. I ran no deployment, Rust build, simulation or full manifest replay.

I checked the [staged sources](coupling10/check.sh) against their recorded hashes. To reproduce the focused checks, set `MAIN` and `ATTEMPT` to the same pinned base and open-hash packages used for COUPLING9, with the existing Lean, BCH and Aeneas environment. Run the script with `--check` in an empty directory for staging alone, or without arguments in a fresh directory to compile. The three object directories are separate. I used one scope at a time, with a 6 GiB high threshold, an 8 GiB limit and swap disabled. During development I replaced an elaboration timeout on the pool trace by proving the set inclusion for arbitrary lists and specifying the arguments to the capture lemmas.

The [74 retained runs](coupling10/runs.tsv) took 241.97 seconds in total, including 40.54 seconds for the 14 current targets. The highest measured peak RSS was 5,302,744 KiB. All exit statuses and reported swap counts were zero. I [audited](coupling10/audit.py) 250 [axiom reports](coupling10/axioms.tsv), including 36 for the current targets. The support and numerical results use only propositional extensionality, classical choice and quotient soundness. The composition and withdrawal also depend on the imported Rust, hash, account and runtime declarations listed for each theorem.

| File | SHA-256 |
|---|---|
| Compose10.lean | 4a629cbe01fc6e97872e0063ead00e35a54c052b3d2fd84b318a4ad1683cd2d4 |
| Joined10.lean | 0452b5b050a54c9e2c63a69515d2c6f66fc69f38d0bc49ad6f129b9fbb3dcdc9 |
| runs.tsv | e6470d382750830f776a751755a6bfab6cc88492a9121fb077256185a6c756b7 |
| axioms.tsv | 5247ee52c1bfb4c92e082d0da1c23f8ae5e5c956daab8bd633e64d9c42b78aac |
