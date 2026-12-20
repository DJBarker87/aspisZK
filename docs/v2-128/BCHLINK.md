# Proximity for the V2 payment verifier

I proved the proximity result for the decic field G on Lean 4.36.0-rc2 and applied the result to the V2 payment bounds. In [Proximity.lean](bchlink/BCHLink/Proximity.lean) the theorem `v2_proximity` has type `BCH25_Theorem_4_6 G`. I also proved the three bounds on the injective maps in [the concrete geometry](lean436/Geom/Codes.lean). The maps embed the circle parameter and the two folded line coordinates into G.

| Domain | Points | Maximum polynomial degree | Minimum agreements | Degree in the challenge | Exceptional elements, at most |
| --- | ---: | ---: | ---: | ---: | ---: |
| Circle | 8,388,608 | 1,024 | 101,951 | 1 | 529,212,457,110,552,515 |
| First fold | 2,097,152 | 255 | 25,488 | 3 | 399,246,391,137,247,107 |
| Second fold | 524,288 | 63 | 6,372 | 3 | 101,599,241,861,691,146 |

For each fixed tuple of received words, ArkLib bounds a single exceptional set of challenges. Outside this set, suppose a polynomial agrees with the combined word on a subset A of at least the size in the table. By exact power agreement the constituent polynomials agree with their respective words on the full agreement set of the combined polynomial. The full set contains A, so the same exceptional set suffices for every choice of A. The [parameter calculation](LEAN-BCH.md) bounds the size of this set by the original cap in each row.

## Soundness and the two directions of refinement

For the [interactive payment](bchlink/BCHLink/Soundness.lean), I proved that the probability of unexplained acceptance is at most $R \leq (7/10)2^{-133}$. In the online experiment the public payment is fixed and the user can adapt each request to the earlier answers. With $Q$ requests, the bound on the probability of acceptance without a valid extracted witness is

$$Q \cdot \mathrm{factor} \cdot (659/1000)2^{-133} + (3Q^2+Q)/2^{257}.$$

The factor corrects for the distribution of the packed challenges and is less than one plus $2^{-95}$. The upper bound is below $2^{-37}$ at $Q=2^{96}$ and below $2/5$ at $Q=2^{127}$. The [extractor cost results](bchlink/BCHLink/Cost.lean) retain their original sampling, restoration and semantic error hypotheses where applicable.

I applied the same proximity theorem to two distinct [refinement events](bchlink/BCHLink/Refinement.lean). In the [forward experiment](REFINE8.md) an accepted submission may depend on the log. The adaptive and interleaved bounds still require successful reservations of 64 and 60 quintics with the empty vector preserved. In the [reverse experiment](REVERSE.md) the failure event requires the ordered openings and the exact stopping conditions. The reverse probability bound has no remaining mathematical premise. Deriving successful execution from acceptance still requires the caller, history, library and allocation conditions of the reverse implication.

## Choice of Lean version

I kept Lean 4.36.0-rc2 and Mathlib `9d581dff` from [V2-PIN-1](V2-PIN.md). The proof of exact agreement needs polynomial identities and counts of exceptional field elements. By restricting the imports to these results I could omit the probability libraries and the executable polynomial implementation. I retained the existing [bridge](lean-arklib/BCH/Bridge.lean) and compiled its source against [the V2 definition](lean436/Sound/Query.lean).

I compared the two source trees at revision `7ebdb9459679`. The Mathlib revisions differ by 478 commits. In the Mathlib directory I counted 5,705 changed files, with 42,222 lines added and 23,249 removed from the release candidate to the release. The table counts distinct direct Mathlib imports. The last column counts files which failed to elaborate unchanged in the [five-file samples](bchlink/probes.tsv).

| Sources to compile | Lean files | Direct Mathlib imports | Changed imports | Failures |
| --- | ---: | ---: | ---: | ---: |
| Full ArkLib curve import on the release candidate | 381 | 259 | 176 | 5 of 5 |
| V2 model and verifier refinement with Aeneas on the release | 1,194 | 77 | 45 | 0 of 5 |

For ArkLib I selected five failures from the [earlier compatibility test](PORT436.md). For V2 I selected three independent model files and two Aeneas tactics whose imports were available on the release. These samples measure particular incompatibilities. They give no estimate of the proportion of files likely to fail. I compiled each file separately with `lake env lean -j1 -M7000 -DElab.async=false` and the target version's dependencies, with automatic implicit parameters disabled for ArkLib.

The migration would require checking 454 files in `lean436`, 468 in `refine` and 272 in the Aeneas and AeneasMeta libraries, before accounting for the generated verifier. Changing the Lean and Mathlib pins would also require a new extraction assessment. I chose the smaller port to the release candidate. The restricted import graph contains 180 ArkLib files and one CompPoly file. Of their 130 direct Mathlib imports, 89 changed between versions.

## Statement and axiom checks

In [Audit.lean](bchlink/BCHLink/Audit.lean) I extracted the BCH premise from each original declaration and compared the Lean expression with the type of the proved instance. I then removed exactly that binder, quantified over the remaining variables in order and compared the resulting type with the new declaration. The new names end in `_proved`. In all 36 pairs the expressions matched, including the failure events and the conclusions.

I printed both sides with `pp.all`, including one unfolding of the proximity predicate. All 36 comparisons of the proximity statement and all 36 comparisons of the remaining type gave empty diffs. The [premise of the online bound](bchlink/V2.Sound.Geom.v2_online_byteOracle.used) and [the proved instance](bchlink/BCH.proved) each occupy 4,781 bytes. The [statement hashes](bchlink/statements.tsv) record both comparisons for each bound.

The [axiom reports](bchlink/axioms.tsv) for the bridge, the field instance, the three node bounds and 31 of the 36 restatements list only `propext`, `Classical.choice` and `Quot.sound`. The other five are the forward verifier bounds. Each also depends on the host hash type, the hash function, conversion of the hash to bytes, the reservation error type and the vector reservation function.

Target not yet established. To establish more than 128 bits of classical security without grinding would require a campaign bound covering all attempts and shared hash calls, including the SHA-256 collision term, and justification of the Poseidon2 assumptions. Applying the probability results to the compiled verifier also requires correspondence between the translated functions, library operations, syscalls and compiled execution, including the adapter and pool. The worst-case cost of verification and settlement in one transaction after staging remains to be established. See [the security calculation](PROOF128.md) and [the implementation conditions](REFINE8.md).

## Reproduction

The [201 compilation receipts](bchlink/runs.tsv) refer to the Lean sources at `5bb847511b9e` on `v2-128-bchlink`. I measured 381.77 seconds summed over individual invocations. The largest peak RSS was 5,229,716 KiB for `rev/RevSemantic.lean`. The final audit took 2.44 seconds at 4,451,760 KiB. Every invocation exited with status zero and recorded zero swaps.

I compiled the [vendored dependencies](bchlink/UPSTREAM.md), the unchanged bridge and the five new Lean modules. I recompiled the fourteen reverse modules needed by the bound against the nine library definitions from the forward proof. The earlier reverse build had treated four of those operations as external declarations. Both builds have the same pinned verifier source. I reused the Mathlib and Aeneas caches and [581 compiled dependencies](bchlink/cache.tsv) from the forward and cost workspaces. The receipts cover a focused build against these caches.

First run `bash docs/v2-128/pin_check.sh .` from the repository root. On BUILD_HOST set `AENEAS_LEAN` and `LEAN_BIN_DIR` as in [the pinned model build](lean436/check.sh). Set `FORWARD` to the [forward workspace](REFINE8.md) and `COST` and `COST2` to the [original](XCOST.md) and [revised](XCOST2.md) cost workspaces. Each workspace has `src` and `lib` directories. Set `REPO` to the checkout and run the following command from an empty directory.

```sh
python3 "$REPO/docs/v2-128/bchlink/check.py"
```

The [driver](bchlink/check.py) checks the cache hashes and compiles each file with `lake env lean -j1 -M7000 -DElab.async=false` in a separate systemd scope with 6 GiB high, 8 GiB maximum and zero swap. It writes the full printed types to `statements` and runs `diff -u` for each pair.

| Input | Revision or SHA-256 |
| --- | --- |
| Lean 4.36.0-rc2 | `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` |
| Mathlib, release candidate | `9d581dfff2e41de989072ea63abf3daf69311520` |
| Mathlib, comparison release | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Aeneas | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` |
| V2-PIN-1 verifier ELF | `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d` |
| Verifier Funs.lean | `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1` |
| Nine-definition FunsExternal.lean | `85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633` |
| Printed BCH statement | `8f8b1362266f79e3882e4134ac72a9ebc0c7e3bb3fa0ad339301c8cae9f8f750` |
