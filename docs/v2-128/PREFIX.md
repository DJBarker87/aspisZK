# SHA-256 calls and shared verification on V2-PIN-2

**Proved in Lean.** We bounded every finite prefix of the translated verifier by **1,369 SHA-256 calls**. We also proved recovery of fresh accepted batches when the client interleaves verification, its own queries and requests for honest proofs. We used the existing campaign error allowance once. Recovery retains the two allocation premises of the forward refinement.

**Target not yet established.** We seek more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and pool settlement in one transaction after staging. The results below concern the [two verifier questions](REFEREE-CAMPAIGN.md) at the translation and random-oracle boundaries.

We used [V2-PIN-2](V2-PIN-2.md), with verifier ELF `86bd5702ea04b279a387f6b3d7100f87548ba4b929427533b96f6989da1e1e9d`, verifier `AspisV2/Funs.lean` SHA-256 `d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1` and pool ELF `af42551c`. We changed no Rust source, overlay, binary, pin or toolchain.

## Proved call counts

In [PrefixBound.lean](campaign/PrefixBound.lean) we used the generated `Code` version of `verify_unobserved_with_slices`. By `Meter.dispatch_eq`, its evaluation agrees with the translated function for every digest handler. For counting, we used [equality of programs](refine/ExplicitVerifier.lean#L322) before evaluation. This retains each digest instruction, including repeated calls whose return values are unused.

A [Trail](campaign/Meter.lean) records the original slices and the reply to each call in chronological order. We allow arbitrary replies, even different answers to identical requests. A prefix may stop inside a bind or a loop. We embedded the [existing execution relation](refine/Execution.lean#L22), including failures, by induction in [execution_trail](prefix/OrderedCalls.lean). For a request still awaiting an answer, we may append any answer and stop immediately. In [issued_bound](prefix/WireSteps.lean) we proved the bound on the earlier responses **plus one** in this case.

We proved `Meter.prefix_bound` for arbitrary public inputs, optional slices, digest parameters and proof byte strings. We assumed neither successful allocation nor correct proof length. For each subprogram we bounded the calls up to any stop and the remaining allowance on return. At each loop continuation we proved the same inequality for the next machine state.

| Phase | Calculation | Maximum allowed |
| --- | ---: | ---: |
| Initial absorption and 27 semantic rows | 1 + 27 × 3 | 82 |
| Three out-of-domain samples with retries | 1 + 3 × 16 + 1 | 50 |
| Reseeding | 1 | 1 |
| Affine column challenges | 1 + 29 × 2 + 1 | 60 |
| Two scalar draws in each of F and G | 2 × 3 + 2 × 4 | 14 |
| Query sampling | 1 + 8 × 2 | 17 |
| Final sumcheck and folding rounds | 3 + 6 × 3 | 21 |
| Leaves across three trees | 3 × 21 | 63 |
| Parents in the first two trees | 2 × (347 + 20) | 734 |
| Parents in the last tree | 307 + 20 | 327 |
| **Total** | **224 + 21 + 1,124** | **1,369** |

We derived [the iteration limits](campaign/MeterSteps.lean) from the guards and iterator endpoints, then composed the [transcript and folding bounds](campaign/MeterTranscript.lean). The remaining local field calculations cost zero SHA-256 calls. We make no claim that one input attains all maxima.

For the [Merkle multiproofs](campaign/MeterTrees.lean), an invalid proof could fail after a long sequence of parent computations. We therefore used the sizes of the slices actually obtained by indexing. The first pair has at most 11,104 sibling bytes per tree, the third tree at most 9,824. Each successful entry to a parent traversal has between 1 and 21 live nodes.

Write L for the byte limit, p for the current offset, n for the initial number of live nodes at this level, i for the number consumed and w for the number written. With r calls left we maintained the [inequality](campaign/MeterParents.lean)

    L + 32(n − i + w) ≤ p + 32 + u r.

Here u is 32 for a single tree and 16 for the pair. A parent consumes 32 sibling bytes or reduces the live count by one. We checked the bounds before each hash, including the first hash of a pair. At the next level we start with w live nodes. The allowance for reductions is at most 21 − 1 at entry, regardless of how soon an error occurs.

In [charge_prefixes](campaign/Campaign.lean) the caller supplies k actual verifier prefixes and room for `outside + 1369 * k ≤ Q`. We derived the individual bounds and the bound on their sum. The three numerical examples use `charge_reservations` for the fixed worst-case allowance. Pool hashing and other calls outside the verifier still count towards Q.

## Proved shared-oracle result

We used [realView](campaign/Simulation.lean#L111), the projection of `Wire.real` to the client's query and answer log and the honest request indices. The client can adapt to full honest responses. Each verifier request occupies a client query slot. In [Play](prefix/WireSteps.lean) we extend the same history by any intervening queries and the next request and reply. We pass the resulting history and machine value into the continuation. In `Play.ordered` we proved that each run occupies a chronological subsequence of the history, including a distinct position for each cache hit. The universal batch statement permits retrospective selection and repetition of a run.

We proved [consistency of the combined replies](prefix/SharedExecution.lean) from the simulator's trace embedding and the pure oracle cache. Thus we can [replay an ordered acceptance](prefix/OrderedCalls.lean) through the translated function with the recorded handler. We require caller validation, matching public bytes and a matching statement, as in [Forward](campaign/Forward.lean).

For the simulator we must also exclude programmed answers on fresh accepted paths. In [Links.linked](prefix/LinkCall.lean) we derived the parent condition of [transferCall](redirect/Interleaved.lean) from every recorded acceptance. We traced the [transcript](prefix/LinkTranscript.lean) through retries, reseeding and the final rounds to the initial public absorption. For each successor we identified a recorded parent digest at offset 0, or 34 for the 66-byte reseed key. We classified the [opening reads](prefix/LinkTrees.lean) as leaves or binary branches. On tapes without a transcript digest hit we can therefore transfer all fresh reads to the pure log. Freshness means that the public bytes differ from every requested honest payment's public bytes.

For s = Q + 1,124n, [emitted_interleaved](prefix/SharedSound.lean) bounds the probability of failure by `min 1 (overhead n Q)`. Outside that event, one simulator tape in support has the same view and works for every fresh accepted batch of size j ≤ k. We recover matching payments, envelopes, proof bytes and valid spend witnesses at extraction cost at most 5,912s + 99,014,419,355j. For repeated honest public bytes we used the honest witness under the geometry premise in `realized_valid`.

In `sound_interleaved` we bounded the union of the original campaign loss and failure of this simultaneous recovery by the original `min 1 (budget + remainder)`. We retained the arbitrary simulator test and the original offer-based redirect predicate. We derived both results from the same coupling, with a single J(s) term and no independence assumption between attempts. The redirect game premise and any residual mass remain separate obligations.

## Measured checks

Both pin checks passed, 33 of 33 and 28 of 28. We compiled 19 individual targets with Lean 4.36.0-rc2 at `b35cb10c`, using cached dependencies on BUILD_HOST and separate scopes with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`. At source revision `6594f65575f60650580449401f5b482ddbf1494d` the successful checks totalled 60.74 seconds of wall time. Peak RSS was 4,619,968 KiB for `LinkTranscript.lean`. All 19 exited with status zero and recorded zero swaps. We exclude exploratory edits and stopped elaborations from these totals. We replaced ambiguous induction arguments in the transcript derivation with explicit states and evaluations.

The [campaign](campaign/runs.tsv), [interleaving](prefix/runs.tsv), [Joint](redirect2/runs.tsv) and [NonVacuity](model/runs.tsv) records include individual source hashes and measurements. We checked 51 `#print axioms` results across those targets in the [campaign](campaign/axioms.tsv), [interleaving](prefix/axioms.tsv), [redirect](redirect2/axioms.tsv) and [model](model/axioms.tsv) records. The original `Campaign.sound` uses only the three standard Lean axioms. For the translated headlines we found only the standard axioms and the five existing [verifier host declarations](replay/ALLOWLIST.tsv). We added no axioms.

We checked the nine numerical rows and matched the campaign audit output byte for byte. From the repository root we ran the following manifest checks.

```sh
python3 -B docs/v2-128/replay/build_manifest.py --write
bash docs/v2-128/replay/verify-v2.sh . --check-only
```

The selection contains 1,154 modules and 267 headline declarations. We checked the manifest without a full Lean replay. We made no CU estimates or measurements.

## Remaining obligations and the next pin

The forward recovery theorem retains [ExactReservations](refine/fwd8/DecoderBridge.lean#L472) for successful reservations of 64 and 60 elements with the empty vector preserved. The pinned translation leaves the allocator and Solana hash operations external. We cannot derive their runtime behaviour from the declarations alone. The result covers the translated control flow under the existing [refinement](IFF.md). Compiler and runtime correspondence, prover and settlement refinement, wallet entropy, authenticated history and the external work accounting remain open. We have no derivation above 128 bits from the SHA-256 birthday term or the Poseidon2 parameterisation.

**Estimated port scope.** Under [FAERIE-V2 section 6](FAERIE-V2.md#6-verifier-prover-and-wire-format-changes), we expect to reuse the loop and frontier arguments if the new extraction preserves the guard order, slot limits, 30 columns, three samples and 21 queries. With a new pin, regenerate the effectful translation and its dispatch and program equalities. Recheck the magic, domain tag, initial key length, public-byte offsets and disjoint key lengths in the provenance and programming arguments. Recheck that the 139 copy links, selector schedule and sentinel constraints use only local arithmetic. Then replay the phase lemmas and both campaign bridges against the new translation. We have proved no count for V2-PIN-3.
