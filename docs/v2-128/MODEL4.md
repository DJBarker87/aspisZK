# Faerie Gold and the composed model

**Target not yet established.** We still need concrete owner and collision estimates with justified work accounting, a binding argument at the SHA-256 birthday scale and implementation correspondence for the PIN-3 prover, verifier and pool. We have no new measurement of the 1,300,000 CU limit for verification and settlement in one transaction after proof staging. The objective remains more than 128 bits of classical security without grinding.

We proved the PIN-3 payment relation for the frozen test withdrawal and instantiated running privacy with one payment request and 1,287 oracle requests. We checked acceptance of the 65,372-byte withdrawal with the pinned native harness. **We have not proved acceptance in Lean or constructed a full instance of the composed theorem with a nonempty list of accepted spends.**

## Wire format and bounds

I used [V2-PIN-3](V2-PIN-3.md), including the verifier and pool ELF hashes beginning `682fb573` and `f1eb3289`. I made no change to Rust, the source overlays, the toolchain or the pin. I checked the verifier translation with [verifier.py](model4/verifier.py) against SHA-256 `fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c`. In `AspisV2/Funs.lean` see lines 20251, 22545–22561, 23142–23169 and 38845–38857 for the domain, tag, format checks and initial hash input.

In the [MODEL4 profile](model4/profile4.py) we use `ASPIS5FG`, variant byte 2 and seven zero bytes. We concatenate the domain and `v2-f5h-a2t-gaff-b21-q21-fg`, a zero byte and the little-endian four-byte public length. This takes 73 bytes, previously 70. The public encoding takes 2,037 bytes and the first root takes 32. The initial input therefore takes 2,142 bytes, previously 2,139. We proved [rejection of the previous magic](model4/Wire.lean) by `parseProof` and [equality of the initial input](model4/Chronology.lean) with the first recorded request. This comparison of constants and model functions leaves open the refinement of the complete translated verifier.

**No numerical security or total work bound changed.** In the byte trie I charged three additional steps for the initial input. The first frame takes 39 bytes including the two prefix bytes and the length and tag fields. I [reduced its allowance](model4/FirstRow.lean.inc) from 2,598 to 2,595 bytes including the preceding digest, leaving the other 40 allowances unchanged. The two adjustments of six operations cancel. We proved the transcript cost of 906,120 and the per-acceptance allowance of 99,014,419,355. The [work expression](campaign/Campaign.lean#L47) remains

```text
U + 5912 (Q + 1124 n) + 99014419355 k.
```

These are model operations. We used the [PRIV3 distance bound](PRIV3.md) with 8,246 free cells and both extra allowances zero. A distance estimate alone gives no classical attack-work estimate.

## Three conditional theorems

Under the specialised imports we use [secure](priv3/Secure.lean), [secure_source](model4/Source.lean) and [secure_translated](model4/Translated.lean) with `V2Model.Live.Setting`. None takes `Pin2ToPin3RelationBridge`. We retained the PIN-2 source and translated statements under names ending in `_pin2`. In all three cases we keep the premises on key sampling, campaign accounting and the cryptographic games. The source formulation also requires uniform source coins, masking and `RefinesUntilFailure` for the actual process.

For the translated variant I checked all four frozen prover files before isolating their names under `FGProver`. The raw `AspisV2Prover/Funs.lean` hash is `54792cd604c2bf59077f3d64a9c445be07f1c8cb8d715a27163623a638894a83`. Historical verifier and prover modules remain in the import closure. I used no PIN-2 iterator result as evidence about the PIN-3 helper.

We proved the [loop invariant](model4/Helper.lean) over 139 indexed updates and the final row permutation for each of two groups of 211 active rows. We still assume `Inputs` and `LocalSteps`. In particular one must prove successful power and salt-offset initialisation and the update equation for every canonical accumulator, including preservation of canonical limbs. The equality of the translated and model helper functions is conditional on those local laws. We have no unconditional refinement of the translated helper.

## Withdrawal evidence

The [fixture checks](model4/fixture.py) use the following SHA-256 digests.

| Data | Bytes | SHA-256 |
| --- | ---: | --- |
| [Withdrawal](model4/withdrawal.bin) | 65,372 | `5406a31451950239062bfde2be949c4356628421c6dbb541b08e20f745a5d628` |
| [Synthetic test trace](model4/trace.bin) | 110,592 | `3ed729db49db909aa42cd15fb1ab88185b4ae9252fb06a7bdcac859ec7a330aa` |
| [Verifier hash requests](model4/queries.bin) | 112,530 | `100ebb659c3a45e09ebdbceb1d5dfa076bcc9e5c3ed13fb5e1b02ea4630709cf` |

I used the transfer digest `aae7ac78017b7e545a838db38536475077ca02fdae05d38062f581635fef6877` only as [pin metadata](pin3/pin3-fixtures.tsv). The withdrawal has input 1,000, payout 700, fee 37 and change 263. Its append index is 5.

**Measured.** I ran the existing release binary `v2_record_fixture withdrawal` with SHA-256 `d405dba2ec0316b4907767f17999ff78404bc3b5f5d7effa2ddec199772d4291`. I captured the proof and public hash requests under the debugger. The native verifier accepted attempt 0 and rejected 672 of 672 mutations. Proof generation took 4,837.35 ms. The complete run exited 0 after 5.83 s with peak RSS 42,504 KiB and zero swaps. In a separate capture I stopped at the entry to `prove_f5w24_fixture_with_ranks` after reading the synthetic input trace. The debugger exited 0 after 0.11 s with peak RSS 34,672 KiB and zero swaps. This second capture ended before proof generation.

The trace contains 27 columns of 1,024 little-endian 32-bit words. In the query file each request has a little-endian 16-bit length. I recomputed SHA-256 for the 109,956 bytes of requests, checked all 41 frames and reconstructed three Merkle roots using 21 openings. There were 190 transcript requests, 63 leaves and 1,034 parents. These executable tests include the boundary and auxiliary cell comparisons between the captured trace and the symbolic construction.

**Proved in Lean.** We constructed the rows from the initial and absorption cells, a symbolic permutation recurrence and the final 112 rows. We [certified all 57 block outputs](model4/certificate.py) in steps of at most two rounds, sharing the zero-input result at blocks 3, 27, 28, 29 and 32. We checked all 139 link conditions, of which 113 are enabled. We proved [traceValid](model4/Valid.lean) for the original witness and [normalValid](model4/Normal.lean) after replacing the inactive row 1,023 by the negative sum of the other inactive rows. The second witness permits the privacy instantiation.

We proved [the full wire format](model4/Packet.lean), public validation, the change sentinel, indexed log order and [running privacy with one payment and 1,287 requests](model4/Recorded.lean). We formed the model bytes and oracle replies with a [deterministic generator](model4/packet.py). The binary comparisons and SHA-256 evaluations took place outside Lean.

**Open obligations.** In [Offer.lean](model4/Offer.lean) we proved that acceptance of this exact submission is equivalent to `Withdrawal.replay`. We need a `Run.Recorded` producer schedule, successful coin reads and leaves satisfying [orderedScaledOnlineAccepted](model/Bridge/Ordered.lean#L405-L418). These include the remaining sequential parser steps, the scan tuple, node reads, both claim equalities and `OrderedAccept`. The native result cannot discharge those equations.

At the fixed test key we proved the opening equality. For an arbitrary schedule we proved that one constant opening cannot satisfy `honestLink` for all keys. Its first ten words would have to equal the all-zero key and the all-one key. A complete example therefore needs a family of linked honest payments for the other keys. Given a base setting with that family, the test plan at the test keys and empty prior history there, we proved [ledgerIff](model4/Ledger.lean). A setting with `acceptedSpends testKeys view = [0]` then exists exactly when the ordered replay holds. We have neither supplied the family nor proved that replay.

## Checks and reproduction

I used Lean 4.36.0-rc2 and the source snapshot `4efe553b1c1e8d2e9d46b1384ad47ecd1d1946d7`. The [target receipts](model4/checks.tsv) include each source hash, exit status, wall seconds, peak RSS in KiB, swaps and number of printed axiom reports. The [axiom reports](model4/axioms.tsv) include the declaration names. For each of the three composed statements I obtained only `propext`, `Classical.choice` and `Quot.sound`. The extra iterator axioms in the historical translated statement concern PIN-2.

I ran each focused file separately with `lake env lean -j1 -M7000 -DElab.async=false` in a fresh user scope with `MemoryHigh=6G`, `MemoryMax=8G` and `MemorySwapMax=0`. Across the 77 successful focused targets I measured 493.23 s in total, peak RSS 5,615,016 KiB and zero swaps. This sum excludes exploratory runs and the separate historical tests. I used the prepared dependency cache. I did not replay the entire manifest.

During development I stopped an early trace aggregation after 57.12 s at 4,639,020 KiB. I separated the payment lanes and used `Pin3.copy_identity` for the copy predicate. The final `model4.Valid` compile took 2.34 s. A [kernel check](model4/WireAudit.lean) identified seven stale proof terms in the two layout and simulation profiles. A cost probe also reached its heartbeat limit. I recompiled the six affected modules from source. In the final environment I checked all 327 direct consumers selected by the audit. This check covers the listed wire constants in the imported model namespaces.

I ran all three historical files in [model/Referee](model/Referee). All three exited 1. At `BridgeProbe.lean:204` the caller uses `Bridge.Setting` in place of `Live.Setting`. At `ModelProbe2.lean:198` the caller supplies the old bridge argument. At `ModelProbe.lean:78` the setting type has changed, and the proposed wraparound example at lines 166–169 would require an out-of-range deposit position. I retained those tests unchanged. In [Probe.lean](model4/Probe.lean) I proved the running and source marginal privacy conclusions against the current interface.

From `docs/v2-128` I ran the following checks. The two manifests match. The [MODEL4 selection](replay/SELECTION-MODEL4.tsv) covers 1,293 modules, including dependencies, and has SHA-256 `07274a11021671d577c9188263061358ae9b0a53ac5b45099d13e27f6f72eacf`. The nine existing numerical rows agree exactly.

```sh
python3 -B model4/fixture.py
python3 -B model4/certificate.py --write
python3 -B model4/certificate.py --check
python3 -B model4/profile4.py model4/stage
python3 -B replay/build_manifest.py --write
python3 -B replay/build_manifest.py --check
bash replay/verify-v2.sh model4/stage --check-only
python3 -B model/evaluate.py --check
```

For a focused reproduction use the prepared Lake project and dependency search path on the build host. Set the two emission variables to the PIN-3 source roots and use a fresh build directory. Use the staged files in the MODEL4 selection order. The ordinary release replay retains the historical wire grammar.

```sh
python3 -B model4/verifier.py "$VERIFIER_EMIT_SRC/AspisV2/Funs.lean"
python3 -B model4/emission.py "$PROVER_EMIT_SRC" pin3/pin3-lean.sha256 model4/stage
python3 -B model4/verify_stage.py model4/stage
bash model4/focused.sh "$NEW_BUILD_DIR"
```
