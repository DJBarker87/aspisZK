# B3 privacy for a sampled prover

I obtained the same privacy bound \(D(n,r)\) as in [B3MODEL](B3MODEL.md). At \(n=2^{20}\) payments and \(r=2^{96}\) external oracle reads, \(-\log_2 D\) rounds to **130.24 bits**. I proved the comparison for every key in a Lean model. I constructed a family of zero-change withdrawals for which the conclusion needs no trace or coupling hypothesis.

**PIN-5 refuses those withdrawals.** In the reconstructed prover, both builders in `crates/aspis-statement/src/pool_v1/f5w24_trace.rs` reject `change.value == 0`. The transfer check is at line 392 and the withdrawal check at line 454. Both precede trace allocation. For the family below, the probability of refusal at this guard is one under every key distribution. The zero sentinel term in the privacy theorem concerns the commitment test. It cannot account for this separate refusal.

## Which requests have a trace?

In [Build.menu](b3couple/Total.lean) I took an arbitrary ten-limb spending key, the deposit salt for lane and position zero, asset 1, input 137, public amount 100 and fee 37. I computed the public fields from the same key and rows. I used the single-child pair with occupancy zero, a left path with zero siblings for the input, and an append at index zero with the empty frontier. This example concerns the payment relation. I do not assert that the input anchor occurs in a live pool history.

I constructed 1,024 rows with 27 base columns. In [trace.py](b3couple/trace.py) I specialised the symbolic permutation identities, the row equations and the enabled copy links. I used [separate lemmas](b3couple/Sparse.lean) for the initial state of a node and the unused absorption lanes, including the D1 domain at block 29. I derived the nullifier from the opening and proved that the key and salt read from the rows agree with the selected deposit. The change cells at (508, 6) and (1012, 10) both equal zero. I imposed no restriction on commitment limb 9 or any other limb.

[Scope.menu](b3couple/Scope.lean) permits an arbitrary key index for each request and any adaptive dialogue over that withdrawal family. The two premises specify the public payment and the deposit salt. The concrete client in `Build.game` requests a proof, queries the shared oracle on the proof bytes or the empty string on failure, and returns the entire result and the oracle answer. The campaign includes the requests, public replies and derived openings.

For a general game I proved privacy given a valid menu with zero inactive sums. I also proved in `Scope.noMenu` that one cannot construct a menu from the fields of an arbitrary `Redirect3.Game`. Keeping the amount at 100 and increasing the fee to \(2^{30}-1\) preserves public validation and the nullifier equation. Every witness would require an input of at least \(100+2^{30}-1\), whereas the input must be below \(2^{30}\). This obstruction holds for every key and every geometry.

## Randomness and the shared oracle

I used the PIN-5 prover as a specification. The source references below are relative to the tree reconstructed by [the PIN-5 preparation script](pin5/prepare_v2_pin5_prover.sh). The [inventory check](b3couple/inventory.py) verifies the nine pinned file hashes and [five additional source hashes](b3couple/sampler.sha256), checks the guards and domain strings, and enumerates the row positions. The SHA-256 of the ordered trace sites, written as decimal column and row separated by a space with one newline per site, is `b99c110c0c6d3b07a2a401b66ff0991ca1a542f312b8dfe4d20d23c793b24e66`.

* In `crates/aspis-r1-cost-probe/src/f5w24_prover.rs`, lines 1483–1558 and 1836–1876, the prover uses a fresh 32-byte master per payment. Attempt zero uses this master. For attempts 1 through 7 the prover hashes the retry domain, the original master and the one-byte index. I sampled the masters independently of a common uniform oracle table. I used the three fixture digests, public bytes, context and binding in the model. Only a rejected attempt leads to a retry.
* For the three salt trees I used the tag 0x7d derivation, the leaf-salt domain, the context and the tree tag. The leaf input consists of the tree seed and a little-endian 32-bit index, as at lines 385–397. Trace and field seeds use tags 0x7e and 0x7f. In the generated modules `Couple.Seeds` and `Couple.Reorder` I checked the derivation and equality of the emitted coins with the master-seed computation. The proof header is `ASPIS5F5` and the transcript domain ends in `q21-fg5`.
* The reservation at lines 1514–1521 uses a separate layout. In `crates/aspis-prover/src/state_only_hiding.rs`, lines 661–679, 749–796 and 1087–1112, the expander carries unused words into the next draw and permits sixteen candidates per M31 value. The constants in `crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs`, lines 48–49, give 214 active rows and 3,773 free cells. I counted \(3773+10\cdot1024+4\cdot1024+4(1024-214-1)=21345\) draws. In [Legacy.wordOrder](b3couple/Legacy.lean) I proved that packing each tested prefix and filling its unused suffix from the end of the tape is a permutation. The low 31 bits determine success. The high bits are retained.
* In `f5w24_trace.rs`, lines 504–581, the prover visits 8,246 cells in column order, then row order, with a separate counter. A hit consumes the entire digest even if the first word succeeds. In [Order.traceBlocks and Order.sampledCell](b3couple/Noise.lean) I proved the two-block comparison and the value written at every free site of the constructed trace. All these cells start at zero. I balanced each column on row 1023. For an arbitrary balanced menu, the model adds noise at free sites. Identifying that operation with overwriting the cells requires their initial values to be zero.
* At lines 412–527 of `f5w24_prover.rs` the prover tries two candidates per extension-field row, with byte 1 appended on the second try. I used the three column domains and the S2 row permutation. In [Order.fieldRow](b3couple/Order.lean) I matched 2,366 spare coordinates and 280 selected mask coordinates to their column and row. The other 426 helper positions still undergo the sampler check. The balancing rows are 0 for D and 1023 for the two helpers.

## The comparison for each key

I reused the checked [B3 ranks and copy equations](B3RANK.md). With a key fixed, I constructed the witness arithmetic from its rows, including the helper computation with the pole convention. In [Sample.perKey](b3couple/Campaign.lean) I compared the seeded campaign with the public simulator. First I replaced the private expansion by fresh words against the same adaptive client. In [Sample.tapes](b3couple/Coupled.lean) I extended the injection on good tapes to a permutation of the joint payment and query tapes. Outside the bounded exceptional set the complete views and execution summaries agree. I then used the masked opening law and the stopped sampler comparison. The simulator receives the public family and compiled client. It has no witness argument.

The intermediate comparison reserves 21,353 legacy draws, eight more than the source uses. It stops a trace draw after two missed blocks. In [Retry.revised](b3couple/Retry.lean) I kept successful attempts and recomputed private failures using only the first 21,345 legacy results and scanning until a successful trace block. In the model, exhaustion of the 64-bit counter gives a sampling error. I proved equality through the first terminal attempt whenever the comparison run avoids a private sampling failure. In [Retry.prefixLaw](b3couple/Running.lean) I proved this for the whole adaptive client, including later oracle reads. I marked a private failure in the comparison run by a distinct final outcome. The simulator never produces that mark. Testing the mark with both constant answers bounds every replacement on these paths by the same distance. I charged no additional error for the eight padding draws or extended scanning.

[Retry.perKey and Retry.campaign](b3couple/Running.lean) use neither an assumed `Experiment` nor an assumed `Tapes`. I retained the joint law with the keys, the history with the derived openings, the original query and payment limits, and the original \(D\). The actual comparison proceeds through the seed replacement, tape permutation and final sampling estimate. The optional [Experiment adapter](b3couple/Interface.lean) divides the proved distance into the two radii of the older interface by convex interpolation of the endpoints. Its `idealDraws` is an auxiliary distribution. I have not identified it with the fresh-word run or constructed the older single-tape `Tapes` record. In `Retry.allKeys` I applied the original `B3.campaign` to the concrete experiment.

[Sample.exactCost](b3couple/Campaign.lean) gives equality with the existing formula for all \(n,r\). The allowance remains 29,599 base draws per attempt and 151,520,128 internal calls per payment. At the stated limits the [proved interval](b3rank/Bits.lean) is \(130.235 < -\log_2 D < 130.245\). I independently recomputed the [81-row grid](b3model/grid.py) with exact fractions. For zero additional query allowances, the rounded value is 130.242761972 and the reduced fraction has SHA-256 `fd4219a0445b9e97af2afac1d799c432234d7882fdc0c7a5297cd2a49e774d6c`.

**Target not yet established.** The result concerns statistical privacy in the model. I assumed uniform independent masters and used a finite oracle table with the inherited default outside its domain. I have not proved correspondence with the compiled prover, including entropy errors, counter overflow and the exact Rust byte encodings. A source claim covering zero change requires resolution of both guards and a new pin. General transfer and withdrawal construction, batch recovery, append and pool history, concrete hash and permutation bounds, verifier and settlement correspondence and the joint security estimate remain open. The target includes verification and pool settlement in one transaction within 1,300,000 CU after staging, without grinding. I made no CU measurement.

## Checks and reproduction

Both pin gates passed, 35/35 and 38/38. On Lean 4.36.0-rc2 I checked [170 files](b3couple/checks.tsv) individually at source revision `650e42d050d8ec2f4c86d3f89e7d43272124e0c0`. For the successful checks I measured 1,011.03 seconds of summed wall time, 6,503,752 KiB maximum peak RSS and zero swaps. I counted 1,468 warnings, mainly deprecations. The [499 axiom reports](b3couple/axioms.tsv) contain only propext, Classical.choice and Quot.sound or no axioms. See the [receipt summary](b3couple/results.txt) and [source manifest](b3couple/sources.sha256).

During development, simplification of the row equations reached the heartbeat limit. I isolated node and absorption cases in `Sparse.lean`. A direct reduction in `Order.traceBlocks` reached the kernel memory limit at 7,168,496 KiB peak RSS after 26.04 seconds, exit 1, zero swaps, source SHA-256 `2218e82694be72e6c1e8789ecd236cddc1beb9578be3ef66bd99e4a02b89aa25`. I proved the identity at arbitrary length in `via` before specialising it. The final `Couple.Noise` check took 9.07 seconds and 5,541,592 KiB under the same cap.

Run the gates from the repository root. Use a fresh output directory for the reconstructed source.

```sh
set -eu
bash docs/v2-128/pin_check4.sh .
bash docs/v2-128/pin_check5.sh .
cd docs/v2-128
bash pin5/prepare_v2_pin5_prover.sh "$PWD/b3couple/spec"
python3 -B b3couple/inventory.py b3couple/spec/source
python3 -B b3model/grid.py --check
python3 -B b3couple/stage.py b3couple/work
python3 -B b3couple/stage.py b3couple/work --check
cmp b3couple/sources.sha256 b3couple/work/sources.sha256
```

Use a fresh directory in the pinned Linux Lake environment. Put its lib directory first on LEAN_PATH, followed by the checked B3RANK and B3MODEL libraries and their dependencies. Copy the contents of `b3couple/work`, the scripts `b3couple/check.py` and `b3couple/receipts.py`, and [d1sound/one.sh](d1sound/one.sh) into that directory. Each compilation uses a separate systemd scope with 6 GiB MemoryHigh, 8 GiB MemoryMax, zero swap and one Lean thread. The audit reads the existing results without recompilation.

```sh
python3 -B check.py
python3 -B check.py --audit
python3 -B receipts.py 650e42d050d8ec2f4c86d3f89e7d43272124e0c0
```
