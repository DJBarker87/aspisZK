# A single PIN-5 prover attempt

I proved a conditional description of the bytes emitted by one translated attempt and checked the arithmetic on the recorded transfer. I could regenerate the entire certificate and its geometry hints from the public statement and the proof prefix. I could not instantiate the Lean theorem on this transfer. Its premises still include contracts for external functions whose behaviour is unspecified in the pinned translation.

## What I proved in Lean

In [Prover5End.lean](prover-refine5/Prover5End.lean), `prove_f5w24_attempt_refines_wire_of_valid` covers rejection, transcript failure and success with a 65,372-byte proof. On success I proved the layout, including the openings, padded sibling lists and geometry hints. Several fields, including the certificate bytes, are existentially quantified in the conclusion. Public payment validity supplies a 2,037-byte encoding. It does not establish the other premises.

I used [projections of the translated functions](port5b/checkpoints.py) to specify where the inputs to each calculation come from. I proved the equations for these projections alongside the corresponding steps of the original functions. At the first commitment I use the actual noised trace. At sumcheck I require successful arrival with the columns, mask coefficients and 17 challenges from that execution. For replay I use the prefix after all three path appends, the point and fold challenges, the three sampled points, the 21 queries and both components of the row 35 draw. An attempt which stops before the certificate call has no replay obligation. In the successful branch I proved that the projection reaches that call with the assembled prefix.

For a circle point with $x^2+y^2=1$ and $x\ne -1$, I proved that $t=y/(1+x)$ gives $(x,y)=((1-t^2)/(1+t^2),2t/(1+t^2))$. I derived both hypotheses from the sampler equations for each of the three points. I also proved the option and memory drop rules, removed them from the end theorem and removed the unused part of the seed derivation premise. These proofs are in [AttemptFacts6.lean](prover-refine5/AttemptFacts6.lean).

In [HonestSum6.lean](prover-refine5/HonestSum6.lean) I derived the zero sum and degree bound from a valid model trace, conditional on reaching the sumcheck call and on two pointwise identities. The mask must agree with the model mask opening, and the evaluated terminal expression must agree with the model row and helper terms. Over the Boolean cube the row terms vanish individually and the helper terms sum to zero. Summing over the remaining Boolean variables preserves individual degree at most 27, so agreement at 28 distinct field elements determines each round polynomial. I have yet to prove the two identities for the translated attempt.

## Measured on the transfer

I found another error in the earlier replay assumption. Write $D(x)=2x^2-1$ and let $x_q$ be the first coordinate of the fibre point at query $q$. The old expression for `line_z` was $D(x_q)$. In the translation the first lane is $a=4\lfloor q/4\rfloor$, the stored coordinate is $D(D(x_a))$, and the certificate uses one further application of $D$. The old expression disagreed on all 21 queries. I corrected the [replay equation](prover-refine5/WireAssemblyPart1.lean) and [certificate calculation](prover-refine5/WireAssemblyRefine.lean) using staged `AspisV2Prover/Funs.lean` lines 19827–19832, 19972–20063 and 24798–24822.

In [transfer6.py](prover-refine5/transfer6.py) I replaced the last 900 bytes with zeroes and recomputed the geometry from the queries. I matched the first 172 transcript calls through row 49, then independently computed both claims as inner products with the final message. From these values I regenerated all six certificate rounds and the geometry hints. The 480 certificate bytes and 420 hint bytes matched exactly, as did the final transcript state and the final sumcheck value.

I checked all 190 transcript queries in order against the [recording](extract6/logs.tsv) and authenticated 256 paths in each of three trees. From the first two trees I inverted the encoding to recover 27 base field columns and three extension field columns. All 210 opening values agreed with the recording. The 30 inactive sums vanished and their batch agreed with the recorded claim. On 1,024 Boolean rows all 33,792 residuals and four helper sums vanished. The unmasked sum was zero in all five limbs and the mask total agreed with the first claim. These are Python calculations on the [linked fixtures](b3replay/chain-fixtures.tsv).

## What remains open

I restored the SHA-256 equality in `SingleOracle`. In Lean I proved that the existence of any such instance is equivalent to the external fast kernel returning SHA-256 on every slice. For the reverse implication I used the pure Lean digest instance. Even on the empty slice the contract excludes a kernel returning 32 zero bytes. In staged `AspisV2Prover/FunsExternal.lean` line 317 the kernel has only a type declaration, which permits that implementation. Lines 68 and 75 likewise leave bit reversal unspecified. A finite query log cannot determine those functions on all inputs. I left the pinned declarations unchanged and added no axioms.

A Lean witness still requires the external contracts, including 13 library specifications, and concrete proofs for the statement, trace, precomputed tables, seed expansion, masks and successful draws. The terminal evaluator must implement the model, including the pair leaf constraints. The noised trace and sumcheck evaluations must agree with that model. For the padded prefix the translated verifier must return the specified challenges and state, compute the geometry and satisfy the projected opening and relation equations. The arithmetic checks above do not discharge these execution premises.

The [campaign privacy theorem](prover-refine5/Priv3End.lean) is separate. Its assumptions concern the query budget, masking and randomness law. I have no equality between the distribution of attempt outputs and the campaign model.

Target not yet established. More than 128 bits of classical security without grinding still requires a shared-oracle campaign bound including hash binding losses and correspondence between the models, compiled programs and runtime. The [PIN-5 objective](V2-PIN-5.md) includes verification and Pool settlement in one transaction within 1,300,000 CU after proof staging. I made no on-chain changes or CU measurements here.

## Where this comes from

The proof and fixture sources are at `37aae0d0057b5b507666f10b3e50879e77d960b1` on `v2-128-prover6`. I used Lean 4.36.0-rc2 and the PIN-5 verifier and prover translations with SHA-256 prefixes `323ccaad` and `6dd16b61`. The pin check passed 38 of 38 tests. I checked the 1,209 base sources and 32 prover sources against their manifests, including the generated `Checkpoints6.lean`.

| Input or result | SHA-256 |
| --- | --- |
| Staged source manifest | `adff5ed31d1867267059f1797f53ceec02a01ca7375a4b3aaf37f6e6f438e0ae` |
| Transfer proof | `8434fcae4683369229630444e47140101702ef4ebbfec5c4aa0aa55b50c4a071` |
| First 64,472 bytes | `419164372e42295f14a61b46df26d2c3e47a674e21b231dbd44fe6f8f7b6c065` |
| Prefix with 900 zero bytes | `a3beef7be6445c76a71988a43f87304a92af8f317644c52dbd7f5caee0d00ab4` |
| Regenerated suffix | `c9856edba8c08095cecd1e5cc1fd7ef27876452c2a49d05333394da3d68b8192` |

All [32 compilation targets](prover-refine5/runs.tsv) exited 0 with zero swap. Summed wall time was 831.70 seconds. Peak RSS was 7,201,024 KiB for `CommitC1C2Refine`. I compiled the package into a fresh directory, rebuilding the four affected targets after correcting the geometry. The [axiom table](prover-refine5/axioms.tsv) contains 198 reports. For the attempt theorem I found `propext`, `Classical.choice`, `Quot.sound` and 34 external declarations. For the valid-trace sum lemma and campaign privacy theorem I found only the three standard axioms. No report included `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.

The [import audit](prover-refine5/strace.txt) covered the eight axiom checks in [Probe.lean](prover-refine5/audit/Probe.lean). All successful opens of distinct `.olean` files fell within the permitted roots. Two standalone checks are outside the probe's import graph.

| Target | Exit | Wall seconds | Peak RSS in KiB | Swap |
| --- | ---: | ---: | ---: | ---: |
| Prover5End | 0 | 1.90 | 4,819,128 | 0 |
| Probe with strace | 0 | 3.35 | 4,802,784 | 0 |
| Transfer reconstruction | 0 | 7.01 | 40,804 | 0 |
| Both projected log checks | 0 | 0.25 | 40,876 | 0 |
| Both terminal checks | 0 | 0.33 | 23,936 | 0 |

For reproduction, run the gate from the repository root. Use the two raw PIN-5 emission directories, an unused staging path and a fresh build directory. On the Linux build host set `PIN5_BASE` to the matching base workspace containing `src` and `lib`, `BCHLINK_LIB` to the pinned library, `AENEAS_LEAN` to the Lean backend and `LEAN_BIN_DIR` to the toolchain bin directory. The [runner](prover-refine5/check.sh) uses these libraries through `LEAN_PATH` and writes only in the new build directory.

```bash
set -eu
bash docs/v2-128/pin_check5.sh .
V2="$PWD/docs/v2-128"
python3 -B "$V2/port5b/stage.py" --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER" --pin5-prover-dir "$PROVER" \
  "$STAGE" --tar "$STAGE.tar.gz"
mkdir "$BUILD"
tar -xzf "$STAGE.tar.gz" -C "$BUILD"
(cd "$BUILD" && bash "$V2/prover-refine5/check.sh")
scope=(systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0)
"${scope[@]}" python3 -B "$V2/extract6/generate.py" --check
"${scope[@]}" python3 -B "$V2/b3replay/terminal_witness.py"
"${scope[@]}" python3 -B "$V2/prover-refine5/transfer6.py"
```
