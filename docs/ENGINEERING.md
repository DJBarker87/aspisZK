# Aspis verifier measurements and implementation history

The [paper](verifier.pdf) gives the mathematical derivations. The October reference transfer and the November transfer used different proofs. Within each experiment, comparisons on the same input are identified below.

## The October reference calculation

At the ordinary limit all ten runs stopped in the payment checks. With a 200M local limit the same program finished. The last calculation alone used 11,507,624 CU. It included constructing the weights for a sum of 1,024 terms in the eight-coordinate field.

| Reference implementation | Transfer CU | CU for the last calculation |
|---|---:|---:|
| Original | 19,335,682 | 11,507,624 |
| Use the smaller field for the line through the two points | 16,481,470 | 9,082,171 |
| Factor the weights by digits | 15,699,635 | 8,300,336 |
| Apply Karatsuba to the outer extension | 15,412,037 | 8,137,088 |
| Transpose the weight calculation | 15,078,299 | 7,803,350 |

See `docs/research/v8-r0-rust-20261009/PLAN.md` in the research archive, first run at `fcb5701990e` and the R-E3 to S4 table at `3d700effcab`. The 14,600,544 CU figure in September's `1c14e839c23` measured an isolated experimental helper.

## Reordering the rows

The next design folded the combined columns directly. See the [digit permutation](../crates/aspis-r1-cost-probe/src/transport.rs#L3-L21), [five lists of four weights](../crates/aspis-r1-cost-probe/src/weights.rs#L206-L240) and [proof of equality for every column](../proofs/foundations/core/R1D18OpeningWeights.lean#L34-L55). In [each round](../crates/aspis-r1-cost-probe/src/verifier.rs#L367-L373) the sum of coefficients zero and four must equal one quarter of the claim.

| October transfer | First call CU | Second call CU | Combined CU |
|---|---:|---:|---:|
| One fold | 3,331,310 | 3,439,672 | 6,770,982 |
| Two folds with the earlier row order | 3,541,584 | 5,714,586 | 9,256,170 |
| Two folds with the digit permutation | 2,441,407 | 2,411,848 | 4,853,255 |
| First arithmetic changes on the same two-fold proof | 1,761,907 | 1,518,494 | 3,280,401 |
| Four further rounds of improvements | 1,331,566 | 1,282,345 | 2,613,911 |

The first three rows compare designs with different splits. The last three used identical proof and public bytes. Of the 1,572,854 CU saved in the first set of arithmetic changes, 536,923 came from the queries, 531,611 from checking the relation and 332,733 from preparation. The Merkle checks cost 56 CU more.

See `d2197e35589:results/r1-precheck-20261010/REPORT-P2.md` and `31b6f19270a:docs/research/100bit-spend-path-20261013/P2-CU-RECONCILIATION.md`. These totals include 356 CU per call for the test harness. On later pool fixtures the savings were 40,517 to 40,520 CU from grouping [identical unused-row masks](../crates/aspis-r1-cost-probe/src/weights.rs#L27-L49) and 33,363 to 33,427 by factoring [two geometric progressions of length 28](../crates/aspis-r1-cost-probe/src/weights.rs#L102-L135). See `evidence/cu-savings-20261019/FINAL-REPORT.md` under the same archive directory at `3d700effcab`.

## One transfer, one change at a time

The November tests used `transfer-13` in LiteSVM 0.16.0 with Agave 4.2.1, cargo-build-sbf 3.1.13 and platform-tools v1.52. The first row is the sum of two calls at the ordinary limit. For single calls above 1.4M CU the local limit was raised to measure the overrun. All figures exclude the pool and profiling instructions.

| Build | Change | Verifier CU | Saved since previous row |
|---|---|---:|---:|
| B1 | Two calls, 1,206,856 and 1,027,069 | 2,233,925 | |
| B1 | Run both parts together without a checkpoint | 2,090,624 | 143,301 |
| B6 | Use sixteen products and four reductions | 1,747,872 | 342,752 |
| B6 / W0 | Batch the first fold and rearrange the second | 1,602,695 | 145,177 |
| W1 | Use the same fast multiplication for a prepared operand | 1,542,489 | 60,206 |
| W2 | Specialise squaring | 1,523,799 | 18,690 |
| W3 | Read values already checked in the same buffer | 1,507,796 | 16,003 |
| W4 | Count Merkle nodes while checking them | 1,470,304 | 37,492 |
| W5 | Accumulate all 26 base columns in one pass | 1,462,716 | 7,588 |
| W6 | Delay reductions in the extension columns | 1,467,684 | −4,968 |
| W7 | Accumulate the final weights together | 1,451,851 | 15,833 |
| W8 | Reduce once after adding the boundary terms | 1,443,717 | 8,134 |
| W9 | Remove the W6 change | 1,438,749 | 4,968 |
| W10 | Check both final sums in six rounds | 1,285,779 | 152,970 |
| W11 | Group products for inactive rows | 1,274,910 | 10,869 |
| W12 | Expand six factors in pairs | 1,260,414 | 14,496 |
| W13 | Write each parent hash directly into the next level | 1,226,151 | 34,263 |
| W20 | Fuse multiplication with addition and share second-fold products | 1,206,081 | 20,070 |
| W22 | Merge the paths for each tree and include the certificate in the proof | 1,188,076 | 18,005 |

Order matters. With nine products, batching saved 2,090,624 − 1,860,972 = 229,652 CU. After switching to sixteen products it saved 145,177. Adding the larger saving to the cost reduction from multiplication would count some of the same work twice.

At W11 this transfer was 90 CU below the 1,275,000 CU allowance. Another transfer still cost 1,278,522. At W12 all six were below the allowance. At W22 the range was 1,188,076 to 1,195,051.

## Correctness of the arithmetic and the combined checks

**Multiplication.** In [Rust](../crates/aspis-core/src/field.rs#L950-L991) we collect the sixteen products into four answers. In [qm31_mul_refines](../proofs/soundness/verifier-and-pool/refine/AspisQM31MulRefine.lean#L19-L29) we prove that the translated function returns the field product for canonical inputs and that the outputs are canonical too.

**Column order.** The first 26 columns contain ordinary residues. In the [last three columns](../crates/aspis-r1-cost-probe/src/one_tx.rs#L288-L306) the two from the second commitment get powers 26 and 27 of the multiplier. The last column from the first commitment gets power 28. Using the order of the bytes instead would give the wrong polynomial. we accumulate four sums of four coordinates per ordinary column. The [proof for the 416 totals](../proofs/soundness/verifier-and-pool/refine/AspisFirstBaseAccumulate.lean#L75-L90) uses the earlier scan of those same bytes and bounds the incoming totals.

**One multiplier for both folds.** Try the [counterexample](../crates/aspis-r1-cost-probe/src/one_tx.rs#L1532-L1554) before reading the proof. Two individual discrepancies cancel in the sum when chosen after the multiplier. For fixed discrepancies we [bound the exceptional set](../proofs/foundations/core/AspisPairResidualBridge.lean#L52-L56), [recover the individual equalities](../proofs/foundations/core/AspisPairResidualBridge.lean#L104-L129) and [charge for the actual sampling rule](../proofs/foundations/core/AspisPairResidualDensity.lean#L40-L85). The saving includes both folds.

**One sumcheck for two claims.** In [Rust](../crates/aspis-r1-cost-probe/src/one_tx.rs#L621-L663) we hash both claims before choosing the multiplier and each pair of coefficients before choosing the next evaluation point. In [stageCD_sound](../proofs/foundations/core/AspisFinalSumcheckModel.lean#L631-L651) we recover both sums and both sets of 22 equalities outside the exceptional choices. The [sampling bounds](../proofs/foundations/core/AspisRows40FinalDensity.lean#L28-L89) and the [translated verifier theorem](../proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean#L194-L249) address different parts of that argument. The [coverage table](COVERAGE.md) gives their scope.

## Earlier designs

* **July, V5, `75e5214a1bd`.** In the proposed mask positions 928 to 1023, the high bits change at 960. Moving the block to 896 through 991 gives B(896 + j) = B(896) B(j) for 0 ≤ j < 96, since the lowest seven bits of 896 are zero. This change concerned hiding. No CU saving was measured. See `CircleTensorBinding.lean` and `v5_mask.rs` at that revision.
* **August, V7, `5633083fd4e`.** On the same 30,192-byte proof, factoring the last pool constraints reduced the cost of that calculation from 821,667 CU to 407,973 CU. Verification alone then required 1,395,868 CU. In the current [calculation of copy constraints](../crates/aspis-statement/src/atomic_state_only_terminal.rs#L737-L790) we form each product once and add it wherever that pair occurs.
* **August to October, `860c7381623` and `c06f439c3a7`.** The August protocol required nonce searches at three checkpoints (`V7Tag73ActualGrindingQueryAccounting.lean`). The October reference design omitted them (`R0_SOUNDNESS.md`). For the [29-column calculation](../proofs/foundations/core/R1ConcreteBinding.lean#L55-L80) we allow for up to 336,869,026,622,539 exceptional choices of multiplier in the [eight-coordinate field](../proofs/foundations/core/R1OpeningSamplerBound.lean#L141-L146). For the 22 discrepancies there are at most 21 exceptional choices, so four coordinates suffice.

## Where the readings came from

The short revisions below refer to the research archive. In that checkout, run `git show 3d700effcab:docs/research/future-version/ONE-TX-EXPERIMENT.md`. The headings and line numbers refer to that snapshot. The public checkout contains the current [profile and instructions](../review/profile/README.md) for repeating the measurements in Appendix C.

| Archive lines | Builds | Source revisions |
|---|---|---|
| 44–85, 274–283 | Two calls, one call and batching | `44751d4afe7`, `9c82845beab` |
| 403–435 | W0 to W9 | `f764b9f3167`, `b6dfdb9d58b` |
| 490–578 | W10 | `a708dd7ec58` |
| 582–612 | W11 to W13 | `11212d3e6b9` |
| 654–671, 742–756 | W20 | `263f67ed05c`, `b1189d085a1` |
| 777–869 | W22 and replay through the pool | `4d90eb5f43e`, `58ff2daf4d7`, `b9dd44e9e76` |

In a local replay of two recorded settlements with the W22 format the transaction totals were 1,314,472 and 1,320,977 CU. For the later [devnet withdrawal](../review/devnet.json), the verifier used 1,148,227 CU within a total of 1,200,779. The proof was already in an account when settlement began.
