# Closing valid and material_cube_clear at the real payment: route choice

Neither route as posed closes H1 (`valid`) and H2 (`material_cube_clear_added`)
unconditionally, and no route can: the terminal polynomial that both hypotheses
quantify over is itself defined through the opaque Aeneas declaration
`core.num.U16.trailing_zeros` (an `axiom` of function type with no value law,
FunsExternal.lean:119), so every proof of H2 must take the trailing-zeros row
`I3.StdU16TrailingZerosAdopted16Nov` as a hypothesis. Chosen route: C, which is
Route B carried out through the pure model cores that Route A already contains.
The smallest statement that can be closed in budget is H2 and H1 at the real
payment, conditional on PlatformWord64, StdRangeInclusiveContains,
StdU16TrailingZerosAdopted16Nov and one named bundle of finite bank facts at an
explicit auxiliary compilation value built from the payment's cells. The
bundle is then discharged by certificates, cheapest first. Estimated cost of
everything is 105 to 170 compiles, which is at the edge of the 150 budget.
The Poseidon-row certificate, the most expensive item, goes last.

Base: tip cb4d3f56a80. Nothing below has been compiled when this plan is
committed. Every claim about existing code is a source reading with a file
reference (paths relative to evidence/pv-i3-20261118/lean unless stated).

## What the two hypotheses are

By `CubeEquation.oracle_cube` (SatCubeEquation, compiled), H2 at a material is
`eta * cube 10 (terminal on the material's columns) = 0`, so it suffices that the
cube sum vanishes. The terminal is `terminal40 ... semanticPublic`, which equals
`completeTerminalPolynomial` (I3CompleteTerminalReadback):

  eq(zc, x) * comp(x) + mu * H1(x) + mu^2 * (1 - active(x)) * H1(x).

On the Boolean cube this sum is zero for every zc and mu if, at every row r,
comp(r) = 0, the helper lane sums to zero, and its sum over rows outside the
active-row table is zero. comp is a theta-fold of one copy constraint, 24 packed
semantic constraints and 4 projected Poseidon constraints
(I3AssembledDegree.assembledCompositionPolynomial). The row selectors in comp
and the claim-index selectors of the mask paths call `trailing_zeros` and
`count_ones` (I3MaskPathPolynomial). This is why the trailing-zeros row is
unavoidable on every route.

The material columns are `columnsAt23` = `sourceColumns pivot inactive aSource
bSource (witnessAt23 ...) a b` (lean/ComposeArithmetic23P.lean:559), with the
masks (a, b) decoded from the material's ready lists. That is exactly the shape
of `I3.model_all_masks49` (ValidJoin49af), with `pub` taken as `Native.g` whose
challenge is replaced by the material's challenge. H1's `validCov` is the same
cube statement at issued records (W42 = witnessAt23 at issued challenges, see
`validCov_join49_literal`, ValidJoin49ay). So H1 and H2 share one core: a
version of `model_all_masks49` in which nothing depends on a compile execution.

## The generic lemma: what exists and what is missing

Exists, compiled in the I3 lane, with no compile-return premise:

- `model_terminal_cube_zero49` (ValidJoin49r2): CompZero31 and LaneSums31 on the
  encoded columns plus TerminalMatchOn10_45 give cube(terminal) = 0. Premises:
  platform, trailing. This is the brief's generic lemma "row constraints imply
  cube sum zero", in its exact form.
- `terminal_match_on10_45` (ValidJoin45d), `genuine_columns49` (ValidJoin49l,
  premise platform), `masked_copy_zero49` (platform, trailing),
  `masked_trace_agreements49` (ValidJoin49v), `model_helper_off_active47` (the
  second lane sum), `terminal_summands_zero27` (CompilerRowCompose27; premises
  platform, std and per-cell bank facts), `composition_poseidon_arbitrary49`
  (premise PoseidonRows25).

Missing: every use of `CompileReturn32` in the chain `model_all_masks49 <-
masked_comp_zero49 <- trace_constraints_arbitrary49 <- sem_zero31,
compile_poseidon_rows44`, and in `model_helper_sums49_literal`,
`model_trace_agreements44` and `public_copy_parameters49`. In each case the
compile return is used only to produce finite facts about the bank words
`I2.bankWord9 c col row` of the compilation `c`:

| Fact | Content | Size |
| --- | --- | --- |
| NodeZeroRows25 | zero cells at node-kind blocks | 57 blocks, at most 16 cells each |
| SchedBank26 true | schedule rows, eight-set and two-set zero cells | about 20 rows of 16 cells |
| PathBank26 | path bit at most 1 and the selected copies | 24 levels, 17 cells each |
| cons | two linear identities | 5 cells |
| ValueRangeRows22, j < 3 | Booleanity and 30-bit recomposition | 3 times 33 cells |
| OccBank27 true | occupancy rows | 2 rows |
| AssetBank26 true a | asset cell repeated | 3 cells |
| DigestCells27 sp | cells equal the public digests | about 46 digests of 8 cells |
| hvar, hasset, hW | facts about semanticPublic | 3 small facts |
| PoseidonRows25 | round relation on every block row | 57 blocks, 11 transitions, 16 words |
| agreements | ColumnsAgree23 and ColumnsAgreeCopy27 of the encoded witness with c | used cells only |
| helper sum | sum of lane 26 = 0 | already proved: CopyReadback.helper_balance |

## Route A (through the client translation)

Proves H1 by `validCov_join49_literal` and H2 by the same core. Retains six
contracts (StdRangeInclusiveContains, StdVecReserveContents,
StdArrayMapIdentityM31, StdOptionEqU32, StdU16TrailingZerosAdopted16Nov,
PlatformWord64) and needs RealPaymentCompilationJoin (VALID-JOIN.md). The join
is a statement about the Aeneas translation of
`compile_pool_v1_pair_forest_private_transfer_merged_c1_v1` returning `.Ok` on
concrete inputs. A step certificate is conceivable: one lemma per monadic call,
with the state in bounded packets. But the run is tens of thousands of steps:
1024-row by 16-lane array updates, 57 Poseidon permutations, the Merkle walk and
the forest padding. Each step is an Aeneas Result bind over List.set on a 1024
list, and the existing I2 storage lemmas describe the output only for
universally quantified inputs, not a concrete trace. I estimate several hundred
compiles for the join alone, plus everything Route C needs, because Route A
reaches the same pure cores. Route A is dominated by Route C. Not chosen.

## Route B as posed (direct, assuming nothing)

It is impossible as stated, because the terminal itself calls the opaque
trailing-zeros and count-ones constants. A proof without their laws would show
H2 for every interpretation of those constants, including ones that select the
wrong claim lane. The payment-independent pole result (SatSelectorBounded,
SatPoleMaterial) already shows that the selector value at row 44 is fixed only
through the trailing-zeros row. Re-deriving per-row formulas for the 29
composition components from scratch would also duplicate, without benefit,
the existing I3 per-row evaluation lemmas, which already take platform and
std. So the useful form of B is C.

## Route C (chosen): pure cores plus certificates on the payment's cells

What is proved: at the real payment (Payment.pre, index 0, privateTransfer,
Native.g, Payment.terminal, Payment.semanticPublic) H2 holds at every clear
material, and H1 holds for every coin choice.

What is assumed: PlatformWord64 (numBits = 64), StdRangeInclusiveContains,
StdU16TrailingZerosAdopted16Nov. There is no compile join, no
StdVecReserveContents, StdArrayMapIdentityM31 or StdOptionEqU32, and no
count-ones row. That is three fewer contracts than Route A and no client
translation. The auxiliary `c : I1.Compilation` is a Lean value whose stable and
late banks both hold the payment's 16 by 1024 cells and whose other fields are
arbitrary. It is a carrier for the bank-fact predicates, not a claim about the
native compiler's return value. The theorem is about the payment's trace.

Steps, in increasing cost, each compiled and audited before the next:

1. G1 `comp_zero_of_bank`: copy of `masked_comp_zero49` with the compile replaced
   by an arbitrary `c`, the fact bundle, and `hpar` stated for `sp` directly.
   G2 `all_masks_of_bank`: copy of `model_all_masks49` using G1, with the
   witness lane sums taken as a premise. 3 to 8 compiles.
2. G3: H2 at the real payment from G2, conditional on the bundle at a given `c`
   (pub := Native.g with the material's challenge; eta factored out by
   oracle_cube; clear premise used for genuine_columns49 and lane sums).
   G4: H1 the same way at issued records. 8 to 15 compiles.
3. C0: the auxiliary `c`, bank readback against SatPaymentData, the agreements
   and hpar. 6 to 10 compiles.
4. C1: small facts: cons, asset, occupancy, value range, path, schedule, node
   zero rows. These are Nat-data checkers with correctness theorems, in bounded
   packets. 20 to 30 compiles.
5. C2: digest cells against semanticPublic. 10 to 15 compiles.
6. C3: Poseidon rows: a list-state round evaluator proved equal to rpair25 and
   leadPair25, applied in packets of a few blocks. 20 to 30 compiles. This is
   the main cost and risk: the function-valued Nat states recompute
   predecessors, so evaluation must go through the list evaluator, never
   through rpair25 directly.
7. H2, H1 and `privacy_one_spend_inhabited`, then one audit. 5 to 10 compiles.

Total 75 to 120 nominal. At this lane's historical failure rate of about 40%,
that is 105 to 170. Checkpoints at 50 and 100 compiles. The order puts the
conditional H2/H1 statement first, so that whatever the budget allows, the
result is the exact reduction plus as many discharged facts as were reached.

What could make it fail:
(i) a bank fact is false at the payment. That would be a finding, compiled as
the smallest witness, and I would stop.
(ii) A fact predicate reads a cell that the Payment export does not contain
(for example a row of the native late bank that differs from the merged
semantic bank). Then the auxiliary c would need two banks, still from
exported data.
(iii) Kernel cost of the Poseidon packets. If so, use smaller packets; never a
larger cap.
(iv) Mismatch between the material challenge record and the issued-record
shape lemmas (TerminalShape for a Public whose challenge field was replaced).

Resource rules: Lean only through tools/run.sh, which uses turn.sh, MemoryHigh=5G,
MemoryMax=6G and MemorySwapMax=0. The object order is unchanged
(BUILD-RECORD.md). There is no native_decide, sorry or axiom. Data checks are
Bool checkers with correctness theorems, applied by `decide` only on bounded
packets. The ledger for this pass is CLOSE-LEDGER.tsv; existing files are not
edited. Composition record, target not established.
