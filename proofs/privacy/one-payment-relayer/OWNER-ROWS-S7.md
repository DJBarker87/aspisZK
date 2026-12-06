# Owner rows S7: Rust standard-library laws used by the carry (named hypotheses, none adopted)

LEAD RULING APPLIED (1 Dec, notes/v2carry-LEAD-NOTES.md last section):
- Array map: NOT a new row. It is the existing row `CoreArraySliceOps` (law `AspisContracts.CoreArraySliceOps.arrayMap`, namespace AspisX1, contracts/CoreArraySliceOps_arrayMap.lean at d039dc00f86) stated for a second emission. The carry's `core.array.Array.map` is the CLIENT emission constant (namespace ProverAspis), so the law is copied with IDENTICAL text as `AspisContracts.CoreArraySliceOps.arrayMapProver` (precedent: `arrayMapPool59`, AspisX2). `StdArrayMapPartialScaleS7` is then a PROVED INSTANCE (`I3.partial_scale_of_arrayMapProver`, lean/I3ArrayMapLawS7.lean, compiled, axioms propext/Classical.choice/Quot.sound plus the translated constant core.array.Array.map; mapList_scale proved by induction). Side-by-side texts are in section S7-1 below.
- Option.and_then: the two laws are filed as NEW INSTANCES of the existing row `CoreOptionResultCombinators` (nearest precedent `poolDeposit10`), not as a new row. See S7-2/S7-3.
- Consequence for the bundles: the field `MapRows35S7.partialScale : StdArrayMapPartialScaleS7` is dischargeable from the single row hypothesis `arrayMapProver`; wiring `MapRows35S7` to take arrayMapProver instead is not yet done (the chain still takes the field).

Earlier text (before the ruling):

Status of the rows below: ADOPTED by the owner, 1 December 2026 (reply "yes to the texts", relayed by the lead): CoreArraySliceOps.arrayMapProver, StdFeeAndThenTransfer22, StdFeeAndThenWithdrawal22, CoreIteratorAny.rangeUsizeProver, CoreOptionResultCombinators.pairUsizeEqProver (row name confirmed). Texts unchanged from those adopted. Each is a `def ... : Prop` passed explicitly to
the theorems that need it, in the same style as the adopted rows `I2.StdRangeInclusiveContains`,
`I1.StdOptionEqU32` and `I3.StdU16TrailingZerosAdopted16Nov`. They describe the behaviour of Rust
standard-library functions, which the Aeneas translation leaves as opaque constants. They are NOT
statements about Aspis. No axiom is added, nothing is proved from them in a hidden way, and a
theorem that does not take the hypothesis as a parameter does not use the law. Target not established.

Pin: relayer pin e029f5d5622. Emission module: ProverAspis (client packages stage7-emissions).

## Row S7-1: array map for the client emission = row CoreArraySliceOps (second emission); StdArrayMapPartialScaleS7 is a proved instance

Text A (existing, AspisX1, verifier emission) and text B (this carry, ProverAspis, client emission) are the same law:

```lean
-- A: namespace AspisX1, `core.array.Array.map` of the verifier emission
def AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U) (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapList inst a.val f; Result.ok ys)
-- B: namespace ProverAspis, `core.array.Array.map` of the client emission (lean/I3ArrayMapLawS7.lean)
def AspisContracts.CoreArraySliceOps.arrayMapProver : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U) (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapListProver inst a.val f; Result.ok ys)
```
(`mapListProver` is `mapList` with the same body.) Proved from B: `I3.partial_scale_of_arrayMapProver : arrayMapProver -> StdArrayMapPartialScaleS7`. The older text of the instance follows for reference.

Rust function: `core::array::<impl [T; N]>::map`, called at
`let partial = partial.map(|r| conservation_selector.mul(r));`
in `aspis_statement::pool_v1::pair_forest_semantic_terminal::add_value_lanes`
(crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs, pin e029f5d5622, around line 539).
Here `partial : [QM31; 31]`, the result of `fee_conservation::partial_range`.

Documentation sentence it encodes (std::array docs, `map`): "Returns an array of the same size as
self, with function f applied to each element in order."  The law states the pointwise reading of
that sentence for this one callback: if the call returns `ok out`, then `out[i] = selector * input[i]`
for every `i < 31`.

Exact Lean text (file lean/I3PartialScaleMapS7.lean, namespace I3):

```lean
def StdArrayMapPartialScaleS7 : Prop :=
  ∀ (selector : aspis_core.field.QM31) (input out : Array aspis_core.field.QM31 31#usize),
    core.array.Array.map
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31
      input selector = ok out →
    ∀ i : Fin 31, aspis_core.field.QM31.mul selector input[i.val]! = ok out[i.val]!
```

Relation to the adopted generic row: `I3.partial_scale_of_genericS7` shows it follows from
`StdArrayMapPointwise19` (the generic pointwise map row that is itself not adopted); the old six
`MapRows35` specialisations do not cover this callback, so a new row is needed unless the generic row
is adopted.

Theorems that take it as a parameter (all explicit):
`I3.partial_scale_polynomialS7` (lean/I3PartialScaleMapS7.lean, compiled), then
`I3.value_packed_polynomial` (prepared-terminal-readback-s7/I3ValuePackedReadback.lean),
the four-prefix readback (prepared-terminal-four-s7/I3SemanticFourPrefixReadback.lean) and the
packed totals (prepared-round8-terminal/I3SemanticPackedTotal.lean, ...TotalR35.lean).
Everything that reads the 31 partial-range lanes of the packed semantic polynomial inherits it.

Real payment: the statement is universal and true of the real library under the documentation
sentence; a payment does not instantiate it. It would be violated only by a translation of `map`
that does not apply the callback pointwise.

## Rows S7-2 and S7-3: NEW INSTANCES of the existing row CoreOptionResultCombinators (Option.and_then at the fee sum; StdFeeAndThenTransfer22 and StdFeeAndThenWithdrawal22)

Rust function: `core::option::Option::<T>::and_then`, called at
`witness.recipient.value.checked_add(witness.change.value).and_then(|sum| sum.checked_add(public.fee_amount))`
(transfer) and `public.amount.checked_add(witness.change.value).and_then(|sum| sum.checked_add(public.fee_amount))`
(withdrawal) in `aspis_statement::pool_v1::pair_forest_trace`
(crates/aspis-statement/src/pool_v1/pair_forest_trace.rs, pin e029f5d5622, lines 664 and 714).

Documentation sentence it encodes (std::option docs, `and_then`): "Returns None if the option is
None, otherwise calls f with the wrapped value and returns the result."  Together with the closure
body `sum.checked_add(public.fee_amount)` this is `o.bind (fun ab => ab.checked_add fee)`.

Exact Lean text (prepared-terminal-s7/CompilerRowValueEntry22.lean, namespace I1):

```lean
def StdFeeAndThenTransfer22 : Prop :=
  ∀ (o : Option U32) (p : payment_relation.PoolV1PrivateTransferPublicV1),
    core.option.Option.and_then
      pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32
      o p = ok (o.bind (fun ab => U32.checked_add ab p.fee_amount))

def StdFeeAndThenWithdrawal22 : Prop :=
  ∀ (o : Option U32) (p : payment_relation.PoolV1WithdrawalPublicV1),
    core.option.Option.and_then
      pair_forest_trace.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32
      o p = ok (o.bind (fun ab => U32.checked_add ab p.fee_amount))
```

Theorems that take them as parameters (explicit): `transfer_value_conservation22` and
`withdrawal_value_conservation22` (CompilerRowValueEntry22), `value_rows_transfer22` and
`value_rows_withdrawal22` (CompilerRowValueRows22), and the fee-inclusive conservation and
bank-row corollaries built on them. The forest-tail extraction lemmas
(`CompilerRowValueForestEntryS7`, compiled) and the range-only callers need neither law.

Real payment: universal statements, true of the real library under the documentation sentence;
not instantiated by a payment. The closure body is the emitted translation of the Rust closure, so
the law is exactly the library's contribution; the closure is total because `checked_add` is.

## What the owner was asked (answered 1 December: adopted)

Adopt or reject each row. Until adopted, every theorem above is conditional on it and the report
says so; rejecting a row means the corresponding theorem must be proved from a translated library
body, which the Aeneas translation does not currently provide for `core::array::map` or
`core::option::Option::and_then`.


## NOT an owner row: an open proof obligation about the prover's own trace (writer-bit attachment)

`I3.PartialBlockZeroS7 point z succ xor x` (lean/I3PartialHypS7.lean): the 31 partial-range summands of the packed value lane vanish at the evaluation point. It is a missing refinement proof, not an assumption anyone adopts. What remains to prove it: column agreement at the 30 newly used cells (rows 1014, 1015, 1018); the value written at each touched cell (a loop invariant over the injective cell map, from `PartialWriterCellsS7Core.cell_shape`); booleanity of each written bit (it is `(partial >>> bit) &&& 1`, from the writer's own code); reconstruction (sum of 2^b times bit b equals partial when partial < 2^30); and partial < 2^30 (from the integer conservation facts behind `value_rows_*22`, since z2 is z0 - z1 and both are range-checked below 2^30). Conditional on it: terminal_summands_zero27, terminal_summands_zero_transfer/withdrawal28 and 30 (CompilerRowWrapper28/30), sem_zero31.


## Row S7-4, REPLACED (1 Dec, lead ruling): no Aspis fact is an assumption; two library-law instances

SUPERSEDED: the earlier text of this section, which stated `I2.IsPartialBitCellTrueS7` (the Aspis function `is_partial_bit_cell` answers true at the cell of every bit below 30) as a named hypothesis to be adopted. A fact about Aspis code is not something the owner adopts. `IsPartialBitCellTrueS7` is now a PROVED consequence (`I2.is_partial_bit_cell_true`, lean/PartialCellLawsS7.lean) of two standard-library laws, both in the client emission namespace ProverAspis, and no theorem takes it as a binder any more.

Rust function: `aspis_statement::pool_v1::fee_conservation::is_partial_bit_cell` (fee_conservation.rs line 74): `(0..30).any(|bit| partial_bit_cell(base, bit) == (row, column))`. The emitted body calls `core.iter.traits.iterator.Iterator.any.default (IteratorRange StepUsize) <closure> {start := 0, end := 30} (base,row,column)`; the closure body calls `partial_bit_cell` and then `Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize p (row,column)`. Both library functions are opaque `axiom` declarations of the translation (FunsExternal.lean).

Search of the existing rows (soundness branch aspis/relayer-switch-20261201 at d039dc00f86, contracts/, 115 files): NO row covers `Iterator::any` on a `Range<usize>`, and none covers tuple equality. The nearest existing rows are `CoreIteratorAny.chunksExactU8` (same function, `ChunksExact<u8>` carrier, AspisX1) and the equality rows `CoreOptionResultCombinators.poolOptionU64Eq18` (Option<u64>), `CoreArraySliceOps.sliceArrayEq`, `SdkTypeModels.pubkeyEq`. So each is stated in its general form as a NEW INSTANCE of the nearest existing row (not a new row), for the client emission:

Text of the existing instance (row CoreIteratorAny, AspisX1, for reference):
```lean
def _root_.AspisContracts.CoreIteratorAny.chunksExactU8 : Prop :=
  ∀ (ops : core.ops.function.FnMut Unit (Slice U8) Bool)
      (source : Slice U8) (iter : core.slice.iter.ChunksExact U8) (predicate : Slice U8 → Bool),
    core.slice.Slice.chunks_exact source 8#usize = .ok iter →
    (∀ chunk ∈ iter.chunks, ops.call_mut () chunk = .ok (predicate chunk, ())) →
    ∃ next, core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorChunksExact U8) ops iter () =
      .ok (iter.chunks.any predicate, next)
```
New instance 1 (row CoreIteratorAny, ProverAspis, lean/PartialCellLawsS7.lean; any closure over a Range<usize>, same shape as the existing instance: the hypothesis says the closure answers `predicate` on every element of the range and leaves its state unchanged, the conclusion that `any` returns whether some element satisfies it):
```lean
def _root_.AspisContracts.CoreIteratorAny.rangeUsizeProver : Prop :=
  ∀ {F : Type} (ops : core.ops.function.FnMut F Usize Bool) (f : F) (lo hi : Usize)
      (predicate : Nat → Bool),
    (∀ i : Usize, lo.val ≤ i.val → i.val < hi.val → ops.call_mut f i = .ok (predicate i.val, f)) →
    ∃ next, core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) ops
      { start := lo, «end» := hi } f =
      .ok ((List.range' lo.val (hi.val - lo.val)).any predicate, next)
```
Documentation sentence it encodes (std::iter::Iterator::any): "Tests if any element of the iterator matches a predicate", true iff some element does; the closure state is left existential in the conclusion as in the existing instance. The hypothesis is stronger than Rust needs (Rust stops at the first true), which only weakens the law.

New instance 2 (row CoreOptionResultCombinators, the nearest equality row; LEAD TO CONFIRM that this is the right row name; ProverAspis):
```lean
def _root_.AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver : Prop :=
  ∀ x y : Usize × Usize,
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize x y =
      .ok (decide (x = y))
```
Documentation sentence: tuples compare element by element (core::tuple PartialEq); the instance is the same shape as `poolOptionU64Eq18` and `pubkeyEq` (equality returns `decide`, no abort).

Derivation, all proved: `I2.partial_bit_cell_total` (the wrapping arithmetic of `partial_bit_cell` never fails), then `I2.is_partial_bit_cell_true (anyR) (pairEq) : IsPartialBitCellTrueS7`. The predicate handed to the any-law is "some `i` with the same value has `partial_bit_cell base i = ok (row,column)`"; the closure calls return it by the pair-equality law and determinism of the emitted function; membership of the given bit in `range' 0 30` then gives `true`. Nothing in the derivation needs a fact that is not a library law.

Binders: the `law : I2.IsPartialBitCellTrueS7` binder of `I2.free_not_used_partial`, `I3.mask_frame_partial`, `execution_facts31/33/34/36/38` (the `_r35` variant included), `terminal_cube_sum_zero31`, `entry_sumcheck_corollary34/36/38`, `checks_never_fire38` (and the _r35 variant) is replaced by `(anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)` by tools/ripple_laws_s7.py. A real payment does not instantiate either law (both are universal statements about two library functions); each is violated only by a translation of `any` or tuple `==` that disagrees with the documented behaviour. Status: ADOPTED by the owner, 1 December 2026. Axioms of `is_partial_bit_cell_true`: propext, Classical.choice, Quot.sound plus the two translated constants `core.iter.traits.iterator.Iterator.any.default` and `Pair.Insts.CoreCmpPartialEqPair.eq` (both already in the allowlist).


## Status of the bundle fields after round 12
- `DigestPublicCanonicalS7.fee`: DISCHARGED at the first consumer with a validated statement: `I3.public_fields_canon36` (PublicFields36c) now returns `DigestPublicCanonicalS7`, the fee field coming from `fee_canon_of_validate_fee` applied to the `validate_fee` call inside `public_bytes`.
- `MapRows35S7.partialScale`: still a field. `MapRows35S7.of_arrayMapProver` is proved; the carried cone has no consumer that holds the array-map row for the client emission, so the lemma is recorded as available.
- `hpartial` is no longer open: see STATEMENT-CHANGES row "hpartial PROVED". Its only new assumptions are the two library-law instances of row S7-4 (replaced 1 Dec; the Aspis-code assumption is gone).
