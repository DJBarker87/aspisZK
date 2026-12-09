# COMPLETENESS-ROWS: every hypothesis of the two verifier-bridge theorems, classified

Theorems: `CpVerif.prove_for_publication_ok_implies_x1_verified_closed` (Safety) and `CpVerif.model_accepted_implies_client_self_verify_ok` (Liveness half), restated without the derivable rows as `CpRows.prove_for_publication_ok_implies_x1_verified_adopted` and `CpRows.model_accepted_implies_client_self_verify_ok_adopted` (and the general `CpRows.model_accepted_implies_pa_verify_unobserved_ok_adopted`, `CpRows.verify_unobserved_pa_to_x1_adopted`, `..._x1_to_pa_adopted`, `..._pa_iff_x1_adopted`).

> **Owner adoption update (7 December 2026):** The three previously unadopted library rows `PASliceArrayNe` (`hNePA`), `PAIteratorAnyChunksExactU8` (`hAnyPA`), and `X1OptionEqU64` (`hOptEqX1`) were adopted by the owner as written on 7 December 2026. Zero unadopted library rows remain on the verifier-bridge theorems.

## Counts (distinct hypothesis names of the restated theorems; `hok`, the execution premise of Safety, is not counted)
- ADOPTED, prover package, text identical to `docs/privacy/real-prover/OWNER-APPROVAL-LIST.md`: 7 (`hco`, `htz`, `hResPA`, `hUnwrapPA`, `hMapPA`, `hClonePA`, `hOptEqPA`).
- ADOPTED, verifier package, by trust-map row (contract files in `proofs/soundness/verifier-and-pool/refine/contracts/`): 6 (`hNeX1`, `hAnyX1`, `hResX1`, `hUnwrapX1`, `hMapX1`, `hCloneX1`; the liveness theorem calls them `ContractNe`, `ContractAny`, `ContractReserve`, `ContractUnwrap`, `ContractMap`, `ContractClone`).
- ADOPTED BY OWNER AS WRITTEN ON 7 DECEMBER 2026 (formerly the 3 new rows): 3 (`hNePA` = `PASliceArrayNe`, `hAnyPA` = `PAIteratorAnyChunksExactU8`, `hOptEqX1` = `X1OptionEqU64`).
- ALLOCATION (environment): 8 (`hSmallX1`, `hSmallPA`, `hBufX1`, `hBufPA`, `hBoxX1`, `hBoxPA`, `hAlloc`, `hBox`).
- TWO IMPLEMENTATIONS OF ONE FUNCTION: 1 (`hd`, `DigestAgree`).
- MODEL PREMISE: 6 (`hpre`, `hcons`, `himg`, `hnbad`, `hncoinc`, `hmodel`).
- DERIVABLE, proved and removed: 5 old prover hypotheses (`PATryReserveExactContents`, `PAArrayMap`, `PARangeClone`, `PAOptionEqU64`, `PAUnwrapOrElse`), now consequences of adopted rows; and `hAny` (replaced, see below).
- Total distinct: 31. Before `CpRows`: Safety had 19 hypotheses besides `hok`, Liveness half 29; 8 of those were prover or verifier statements with no adopted text. After `CpRows`: Safety 20 (`hAny` becomes `hAnyPA` plus the adopted `hAnyX1`), Liveness half 29; after the 7 December 2026 owner adoption of `PASliceArrayNe`, `PAIteratorAnyChunksExactU8`, and `X1OptionEqU64`, statements with no adopted text: 0.

## DERIVABLE rows, proved (module `proofs/completeness/real-prover-link/CpRowsDerivations.lean`)
- `CpRows.paTryReserveExactContents_of_adopted`: A7-2 `StdVecTryReserveExactContents` gives `PATryReserveExactContents` (via `Slice.ext`).
- `CpRows.paArrayMap_of_adopted`: A-1 `arrayMapProver` gives `PAArrayMap` (`mapList` and `mapListProver` are the same function, proved by induction).
- `CpRows.paRangeClone_of_adopted`, `CpRows.paOptionEqU64_of_adopted`: the PA propositions are the adopted ones by definition.
- `PAUnwrapOrElse`: the old general statement is NOT a consequence of the adopted A7-4 (which is for one closure type); the circle lemmas were re-proved from A7-4 alone in `proofs/completeness/real-prover-link/CpRowsCircle.lean` (`pa_circle_sample_lift_adopted`, `pa_circle_sample_rev_adopted`, `pa_circle_validated_rev_adopted`).
- `#print` of the candidate constants: `core.result.Result.unwrap_or_else`, `core.ops.range.Range.Insts.CoreCloneClone.clone`, `core.array.Array.map`, `core.option.Option.Insts.CoreCmpPartialEqOption.eq`, `alloc.vec.Vec.try_reserve_exact`, `Slice.Insts.CoreCmpPartialEqArray.ne`, both `Iterator.any.default` and `AspisX1.core.option...eq` are all `axiom`s: none has a body in `Aeneas.Std` here, so nothing beyond the derivations above is provable.

## hAny
The closure instances of `merkle_verdict` in the two packages are equal by `rfl` (`CpRows.merkle_verdict_closure_eq`). What is opaque is `Iterator.any.default`: `_root_.core.iter.traits.iterator.Iterator.any.default` (`proofs/extracted/relayer-base/client-default/src/ProverAspis/FunsExternal.lean`) and `AspisX1.core.iter.traits.iterator.Iterator.any.default` (in `AspisX1/FunsExternal.lean`) are two unrelated axioms, so `hAny` is unprovable. Narrowest true replacement: `hAnyPA` (`PAIteratorAnyChunksExactU8`, adopted by the owner as written on 7 December 2026), the adopted verifier text for the prover constant. With it, `CpRows.pa_merkle_verdict_refines`, `CpRows.eq_merkle_verdict_of_contracts` and the two stage-10 theorems `merged_merkle_pa_to_x1_of_contracts` / `merged_merkle_x1_to_pa_of_contracts` are proved.

## hd : DigestAgree (class: TWO IMPLEMENTATIONS OF ONE FUNCTION; it is not a library row)
Text (`proofs/completeness/real-prover-link/CpLinkVerifyBridge.lean:180`): `DigestAgree d1 d2 h1 h2` holds when `d1.digest h1 s = d2.digest h2 s` and `d1.digest_into h1 s dst = d2.digest_into h2 s dst` for all inputs.
- Client implementation: `ProverAspis.prover.HostSha256` (Rust `aspis_r1_cost_probe::prover::HostSha256`, `crates/aspis-r1-cost-probe/src/prover.rs`); its `digest` is the external `aspis_prover.host_hashv` (`crates/aspis-prover/src/lib.rs`: the `sha2` crate, `Sha256::update` per part, `finalize`), and its `digest_into` is the trait default, which calls `digest`. `#print`: `aspis_prover.host_hashv` is an `axiom`. It runs on the client (native, and in the browser page compiled to wasm32 where the wallet function takes the digest provider as a parameter).
- Verifier implementation: `AspisX1.SolanaDigest` (`programs/r1-cost-probe/src/lib.rs`); on chain `digest` is `solana_sha256_hasher::hashv(parts).to_bytes()` and `digest_into` is the `sol_sha256` syscall. `#print` of the translation: both `digest` and `digest_into` of the instance are `solana_sha256_hasher.hashv parts` then `Hash.to_bytes` (the translation follows the non-Solana `cfg` branch of `digest_into`; the syscall branch is not what is translated). `hashv` is an external; the adopted row `AspisContracts.RuntimeSha256Value.digest H` says `hashv` then `to_bytes` equals the oracle reply `bytesOf (H (flatten parts))`.
- Discharge (a) is not possible: there is no SHA-256 model function in the tree (only the oracle abstraction `AspisRefine.dig` and the contract above); neither provider refines one. This is case (b).
- Used for: Safety is stated for the concrete client provider `HostSha256` (the emitted `prove_for_publication` calls it) and ANY verifier provider `d2` with `DigestAgree HostSha256 d2 () h2`; the instances of interest are `d2 = SolanaDigest` and `d2 = dig H`. The general liveness theorem `model_accepted_implies_pa_verify_unobserved_ok_adopted` is already quantified over the client provider `d1` (`DigestAgree d1 (dig H) h1 ()`); the specialised one fixes `HostSha256`. Safety could be generalised over the client provider only if the emitted entry point were generic; it is not.
- Proved in `proofs/completeness/real-prover-link/CpRowsDigest.lean` (depends on the axiom `aspis_prover.host_hashv` only beyond the three standard ones): `DigestAgree HostSha256 (dig H) () () <-> HostHashvIsOracle H`, where `HostHashvIsOracle H` says `host_hashv parts = ok (bytesOf (H (flatten parts)))` for all parts. So at the model oracle `hd` is exactly one statement about one external, `host_hashv`; `digest_into` adds nothing.
- How the random-oracle theorems avoid it: inside the model both sides are the one oracle `H` (`dig H`; on chain by the adopted `RuntimeSha256Value.digest H`), so there is no agreement question. It appears only where the client's concrete `HostSha256` is attached to the model, and there it says: this `H` is SHA-256 as the `sha2` crate computes it. A bound proved for a random `H` applies to the real client only through that instantiation of `H`.

## Three rows adopted by the owner on 7 December 2026 (exact texts are in the sections below)
1. `hNePA` : `PASliceArrayNe` (`proofs/completeness/real-prover-link/CpVerifMain.lean:57`) — adopted by the owner as written on 7 December 2026.
2. `hAnyPA` : `PAIteratorAnyChunksExactU8` (`proofs/completeness/real-prover-link/CpRowsDerivations.lean:125`) — adopted by the owner as written on 7 December 2026.
3. `hOptEqX1` : `X1OptionEqU64` (`proofs/completeness/real-prover-link/CpVerifTerminal.lean:93`) — adopted by the owner as written on 7 December 2026.

For each, every Rust rewrite that removes it edits a crate compiled into the on-chain program (`one_tx.rs`, `candidate.rs`, `aspis-statement`) and would change program bytes.
Also recorded for the owner: whether `X1BoxClaims3Ok`, `PABoxClaims3Ok` and `ClaimsBoxOK` should be split into an allocation hypothesis and a library row for `TryFrom<Box<[T]>> for Box<[T; N]>`.

# The hypotheses

Generated by `docs/completeness/completeness_rows.py write`; verified by `docs/completeness/completeness_rows.py check` (re-extracts every quoted text from its source file in this tree and, for prover rows on the owner approval list, from `docs/privacy/real-prover/OWNER-APPROVAL-LIST.md`, and compares after whitespace normalisation).

## hco

- **Class**: ADOPTED (list entry A-3; text identical to the list after whitespace: **True**)
- **Source**: `proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean:15`
- **Plain reading**: `u16::count_ones` always succeeds and returns the popcount as a u32.
- **Rust documentation**: core/src/num/uint_macros.rs:84 (OWNER-APPROVAL-LIST A-3).
- **Call sites**: crates/aspis-core/src/sumcheck.rs:142 and :204 (`mask.count_ones() > 8`).
- **Rust rewrite / on-chain effect**: n/a (adopted).

<!-- ROW hco -->
```lean
def StdU16CountOnesAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.count_ones m = ok n ∧
    n.val = (List.range 16).countP (fun i => m.val.testBit i)
```

## htz

- **Class**: ADOPTED (list entry A-4; text identical to the list after whitespace: **True**)
- **Source**: `proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean:21`
- **Plain reading**: `u16::trailing_zeros` always succeeds and returns the number of trailing zero bits (16 iff the input is 0).
- **Rust documentation**: core/src/num/uint_macros.rs:177 (A-4).
- **Call sites**: crates/aspis-core/src/sumcheck.rs:510, :1005; v6_onefold.rs:759; state_only_masked_switch.rs:299.
- **Rust rewrite / on-chain effect**: n/a (adopted).

<!-- ROW htz -->
```lean
def StdU16TrailingZerosAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.trailing_zeros m = ok n ∧
    (m.val = 0 → n.val = 16) ∧
    (m.val ≠ 0 → n.val < 16 ∧ m.val.testBit n.val = true ∧ ∀ j, j < n.val → m.val.testBit j = false)
```

## hResPA (was `hResPA : PATryReserveExactContents`)

- **Class**: ADOPTED (list entry A7-2; text identical to the list after whitespace: **True**)
- **Source**: `proofs/prover-rust/attempt-core/R2LGuardsRows.lean:65`
- **Plain reading**: Whenever `Vec::try_reserve_exact` returns (Ok or Err), the vector contents are unchanged; success is not claimed.
- **Rust documentation**: alloc/src/vec/mod.rs:1578 (A7-2).
- **Call sites**: crates/aspis-core/src/r0/heap.rs:7 (`filled`) and :15 (`uninit`), called from one_tx.rs, candidate.rs, weights.rs, verifier.rs, r1_semantic.rs and others.
- **Rust rewrite / on-chain effect**: n/a (adopted). The old `PATryReserveExactContents` is DERIVED from this row: `CpRows.paTryReserveExactContents_of_adopted`.

<!-- ROW hResPA -->
```lean
def StdVecTryReserveExactContents : Prop :=
  ∀ (T A : Type) (v v' : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError),
    alloc.vec.Vec.try_reserve_exact A v n = ok (r, v') → v'.val = v.val
```

## hUnwrapPA (was `PAUnwrapOrElse`)

- **Class**: ADOPTED (list entry A7-4; text identical to the list after whitespace: **True**)
- **Source**: `proofs/prover-rust/stage-5-7/R2LS57Sampler.lean:33`
- **Plain reading**: For the one type and closure of `sampler::circle_sample`, `Result::unwrap_or_else` returns the Ok value, or calls the fallback closure on the error.
- **Rust documentation**: core/src/result.rs:1613 (A7-4).
- **Call sites**: crates/aspis-r1-cost-probe/src/sampler.rs:145 (`circle_sample`).
- **Rust rewrite / on-chain effect**: n/a (adopted). The old general `PAUnwrapOrElse` is replaced by this narrower row; the circle lemmas were re-proved from it (`CpRowsCircle`).

<!-- ROW hUnwrapPA -->
```lean
def StdResultUnwrapOrElseCircle : Prop :=
  ∀ (r : core.result.Result aspis_core.circle.SecureCirclePoint aspis_core.circle.CirclePointError)
    (row : aspis_core.r0_transcript.CircleRow),
    core.result.Result.unwrap_or_else
      sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint
      r row =
      match r with
      | .Ok v => ok v
      | .Err e =>
        sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once
          row e
```

## hMapPA (was `PAArrayMap`)

- **Class**: ADOPTED (list entry A-1; text identical to the list after whitespace: **True**)
- **Source**: `proofs/privacy/one-payment-relayer/lean/I3ArrayMapLawS7.lean:20`
- **Plain reading**: `[T; N]::map` equals the left-to-right monadic traversal of the array by the closure.
- **Rust documentation**: core/src/array/mod.rs:609 (A-1).
- **Call sites**: crates/aspis-core/src/r0_transcript.rs:187; crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:489, :1810; pair_forest_copy_terminal.rs:313.
- **Rust rewrite / on-chain effect**: n/a (adopted). `PAArrayMap` is DERIVED: `CpRows.paArrayMap_of_adopted`.

<!-- ROW hMapPA -->
```lean
def _root_.AspisContracts.CoreArraySliceOps.arrayMapProver : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapListProver inst a.val f
        Result.ok ys)
```

## hClonePA (was `PARangeClone`)

- **Class**: ADOPTED (list entry A7-3; text identical to the list after whitespace: **True**)
- **Source**: `proofs/prover-rust/folded-sumcheck/surrounding-contracts/Pin3ConFieldTotal.lean:51`
- **Plain reading**: Cloning a `Range<usize>` always succeeds and returns the same range.
- **Rust documentation**: core/src/ops/range.rs:84 (A7-3).
- **Call sites**: crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:177 (`sum_high`: `range.clone()`).
- **Rust rewrite / on-chain effect**: n/a (adopted). `PARangeClone` is DERIVED (identical statement): `CpRows.paRangeClone_of_adopted`.

<!-- ROW hClonePA -->
```lean
def StdRangeCloneUsizeTotal : Prop :=
  ∀ input : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize input = ok input
```

## hOptEqPA (was `PAOptionEqU64`)

- **Class**: ADOPTED (list entry A-19; text identical to the list after whitespace: **True**)
- **Source**: `proofs/prover-rust/stage-8-prelude/R2LX8ValidPublic.lean:25`
- **Plain reading**: `==` on two `Option<u64>` always succeeds and decides equality.
- **Rust documentation**: core/src/option.rs:2441 (A-19).
- **Call sites**: crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:206 (`checked_add(1) != Some(..)` in `validate_transition`).
- **Rust rewrite / on-chain effect**: n/a (adopted). `PAOptionEqU64` is DERIVED (identical statement): `CpRows.paOptionEqU64_of_adopted`.

<!-- ROW hOptEqPA -->
```lean
def StdOptionEqU64 : Prop :=
  ∀ a b : Option U64,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      ok (decide (a = b))
```

## hNeX1 / ContractNe

- **Class**: ADOPTED (verifier trust map)
- **Source**: `proofs/soundness/verifier-and-pool/refine/contracts/CoreArraySliceOps_sliceArrayNe.lean:17`
- **Plain reading**: Comparing a byte slice with a byte array by `!=` always succeeds and says whether their contents differ.
- **Rust documentation**: core::array::equality, `impl PartialEq<[U; N]> for [T]`, method `ne`.
- **Call sites**: crates/aspis-r1-cost-probe/src/one_tx.rs:863 (`&proof[..8] != format::MAGIC`) and :865 (`proof[9..16] != [0u8; 7]`) in `parse_packed_shape`.
- **Rust rewrite / on-chain effect**: n/a (adopted by trust-map row CoreArraySliceOps (HM-D)).

<!-- ROW hNeX1 -->
```lean
def _root_.AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))
```

## hAnyX1 / ContractAny

- **Class**: ADOPTED (verifier trust map)
- **Source**: `proofs/soundness/verifier-and-pool/refine/contracts/CoreIteratorAny_chunksExactU8.lean:21`
- **Plain reading**: For the library `ChunksExact` iterator over 8-byte chunks, `Iterator::any` with a closure that is total on every chunk returns whether some chunk satisfies the predicate (the returned iterator state is left existential).
- **Rust documentation**: core/src/iter/traits/iterator.rs:2897-2910 at rustc 923c95cdf (cited in the contract file).
- **Call sites**: crates/aspis-r1-cost-probe/src/candidate.rs:355 (`merkle_verdict`).
- **Rust rewrite / on-chain effect**: n/a (adopted by trust-map row CoreIteratorAny).

<!-- ROW hAnyX1 -->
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

## hResX1 / ContractReserve

- **Class**: ADOPTED (verifier trust map)
- **Source**: `proofs/soundness/verifier-and-pool/refine/contracts/AllocatorABICompilerSourceToELF_tryReserveExact.lean:23`
- **Plain reading**: A returned `try_reserve_exact` (Ok or Err) leaves the vector contents unchanged; success is not claimed.
- **Rust documentation**: alloc/src/vec/mod.rs `Vec::try_reserve_exact`.
- **Call sites**: crates/aspis-core/src/r0/heap.rs:7 and :15.
- **Rust rewrite / on-chain effect**: n/a (adopted by trust-map row AllocatorABICompilerSourceToELF + TrustedStd).

<!-- ROW hResX1 -->
```lean
def _root_.AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact : Prop :=
  ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError) (out : alloc.vec.Vec T),
    alloc.vec.Vec.try_reserve_exact A v n = Result.ok (r,out) → out = v
```

## hUnwrapX1 / ContractUnwrap

- **Class**: ADOPTED (verifier trust map)
- **Source**: `proofs/soundness/verifier-and-pool/refine/contracts/CoreOptionResultCombinators_unwrapOrElse.lean:10`
- **Plain reading**: `Result::unwrap_or_else` returns the Ok value or calls the closure on the error.
- **Rust documentation**: core/src/result.rs `Result::unwrap_or_else`.
- **Call sites**: crates/aspis-r1-cost-probe/src/sampler.rs:145.
- **Rust rewrite / on-chain effect**: n/a (adopted by trust-map row CoreOptionResultCombinators (HM-C)).

<!-- ROW hUnwrapX1 -->
```lean
def _root_.AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop :=
  ∀ {T E F : Type} (inst : core.ops.function.FnOnce F E T)
      (r : core.result.Result T E) (f : F),
    core.result.Result.unwrap_or_else inst r f =
      match r with
      | .Ok x => .ok x
      | .Err e => inst.call_once f e
```

## hMapX1 / ContractMap

- **Class**: ADOPTED (verifier trust map)
- **Source**: `proofs/soundness/verifier-and-pool/refine/contracts/CoreArraySliceOps_arrayMap.lean:20`
- **Plain reading**: `[T; N]::map` equals the left-to-right monadic traversal of the array by the closure.
- **Rust documentation**: core/src/array/mod.rs `<[T; N]>::map`.
- **Call sites**: sites as for hMapPA.
- **Rust rewrite / on-chain effect**: n/a (adopted by trust-map row CoreArraySliceOps (HM-D)).

<!-- ROW hMapX1 -->
```lean
def _root_.AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapList inst a.val f
        Result.ok ys)
```

## hCloneX1 / ContractClone

- **Class**: ADOPTED (verifier trust map)
- **Source**: `proofs/soundness/verifier-and-pool/refine/contracts/TrustedStd_rangeClone.lean:12`
- **Plain reading**: Cloning a `Range<usize>` always succeeds and returns the same range.
- **Rust documentation**: core/src/ops/range.rs (derived Clone).
- **Call sites**: pair_forest_semantic_terminal.rs:177.
- **Rust rewrite / on-chain effect**: n/a (adopted by trust-map row TrustedStd).

<!-- ROW hCloneX1 -->
```lean
def _root_.AspisContracts.TrustedStd.rangeClone : Prop :=
  ∀ r : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize r = .ok r
```

## hNePA

- **Class**: ADOPTED (owner adopted as written on 7 December 2026)
- **Source**: `proofs/completeness/real-prover-link/CpVerifMain.lean:57`
- **Plain reading**: In the prover package, comparing a byte slice with a byte array by `!=` always succeeds and says whether their contents differ. It is the text of adopted `sliceArrayNe` with the prover package's constant `Slice.Insts.CoreCmpPartialEqArray.ne` (an opaque external; no body to prove from). Adopted by the owner as written on 7 December 2026.
- **Rust documentation**: core::array::equality, `impl PartialEq<[U; N]> for [T]`, method `ne` (the adopted verifier row cites the same function).
- **Call sites**: Same Rust source lines as hNeX1: crates/aspis-r1-cost-probe/src/one_tx.rs:863 and :865, `parse_packed_shape`. The file is the verifier crate itself; the prover package translates it again.
- **Rust rewrite / on-chain effect**: A behaviour-identical rewrite exists (compare `proof[..8]` with `MAGIC` as two slices, or byte by byte, so that no slice-versus-array `!=` remains). It edits one_tx.rs, which is compiled into the on-chain program: it changes program bytes and is NOT available now.

<!-- ROW hNePA -->
```lean
def PASliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    _root_.Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))
```

## hAnyPA (replaces `hAny`)

- **Class**: ADOPTED (owner adopted as written on 7 December 2026)
- **Source**: `proofs/completeness/real-prover-link/CpRowsDerivations.lean:125`
- **Plain reading**: Character-identical text of adopted `chunksExactU8` for the prover package's constant `core.iter.traits.iterator.Iterator.any.default`. It replaces `hAny` (a cross-emission equation), which could not be proved: the two closure instances ARE equal by `rfl` (`CpRows.merkle_verdict_closure_eq`), but `Iterator.any.default` is two different opaque axioms (one in ProverAspis, one in AspisX1), so the equation between them has nothing to unfold. The new text mentions no Aspis closure and no verifier behaviour. Adopted by the owner as written on 7 December 2026.
- **Rust documentation**: core/src/iter/traits/iterator.rs:2897-2910 at rustc 923c95cdf (as cited in the adopted verifier contract).
- **Call sites**: crates/aspis-r1-cost-probe/src/candidate.rs:355 (`merkle_verdict`), the same line as hAnyX1.
- **Rust rewrite / on-chain effect**: A rewrite exists (a `for chunk in nodes[used..].chunks_exact(8) { if .. { return Err(..) } }` loop). It edits candidate.rs, compiled into the on-chain program: changes program bytes, NOT available now.

<!-- ROW hAnyPA -->
```lean
def PAIteratorAnyChunksExactU8 : Prop :=
  ∀ (ops : core.ops.function.FnMut Unit (Slice U8) Bool)
    (source : Slice U8) (iter : core.slice.iter.ChunksExact U8) (predicate : Slice U8 → Bool),
    core.slice.Slice.chunks_exact source 8#usize = .ok iter →
    (∀ chunk ∈ iter.chunks, ops.call_mut () chunk = .ok (predicate chunk, ())) →
    ∃ next, _root_.core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorChunksExact U8) ops iter () =
      .ok (iter.chunks.any predicate, next)
```

## hOptEqX1

- **Class**: ADOPTED (owner adopted as written on 7 December 2026)
- **Source**: `proofs/completeness/real-prover-link/CpVerifTerminal.lean:93`
- **Plain reading**: `==` on two `Option<u64>` always succeeds and decides equality, for the verifier package's constant `AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq`. The trust-map family (HM-C) lists `Option::eq`, and the owner adopted this exact text for the `AspisX1` constant on 7 December 2026. It cannot be proved: the constant is an opaque axiom.
- **Rust documentation**: core/src/option.rs `impl PartialEq for Option<T>` (A-19 cites :2441).
- **Call sites**: crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:206 (`validate_transition`).
- **Rust rewrite / on-chain effect**: A rewrite exists (`match source.next_pair_index.checked_add(1) { Some(x) if x == after.next_pair_index => .., _ => return Err(..) }` with `u64 ==`). It edits aspis-statement, compiled into the on-chain program: changes program bytes, NOT available now.

<!-- ROW hOptEqX1 -->
```lean
def X1OptionEqU64 : Prop :=
  ∀ a b : Option U64,
    AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      ok (decide (a = b))
```

## hSmallX1 / hSmallPA

- **Class**: ALLOCATION (hypothesis about the environment)
- **Source**: `proofs/completeness/real-prover-link/CpLinkVerifyCoeffs.lean:55`
- **Plain reading**: A `try_reserve_exact` of at most 416 elements succeeds. (`SmallTryReserveOkPA`, same text for the prover package's constant, is in `proofs/completeness/real-prover-link/CpVerifReverseFold.lean:43`.)
- **Rust documentation**: alloc/src/vec/mod.rs `Vec::try_reserve_exact`: returns Err on capacity overflow or allocator failure; success is a fact about the heap, not about the library.
- **Call sites**: aspis_core::r0::heap::filled with n = 22 (coefficients) and 26 and 416 (base_lanes_tight): crates/aspis-r1-cost-probe/src/one_tx.rs:484, :492 and others.
- **Rust rewrite / on-chain effect**: Not a row; cannot be removed by a rewrite. On chain the heap is 256 KiB (programs/r1-cost-probe/src/lib.rs, `BumpAllocator`); a named heap-budget argument is the only discharge.

<!-- ROW hSmallX1 -->
```lean
def SmallTryReserveOkX1 : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize), n.val ≤ 416 →
    ∃ v', AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')
```

## hBufX1 / hBufPA

- **Class**: ALLOCATION (hypothesis about the environment)
- **Source**: `proofs/completeness/real-prover-link/CpLinkVerifyPrepare.lean:53`
- **Plain reading**: A `try_reserve_exact` of at most 14759 bytes succeeds (13831 + 928). (`BufTryReserveOkPA`: `proofs/completeness/real-prover-link/CpVerifReversePrepare.lean:36`.)
- **Rust documentation**: as hSmallX1.
- **Call sites**: crates/aspis-r1-cost-probe/src/one_tx.rs:977 and candidate.rs:414 (`filled(LOGICAL_SEMANTIC + LOGICAL_Y1, 0u8)`).
- **Rust rewrite / on-chain effect**: Not a row; see hSmallX1.

<!-- ROW hBufX1 -->
```lean
def BufTryReserveOkX1 : Prop :=
  ∀ (v : alloc.vec.Vec U8) (n : Usize), n.val ≤ 14759 →
    ∃ v', AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')
```

## hBoxX1 / hBoxPA

- **Class**: ALLOCATION (hypothesis about the environment); second conjunct contains a library fact, see note
- **Source**: `proofs/completeness/real-prover-link/CpLinkVerifySemantic.lean:54`
- **Plain reading**: For any 3-element vector of claim arrays, `into_boxed_slice` succeeds and then `Box<[T]>` to `Box<[T; 3]>` conversion returns Ok. (`PABoxClaims3Ok`: `proofs/completeness/real-prover-link/CpVerifReverseWire.lean:30`.) NOTE FOR THE OWNER: `into_boxed_slice` after `try_reserve_exact(3)` allocates nothing (length equals capacity), and the `try_from` conjunct is a std fact (Ok iff the length is 3) with no allocation; only the first conjunct depends on the environment. Splitting it into a NEW library row for `TryFrom<Box<[T]>> for Box<[T; N]>` plus an allocation hypothesis is possible; it is not done here.
- **Rust documentation**: alloc/src/boxed/convert.rs `impl TryFrom<Box<[T]>> for Box<[T; N]>`; alloc/src/vec/mod.rs `into_boxed_slice`.
- **Call sites**: crates/aspis-r1-cost-probe/src/r1_semantic.rs:44-50 (`claims`).
- **Rust rewrite / on-chain effect**: A rewrite exists (build `[[QM31; 29]; 3]` into a `Box` via `heap::uninit`, already used at r1_semantic.rs:63). It edits r1_semantic.rs, compiled into the on-chain program: NOT available now.

<!-- ROW hBoxX1 -->
```lean
def X1BoxClaims3Ok : Prop :=
  ∀ (v : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    ∃ s a,
      AspisX1.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = ok s ∧
      AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize s = ok (.Ok a)
```

## hAlloc

- **Class**: ALLOCATION (hypothesis about the environment)
- **Source**: `proofs/soundness/rust-verifier/src/AspisBlitzRustAllocFilter.lean:46`
- **Plain reading**: The seven static `try_reserve_exact` calls of the on-chain verifier (14759 bytes; 3, 22, 22, 22 and 26 vectors of field elements; 416 u64s) each succeed on a fresh empty vector. The module `AspisBlitzRustAlloc` proves that an accepting run implies it.
- **Rust documentation**: see hSmallX1.
- **Call sites**: the seven `heap::filled` calls of the AspisX1 verifier.
- **Rust rewrite / on-chain effect**: Not a row.

<!-- ROW hAlloc -->
```lean
def VerifierSevenAllocsOK : Prop :=
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U8) 14759#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 29#usize)) 3#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 6#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 4#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new aspis_core.field.QM31) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U64) 416#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 4#usize)) 26#usize = .ok (.Ok (), out))
```

## hBox

- **Class**: ALLOCATION (hypothesis about the environment); same note as hBoxX1
- **Source**: `proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFilter.lean:33`
- **Plain reading**: The zero-filled 3-vector of `r1_semantic.claims` goes through `filled`, `into_boxed_slice` and `try_from` successfully. `claims_box_of_ok` shows a successful `claims` implies it.
- **Rust documentation**: see hBoxX1.
- **Call sites**: crates/aspis-r1-cost-probe/src/r1_semantic.rs:44-50.
- **Rust rewrite / on-chain effect**: see hBoxX1.

<!-- ROW hBox -->
```lean
def ClaimsBoxOK : Prop :=
  ∃ (vec : alloc.vec.Vec (Array aspis_core.field.QM31 29#usize))
    (box : Slice (Array aspis_core.field.QM31 29#usize))
    (seed : Array (Array aspis_core.field.QM31 29#usize) 3#usize),
    aspis_core.r0.heap.filled
      (Array.Insts.CoreMarkerCopy 29#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
      3#usize (Array.repeat 29#usize aspis_core.field.QM31.ZERO) = .ok (.Ok vec) ∧
    alloc.vec.Vec.into_boxed_slice alloc.alloc.Global vec = .ok box ∧
    BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize box = .ok (.Ok seed)
```

## hpre : PublicPre (trPublic pub)

- **Class**: MODEL PREMISE
- **Source**: `proofs/soundness/verifier-and-pool/refine/AspisJoinInterface.lean:27`
- **Plain reading**: The public statement passes the verifier's public precheck (a premise of the converse theorem; for a payment built by the wallet it is the output of `validate_transition`-level checks).
- **Rust documentation**: -
- **Call sites**: not Rust: statement about the model experiment
- **Rust rewrite / on-chain effect**: n/a

<!-- ROW hpre -->
```lean
def PublicPre (pub : Public) : Prop :=
  ∃ s : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1,
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ()) ∧
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub
```

## himg : InputImage (trPublic pub) proof input

- **Class**: MODEL PREMISE
- **Source**: `proofs/soundness/verifier-and-pool/refine/AspisStage2Observed.lean:39`
- **Plain reading**: The abstract model input is the image of the concrete public statement and proof bytes.
- **Rust documentation**: -
- **Call sites**: not Rust: statement about the model experiment
- **Rust rewrite / on-chain effect**: n/a

<!-- ROW himg -->
```lean
def InputImage (pub : Public) (proof : Slice U8) (input : Input) : Prop :=
  ∃ mpub parsed,
    Semantic.absPublic pub = .ok (some mpub) ∧
    AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
    input.stored = codecModelBytes proof ∧ input.statement = mpub ∧
    ∀ j, j ≠ 33 → LiteralTranscript.erase (input.proof j) =
      LiteralTranscript.erase (Messages.baseMsgs (codecModelBytes proof) parsed j)
```

## hnbad : not Bad D X c H input

- **Class**: MODEL PREMISE
- **Source**: `proofs/soundness/verifier-and-pool/refine/AspisJoinCollisionImage.lean:58`
- **Plain reading**: The oracle H and input avoid the model's bad event (oracle collisions and decoder/extractor failure); it is a probability event of the model experiment, not an assumption about Rust.
- **Rust documentation**: -
- **Call sites**: not Rust: statement about the model experiment
- **Rust rewrite / on-chain effect**: n/a

<!-- ROW hnbad -->
```lean
def Bad (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (_c : EntryContext) (H : Bytes → State) (input : Input) : Prop :=
  ∃ parsed q, AspisOneTx.parseSummed input.stored = some parsed ∧
    queries (AspisOneTx.take33 (Messages.transcript D X input.statement input.stored parsed H 40)) = some q ∧
    Collision.LeafDupColl H parsed q
```

## hmodel : ModelAccepts D H input

- **Class**: MODEL PREMISE
- **Source**: `proofs/soundness/verifier-and-pool/refine/AspisDigTransport.lean:57`
- **Plain reading**: The model verifier accepts the input under oracle H: the hypothesis of the liveness (completeness) direction.
- **Rust documentation**: -
- **Call sites**: not Rust: statement about the model experiment
- **Rust rewrite / on-chain effect**: n/a

<!-- ROW hmodel -->
```lean
def ModelAccepts (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (input : Input) : Prop :=
  (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)).2 = true
```

## hcons : forall sp, semantic (trPublic pub) = ok sp -> TransitionConsistent sp

- **Class**: MODEL PREMISE
- **Source**: `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW14Step1.lean:36`
- **Plain reading**: Whenever the public statement's semantic view exists, its transition has sequence = next_pair_index, next_pair_index < 1048576 and a consistent frontier: the facts `validate_transition` checks. Whether a later theorem (the wallet-honest completeness lane) discharges it for honest wallet inputs was NOT checked here.
- **Rust documentation**: -
- **Call sites**: not Rust: statement about the model experiment
- **Rust rewrite / on-chain effect**: n/a

<!-- ROW hcons -->
```lean
def TransitionConsistent (sp : SemanticPublic) : Prop :=
  sp.transition.live_snapshot.sequence = sp.transition.live_snapshot.next_pair_index ∧
  sp.transition.live_snapshot.next_pair_index.val < 1048576 ∧
  TransitionFrontierConsistent sp
```

## hncoinc : forall source, packedBufferedParsePath proof source -> not CirclePointsCoincideAt H (trPublic pub) source.2

- **Class**: MODEL PREMISE
- **Source**: `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW15Semantic.lean:42`
- **Plain reading**: The two circle sample points derived from the transcript do not coincide under oracle H (an oracle event of probability about 2^-100-scale; not an assumption about Rust). Whether it is folded into `Bad` by a later theorem was not checked.
- **Rust documentation**: -
- **Call sites**: not Rust: statement about the model experiment
- **Rust rewrite / on-chain effect**: n/a

<!-- ROW hncoinc -->
```lean
def CirclePointsCoincideAt (H : Bytes → State) (pub : Join.Public) (p : r1_wire.Prefix) : Prop :=
  ∃ initial t challenges running alpha t1,
    r1_semantic.public_transcript (dig H) pub () p.c1_root = .ok (.Ok initial) ∧
    r1_wire.begin (dig H) p initial = .ok (.Ok challenges, t) ∧
    r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running, alpha, t1)) ∧
    CirclePointsCoincideSem H p t1
```

# Part two: The composed completeness theorem

Generated by `docs/completeness/completeness_rows.py write2`; verified by `docs/completeness/completeness_rows.py check` (which re-extracts every quoted binder and definition below from its source file and compares after whitespace, and compares the texts that the privacy list quotes with the list).

## The theorem

`CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer_adopted` (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean`) restates `CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer` (`CpAlignFinalComposed.lean`). Same conclusion; four hypotheses of the original are removed because an existing lemma derives them from other hypotheses: `ContractOpt` (from `hOptEqX1`, `contractOptEqU64_of_x1OptionEqU64`), `hClonePA` (from `hclone`, `CpRows.paRangeClone_of_adopted`), `hOptEqPA` (from `hopt64`, `CpRows.paOptionEqU64_of_adopted`) and `platform` (unconditional, `platformWord_holds`). It has **74 hypotheses**: the 74 entries below, one class each.

**Conclusion, in plain words** (numbers from the statement): the call is the first call of a fresh wallet (`hEnv`). It ends without a publication with probability at most `eightAttemptG36Exact (7 * 3552902)`, which is at most 33/10000 (both bounds are conjuncts: `lazyMean ... (ind (outcome = .exhausted)) ≤ eightAttemptG36Exact (7 * 3552902)` and `≤ 33/10000`); for every oracle on which the call does not publish, the model outcome is `.exhausted`. For every oracle `H` with `DigestAgree` (the prover's host SHA-256 digest equals the model digest `dig H`) on which the call publishes: the emitted function returns a published proof of 688 + 55,815 = 56,503 bytes (`preBytes` 688, `packed` 55,815, `published.proof.val.length = 56503`), the prover's verifier `ProverAspis...one_tx.verify_unobserved` accepts `packed`, and the `AspisX1` verifier `AspisX1...one_tx.verify_unobserved` accepts `packed`.

**Withdrawal twin** (`..._withdrawal_adopted`): the same 74 hypothesis names; five types differ: `p : PoolV1WithdrawalPublicV1`, `w_rust : PoolV1PairForestWithdrawalWitnessV1`, `hpay : c.payment = .Withdrawal p`, `hcompile` over `compile_pool_v1_pair_forest_withdrawal_merged_c1_v1`, and `hwallet : (p.change_commitment[7]!).val ≠ 0`. **`prove_for_publication` form** (`prove_for_publication_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}_adopted`): the same 74 hypotheses as the emitted form of the same direction (checked by script); the conclusion is stated over `RealR1_client.publication.prove_for_publication` and carries one more antecedent, `HostCoreAttemptAgree` (below).

**`DigestAgree`** is not a binder: it is the antecedent of the first conjunct of the conclusion. Class (iii), two implementations of one function, as in part one (section hd).

**`HostCoreAttemptAgree`** (`CpAlignFinalComposed.lean`, quoted below) is a premise of the `prove_for_publication` form only, as an antecedent in the conclusion next to `DigestAgree`; the emitted form does not have it. It states that one attempt of the prover, `prove_masked_attempt_timed_with_digest` run with the host SHA-256 digest and the core non-degeneracy check (`HostSha256`, `CoreCheck`), equals the same attempt run with the oracle digest `Asm.oracleDigest` and `nonDegenerateCheckInst`, for every secrets value and state. The emitted form is stated over `prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest ... PTOP.R2L.Asm3.nonDegenerateCheckInst`, the object that the privacy and redirect page theorems are stated over; the `prove_for_publication` form is about the host-digest function and needs `HostCoreAttemptAgree` to transfer. No theorem in this repository proves `HostCoreAttemptAgree` and it is on no adoption list: it is neither proved nor adopted.

## `hwallet` (class iv)

Input condition, not proved in Lean: the payment is one the wallet constructor accepts. The wallet refuses a transfer whose recipient commitment has limb 7 equal to zero, and a withdrawal whose change commitment has limb 7 equal to zero (crates/aspis-wallet/src/spend.rs, Error::InvalidCommitment), and its note builder samples the salt again until the commitment passes (crates/aspis-wallet/src/notes.rs, salt_with). These functions are not in the translated code, so this is a fact about the source that the proof takes as given. It is not a library row and not an allocation hypothesis.


## Class (i): library rows, adopted (29)

### hco

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-3 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:71`):

<!-- BIND2 hco -->
```lean
(hco : I3.StdU16CountOnesAdopted16Nov)
```
- **Definition** (`proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean:15`) (text identical to the privacy list entry A-3 after whitespace: **True**):

<!-- DEF2 hco -->
```lean
def StdU16CountOnesAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.count_ones m = ok n ∧
    n.val = (List.range 16).countP (fun i => m.val.testBit i)
```

### htz

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-4 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:72`):

<!-- BIND2 htz -->
```lean
(htz : I3.StdU16TrailingZerosAdopted16Nov)
```
- **Definition** (`proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean:21`) (text identical to the privacy list entry A-4 after whitespace: **True**):

<!-- DEF2 htz -->
```lean
def StdU16TrailingZerosAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.trailing_zeros m = ok n ∧
    (m.val = 0 → n.val = 16) ∧
    (m.val ≠ 0 → n.val < 16 ∧ m.val.testBit n.val = true ∧ ∀ j, j < n.val → m.val.testBit j = false)
```

### hrange

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-8 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:73`):

<!-- BIND2 hrange -->
```lean
(hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
```
- **Definition** (`proofs/privacy/one-payment-relayer/lean/PartialCellLawsS7.lean:21`) (text identical to the privacy list entry A-8 after whitespace: **True**):

<!-- DEF2 hrange -->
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

### hpair

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-9 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:74`):

<!-- BIND2 hpair -->
```lean
(hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
```
- **Definition** (`proofs/privacy/one-payment-relayer/lean/PartialCellLawsS7.lean:30`) (text identical to the privacy list entry A-9 after whitespace: **True**):

<!-- DEF2 hpair -->
```lean
def _root_.AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver : Prop :=
  ∀ x y : Usize × Usize,
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize x y =
      .ok (decide (x = y))
```

### sortAdopted

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-10 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:76`):

<!-- BIND2 sortAdopted -->
```lean
(sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
```
- **Definition** (`proofs/prover-rust/trace-and-checks/lean/CompilerRowPadActive26e.lean:14`) (text identical to the privacy list entry A-10 after whitespace: **True**):

<!-- DEF2 sortAdopted -->
```lean
def StdSortUnstableU16Adopted16Nov : Prop :=
  ∀ (s s' : Slice U16), core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s' →
    List.Perm s'.val s.val ∧ List.Pairwise (fun a b => a.val ≤ b.val) s'.val
```

### dedupAdopted

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-11 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:78`):

<!-- BIND2 dedupAdopted -->
```lean
(dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
```
- **Definition** (`proofs/prover-rust/trace-and-checks/lean/CompilerRowPadActive26e.lean:30`) (text identical to the privacy list entry A-11 after whitespace: **True**):

<!-- DEF2 dedupAdopted -->
```lean
def StdVecDedupU16Adopted16Nov : Prop :=
  ∀ (v v' : alloc.vec.Vec U16), alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v' →
    v'.val = dedupConsec26 v.val
```

### dedupTotal

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-15 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:77`):

<!-- BIND2 dedupTotal -->
```lean
(dedupTotal : GlueVecDedupU16Total)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueActiveRowsList.lean:24`) (text identical to the privacy list entry A-15 after whitespace: **True**):

<!-- DEF2 dedupTotal -->
```lean
def GlueVecDedupU16Total : Prop :=
  ∀ v : alloc.vec.Vec U16,
    ∃ v', alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v'
```

### mt1

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-16 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:80`):

<!-- BIND2 mt1 -->
```lean
(mt1 : StdMemTakeVecM31Total)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueApplyTotal.lean:25`) (text identical to the privacy list entry A-16 after whitespace: **True**):

<!-- DEF2 mt1 -->
```lean
def StdMemTakeVecM31Total : Prop :=
  ∀ v : alloc.vec.Vec aspis_core.field.M31,
    ∃ s, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31) v = ok (v, s)
```

### mt2

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-17 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:81`):

<!-- BIND2 mt2 -->
```lean
(mt2 : StdMemTakeArrVecM31Total)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueApplyTotal.lean:30`) (text identical to the privacy list entry A-17 after whitespace: **True**):

<!-- DEF2 mt2 -->
```lean
def StdMemTakeArrVecM31Total : Prop :=
  ∀ a : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
    ∃ s, core.mem.take (core.default.DefaultArray 10#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) a = ok (a, s)
```

### mt3

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-18 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:82`):

<!-- BIND2 mt3 -->
```lean
(mt3 : StdMemTakeVecQM31Total)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueApplyTotal.lean:36`) (text identical to the privacy list entry A-18 after whitespace: **True**):

<!-- DEF2 mt3 -->
```lean
def StdMemTakeVecQM31Total : Prop :=
  ∀ v : alloc.vec.Vec aspis_core.field.QM31,
    ∃ s, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) v = ok (v, s)
```

### hopt64

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A-19 (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:88`):

<!-- BIND2 hopt64 -->
```lean
(hopt64 : StdOptionEqU64)
```
- **Definition** (`proofs/prover-rust/stage-8-prelude/R2LX8ValidPublic.lean:25`) (text identical to the privacy list entry A-19 after whitespace: **True**):

<!-- DEF2 hopt64 -->
```lean
def StdOptionEqU64 : Prop :=
  ∀ a b : Option U64,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      ok (decide (a = b))
```

### hclone

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A7-3 (adopted 7 December 2026)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:87`):

<!-- BIND2 hclone -->
```lean
(hclone : Pin3Con.StdRangeCloneUsizeTotal)
```
- **Definition** (`proofs/prover-rust/folded-sumcheck/surrounding-contracts/Pin3ConFieldTotal.lean:51`) (text identical to the privacy list entry A7-3 after whitespace: **True**):

<!-- DEF2 hclone -->
```lean
def StdRangeCloneUsizeTotal : Prop :=
  ∀ input : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize input = ok input
```

### hunwrap

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A7-4 (adopted 7 December 2026)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:89`):

<!-- BIND2 hunwrap -->
```lean
(hunwrap : StdResultUnwrapOrElseCircle)
```
- **Definition** (`proofs/prover-rust/stage-5-7/R2LS57Sampler.lean:33`) (text identical to the privacy list entry A7-4 after whitespace: **True**):

<!-- DEF2 hunwrap -->
```lean
def StdResultUnwrapOrElseCircle : Prop :=
  ∀ (r : core.result.Result aspis_core.circle.SecureCirclePoint aspis_core.circle.CirclePointError)
    (row : aspis_core.r0_transcript.CircleRow),
    core.result.Result.unwrap_or_else
      sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint
      r row =
      match r with
      | .Ok v => ok v
      | .Err e =>
        sampler.circle_sample.closure.Insts.CoreOpsFunctionFnOnceTupleCirclePointErrorSecureCirclePoint.call_once
          row e
```

### sortTotal

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A7-5 (adopted 7 December 2026)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:75`):

<!-- BIND2 sortTotal -->
```lean
(sortTotal : GlueSortUnstableU16Total)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueActiveRowsList.lean:16`) (text identical to the privacy list entry A7-5 after whitespace: **True**):

<!-- DEF2 sortTotal -->
```lean
def GlueSortUnstableU16Total : Prop :=
  ∀ s : Slice U16, ∃ s', core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s'
```

### zRow

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A7-9 (the list adopts `ZeroizingArray32Row` as B-12 on 7 December 2026 and projects its second field as A7-9)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:83`):

<!-- BIND2 zRow -->
```lean
(zRow : ZeroizingArray32Row)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueStage13Exit.lean:33`) (text identical to the privacy list entry A7-9 after whitespace: **True**):

<!-- DEF2 zRow -->
```lean
structure ZeroizingArray32Row : Prop where
  new_ok : ∀ a : Array U8 32#usize,
    ∃ z : zeroize.Zeroizing (Array U8 32#usize),
      zeroize.Zeroizing.new
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a = ok z ∧
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok a ∧
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok (Array.to_slice a)
  zeroize_ok : ∀ z : zeroize.Zeroizing (Array U8 32#usize),
    ∃ z0, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok z0
```

### row32

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A7-10 (adopted 7 December 2026; the list quotes the row at the instance `wrap32`)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:95`):

<!-- BIND2 row32 -->
```lean
(row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
```
- **Definition** (`proofs/privacy/real-prover/assembly/R2LAsmEntropy.lean:45`):

<!-- DEF2 row32 -->
```lean
structure ZeroizingArrayRow (n : Usize)
    (wrap : Array U8 n → zeroize.Zeroizing (Array U8 n)) : Prop where
  new_eq : ∀ a, zeroize.Zeroizing.new (byteZeroize n) a = ok (wrap a)
  deref_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (byteZeroize n)
    (wrap a) = ok a
  deref_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut (byteZeroize n)
    (wrap a) = ok (a, wrap)
  as_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut
    (Array.Insts.CoreConvertAsMutSlice U8 n) (byteZeroize n) (wrap a) =
    ok ((Array.to_slice_mut a).1, fun s => wrap ((Array.to_slice_mut a).2 s))
```

### row64

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A7-11 (adopted 7 December 2026; same definition as row32 at `wrap64`)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:96`):

<!-- BIND2 row64 -->
```lean
(row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
```
- **Definition** (`proofs/privacy/real-prover/assembly/R2LAsmEntropy.lean:45`):

<!-- DEF2 row64 -->
```lean
structure ZeroizingArrayRow (n : Usize)
    (wrap : Array U8 n → zeroize.Zeroizing (Array U8 n)) : Prop where
  new_eq : ∀ a, zeroize.Zeroizing.new (byteZeroize n) a = ok (wrap a)
  deref_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (byteZeroize n)
    (wrap a) = ok a
  deref_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut (byteZeroize n)
    (wrap a) = ok (a, wrap)
  as_mut_eq : ∀ a, zeroize.Zeroizing.Insts.CoreConvertAsMut.as_mut
    (Array.Insts.CoreConvertAsMutSlice U8 n) (byteZeroize n) (wrap a) =
    ok ((Array.to_slice_mut a).1, fun s => wrap ((Array.to_slice_mut a).2 s))
```

### hasref32

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: privacy list A7-12 (adopted 7 December 2026)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:97`):

<!-- BIND2 hasref32 -->
```lean
(hasref32 : ZeroizingAsRef32Row wrap32)
```
- **Definition** (`proofs/prover-rust/stage-8-opening/R2LS8PrefixSetup.lean:36`):

<!-- DEF2 hasref32 -->
```lean
def ZeroizingAsRef32Row (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)) :
    Prop :=
  ∀ a : Array U8 32#usize,
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (wrap32 a) = ok (Array.to_slice a)
```

### ContractNe

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one of this document (verifier trust-map row, section hNeX1 / ContractNe)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:112`):

<!-- BIND2 ContractNe -->
```lean
(ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
```
- **Definition** (`proofs/soundness/verifier-and-pool/refine/contracts/CoreArraySliceOps_sliceArrayNe.lean:17`):

<!-- DEF2 ContractNe -->
```lean
def _root_.AspisContracts.CoreArraySliceOps.sliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))
```

### ContractMap

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one of this document (verifier trust-map row, section hMapX1 / ContractMap)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:113`):

<!-- BIND2 ContractMap -->
```lean
(ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
```
- **Definition** (`proofs/soundness/verifier-and-pool/refine/contracts/CoreArraySliceOps_arrayMap.lean:20`):

<!-- DEF2 ContractMap -->
```lean
def _root_.AspisContracts.CoreArraySliceOps.arrayMap : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapList inst a.val f
        Result.ok ys)
```

### ContractAny

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one of this document (verifier trust-map row, section hAnyX1 / ContractAny)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:114`):

<!-- BIND2 ContractAny -->
```lean
(ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
```
- **Definition** (`proofs/soundness/verifier-and-pool/refine/contracts/CoreIteratorAny_chunksExactU8.lean:21`):

<!-- DEF2 ContractAny -->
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

### ContractUnwrap

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one of this document (verifier trust-map row, section hUnwrapX1 / ContractUnwrap)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:115`):

<!-- BIND2 ContractUnwrap -->
```lean
(ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
```
- **Definition** (`proofs/soundness/verifier-and-pool/refine/contracts/CoreOptionResultCombinators_unwrapOrElse.lean:10`):

<!-- DEF2 ContractUnwrap -->
```lean
def _root_.AspisContracts.CoreOptionResultCombinators.unwrapOrElse : Prop :=
  ∀ {T E F : Type} (inst : core.ops.function.FnOnce F E T)
      (r : core.result.Result T E) (f : F),
    core.result.Result.unwrap_or_else inst r f =
      match r with
      | .Ok x => .ok x
      | .Err e => inst.call_once f e
```

### ContractReserve

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one of this document (verifier trust-map row, section hResX1 / ContractReserve)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:116`):

<!-- BIND2 ContractReserve -->
```lean
(ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
```
- **Definition** (`proofs/soundness/verifier-and-pool/refine/contracts/AllocatorABICompilerSourceToELF_tryReserveExact.lean:23`):

<!-- DEF2 ContractReserve -->
```lean
def _root_.AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact : Prop :=
  ∀ {T : Type} (A : Type) (v : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError) (out : alloc.vec.Vec T),
    alloc.vec.Vec.try_reserve_exact A v n = Result.ok (r,out) → out = v
```

### ContractClone

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one of this document (verifier trust-map row, section hCloneX1 / ContractClone)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:117`):

<!-- BIND2 ContractClone -->
```lean
(ContractClone : AspisContracts.TrustedStd.rangeClone)
```
- **Definition** (`proofs/soundness/verifier-and-pool/refine/contracts/TrustedStd_rangeClone.lean:12`):

<!-- DEF2 ContractClone -->
```lean
def _root_.AspisContracts.TrustedStd.rangeClone : Prop :=
  ∀ r : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize r = .ok r
```

### hNePA

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one: adopted by the owner as written on 7 December 2026 (section hNePA, `PASliceArrayNe`)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:120`):

<!-- BIND2 hNePA -->
```lean
(hNePA : PASliceArrayNe)
```
- **Definition** (`proofs/completeness/real-prover-link/CpVerifMain.lean:57`):

<!-- DEF2 hNePA -->
```lean
def PASliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    _root_.Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))
```

### hOptEqX1

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: part one: adopted by the owner as written on 7 December 2026 (section hOptEqX1, `X1OptionEqU64`)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:137`):

<!-- BIND2 hOptEqX1 -->
```lean
(hOptEqX1 : X1OptionEqU64)
```
- **Definition** (`proofs/completeness/real-prover-link/CpVerifTerminal.lean:93`):

<!-- DEF2 hOptEqX1 -->
```lean
def X1OptionEqU64 : Prop :=
  ∀ a b : Option U64,
    AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      ok (decide (a = b))
```

### hPairNe

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: adopted by the owner as written, 8 December 2026. Plain reading: `!=` on pairs of 32-bit numbers is true exactly when the pairs differ.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:56`):

<!-- BIND2 hPairNe -->
```lean
(hPairNe : StdPairNeU32)
```
- **Definition** (`proofs/completeness/real-prover-link/CpLinkPackEmitted.lean:103`):

<!-- DEF2 hPairNe -->
```lean
def StdPairNeU32 : Prop :=
  ∀ p q : U32 × U32,
    Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU32 core.cmp.PartialEqU32 p q =
      ok (decide (p ≠ q))
```

### hSort

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: adopted by the owner as written, 8 December 2026. Plain reading: `sort_unstable` on a slice of 32-bit numbers always succeeds and returns the same elements in non-decreasing order. Accuracy note: the row bundles totality with the functional property.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:57`):

<!-- BIND2 hSort -->
```lean
(hSort : StdSortUnstableU32)
```
- **Definition** (`proofs/completeness/real-prover-link/CpLinkPackEmitted2.lean:516`):

<!-- DEF2 hSort -->
```lean
def StdSortUnstableU32 : Prop :=
  ∀ s : Slice U32, ∃ s' : Slice U32,
    core.slice.Slice.sort_unstable core.cmp.OrdU32 s = ok s' ∧
    s'.val.Perm s.val ∧
    s'.val.Pairwise (fun a b => a.val ≤ b.val)
```

### hDedup

- **Class**: (i) LIBRARY ROW, ADOPTED
- **Where adopted / why this class**: adopted by the owner as written, 8 December 2026. Plain reading: on sorted input `Vec<u32>::dedup` always succeeds and returns the same values, strictly increasing, no longer than the input. Accuracy notes: the row bundles totality with the functional property; it is for sorted input only.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:58`):

<!-- BIND2 hDedup -->
```lean
(hDedup : StdVecDedupU32)
```
- **Definition** (`proofs/completeness/real-prover-link/CpLinkPackEmitted2.lean:523`):

<!-- DEF2 hDedup -->
```lean
def StdVecDedupU32 : Prop :=
  ∀ v : alloc.vec.Vec U32, v.val.Pairwise (fun a b => a.val ≤ b.val) →
    ∃ v' : alloc.vec.Vec U32,
      alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32 v = ok v' ∧
      v'.val.Pairwise (fun a b => a.val < b.val) ∧
      v'.val.length ≤ v.val.length ∧
      (∀ x : U32, x ∈ v'.val ↔ x ∈ v.val)
```

## Class (ii): allocation success (named hypotheses, not rows) (12)

### reserve72

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: privacy list section 4 item 1 (allocation success, "not a library row"; not adopted as a library row)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:70`):

<!-- BIND2 reserve72 -->
```lean
(reserve72 : I2.StdVecTryReserveExactRows72Success)
```
- **Definition** (`proofs/prover-rust/merkle-and-storage/lean/StdReserveSuccess10.lean:8`):

<!-- DEF2 reserve72 -->
```lean
def StdVecTryReserveExactRows72Success
    (tryReserve : Type → alloc.vec.Vec PoolV1PairCopyRowLinkV1 → Usize →
      Result (core.result.Result Unit alloc.collections.TryReserveError ×
        alloc.vec.Vec PoolV1PairCopyRowLinkV1) := @alloc.vec.Vec.try_reserve_exact _) : Prop :=
  ∀ v : alloc.vec.Vec PoolV1PairCopyRowLinkV1, v.val.length = 64 →
    ∃ out, tryReserve alloc.alloc.Global v 72#usize = ok (.Ok (), out)
```

### hAlloc57

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: privacy list section 4 item 2
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:102`):

<!-- BIND2 hAlloc57 -->
```lean
(hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
```
- **Definition** (`proofs/prover-rust/stage-5-7/R2LS57ModelDef.lean:53`):

<!-- DEF2 hAlloc57 -->
```lean
def Stage57AllocationRequirements : NativeAllocationRequirements where
  reserve := fun _ _ _ _ => False
  tryReserveExact := fun T A v n =>
    A = alloc.alloc.Global ∧
    ((T = Usize ∧ HEq v (alloc.vec.Vec.new Usize) ∧ (n = 2#usize ∨ n = 27#usize)) ∨
     (T = host_commitment.Word ∧
        HEq v (alloc.vec.Vec.new host_commitment.Word) ∧ (n = 2#usize ∨ n = 27#usize)) ∨
     (T = Array aspis_core.field.wide_exact.WideExact 1024#usize ∧
        HEq v (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) ∧
        (n = 2#usize ∨ n = 27#usize)) ∨
     (T = Array U8 32#usize ∧
        HEq v (alloc.vec.Vec.new (Array U8 32#usize)) ∧ n = 262144#usize) ∨
     (T = alloc.vec.Vec aspis_core.field.M31 ∧
        HEq v (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.M31)) ∧ n = 4#usize) ∨
     (T = alloc.vec.Vec aspis_core.field.QM31 ∧
        HEq v (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.QM31)) ∧ n = 4#usize) ∨
     (T = aspis_core.field.M31 ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.M31) ∧ n.val ≤ 1048576) ∨
     (T = aspis_core.field.QM31 ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.QM31) ∧ n.val ≤ 1048576))
  intoBoxedSlice := fun _ _ _ => False
```

### halloc

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: privacy list section 4 item 3
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:103`):

<!-- BIND2 halloc -->
```lean
(halloc : Stage4AllocSuccess)
```
- **Definition** (`proofs/privacy/real-prover/publication-fixes/FixClosureDomainNew.lean:37`):

<!-- DEF2 halloc -->
```lean
structure Stage4AllocSuccess : Prop where
  salts_reserve : ∃ v : alloc.vec.Vec (Array U8 32#usize),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize = ok (.Ok (), v)
  domain_points_reserve : ∃ v : alloc.vec.Vec (aspis_core.r0.domain.Point aspis_core.field.M31),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (aspis_core.r0.domain.Point aspis_core.field.M31)) 262144#usize =
      ok (.Ok (), v)
  domain_levels_reserve : ∃ v : alloc.vec.Vec (alloc.vec.Vec aspis_core.field.M31),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (alloc.vec.Vec aspis_core.field.M31)) 9#usize = ok (.Ok (), v)
  domain_level_m31_reserve : ∀ d : Nat, d < 9 → ∀ n : Usize, n.val = 2 ^ (18 - d) →
    ∃ v : alloc.vec.Vec aspis_core.field.M31,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.M31) n = ok (.Ok (), v)
```

### havail8

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: privacy list section 4 item 4
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:104`):

<!-- BIND2 havail8 -->
```lean
(havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
```
- **Definition** (`proofs/prover-rust/stage-8-prelude/R2LX8Settled.lean:40`):

<!-- DEF2 havail8 -->
```lean
def Stage8AllocationRequirements : NativeAllocationRequirements where
  reserve := fun _ _ _ _ => False
  tryReserveExact := fun T A v n =>
    A = alloc.alloc.Global ∧
    ((T = aspis_core.field.wide_exact.WideExact ∧
        HEq v (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) ∧ n.val ≤ 262144) ∨
     (T = Array U8 32#usize ∧
        HEq v (alloc.vec.Vec.new (Array U8 32#usize)) ∧ n = 262144#usize))
  intoBoxedSlice := fun _ _ _ => False
```

### haw

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: privacy list section 4 item 5 (model-level allocation success, `weights_total`)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:105`):

<!-- BIND2 haw -->
```lean
(haw : ∀ m k, c.effects.allocateWeights m k = true)
```

### hae

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: privacy list section 4 item 6 (model-level allocation success, `evaluation_total`)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:106`):

<!-- BIND2 hae -->
```lean
(hae : ∀ q, c.effects.allocateEvaluation q = true)
```

### hAlloc

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: part one: ALLOCATION (hypothesis about the environment)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:118`):

<!-- BIND2 hAlloc -->
```lean
(hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
```
- **Definition** (`proofs/soundness/rust-verifier/src/AspisBlitzRustAllocFilter.lean:46`):

<!-- DEF2 hAlloc -->
```lean
def VerifierSevenAllocsOK : Prop :=
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U8) 14759#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 29#usize)) 3#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 6#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 4#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new aspis_core.field.QM31) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new U64) 416#usize = .ok (.Ok (), out)) ∧
  (∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.QM31 4#usize)) 26#usize = .ok (.Ok (), out))
```

### hBox

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: part one: ALLOCATION (hypothesis about the environment)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:119`):

<!-- BIND2 hBox -->
```lean
(hBox : AspisBlitzRustClean.ClaimsBoxOK)
```
- **Definition** (`proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFilter.lean:33`):

<!-- DEF2 hBox -->
```lean
def ClaimsBoxOK : Prop :=
  ∃ (vec : alloc.vec.Vec (Array aspis_core.field.QM31 29#usize))
    (box : Slice (Array aspis_core.field.QM31 29#usize))
    (seed : Array (Array aspis_core.field.QM31 29#usize) 3#usize),
    aspis_core.r0.heap.filled
      (Array.Insts.CoreMarkerCopy 29#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
      3#usize (Array.repeat 29#usize aspis_core.field.QM31.ZERO) = .ok (.Ok vec) ∧
    alloc.vec.Vec.into_boxed_slice alloc.alloc.Global vec = .ok box ∧
    BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize box = .ok (.Ok seed)
```

### hSmallPA

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: part one: ALLOCATION
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:131`):

<!-- BIND2 hSmallPA -->
```lean
(hSmallPA : SmallTryReserveOkPA)
```
- **Definition** (`proofs/completeness/real-prover-link/CpVerifReverseFold.lean:43`):

<!-- DEF2 hSmallPA -->
```lean
def SmallTryReserveOkPA : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize), n.val ≤ 416 →
    ∃ v', alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')
```

### hSmallX1

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: part one: ALLOCATION
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:132`):

<!-- BIND2 hSmallX1 -->
```lean
(hSmallX1 : SmallTryReserveOkX1)
```
- **Definition** (`proofs/completeness/real-prover-link/CpLinkVerifyCoeffs.lean:55`):

<!-- DEF2 hSmallX1 -->
```lean
def SmallTryReserveOkX1 : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize), n.val ≤ 416 →
    ∃ v', AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')
```

### hBufPA

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: part one: ALLOCATION
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:133`):

<!-- BIND2 hBufPA -->
```lean
(hBufPA : BufTryReserveOkPA)
```
- **Definition** (`proofs/completeness/real-prover-link/CpVerifReversePrepare.lean:36`):

<!-- DEF2 hBufPA -->
```lean
def BufTryReserveOkPA : Prop :=
  ∀ (v : alloc.vec.Vec U8) (n : Usize), n.val ≤ 14759 →
    ∃ v', _root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (.Ok (), v')
```

### hBoxPA

- **Class**: (ii) ALLOCATION SUCCESS (named hypothesis, not a row)
- **Where adopted / why this class**: part one: ALLOCATION
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:134`):

<!-- BIND2 hBoxPA -->
```lean
(hBoxPA : PABoxClaims3Ok)
```
- **Definition** (`proofs/completeness/real-prover-link/CpVerifReverseWire.lean:30`):

<!-- DEF2 hBoxPA -->
```lean
def PABoxClaims3Ok : Prop :=
  ∀ (v : alloc.vec.Vec (Array ProverAspis.aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    ∃ s a,
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = ok s ∧
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize s = ok (.Ok a)
```

## Class (iv): source facts outside the translation (1)

### hwallet

- **Class**: (iv) SOURCE FACT OUTSIDE THE TRANSLATION
- **Where adopted / why this class**: input condition about the wallet constructor (see the paragraph below); not proved in Lean
- **Statement of the source fact**: Input condition, not proved in Lean: the payment is one the wallet constructor accepts. The wallet refuses a transfer whose recipient commitment has limb 7 equal to zero, and a withdrawal whose change commitment has limb 7 equal to zero (crates/aspis-wallet/src/spend.rs, Error::InvalidCommitment), and its note builder samples the salt again until the commitment passes (crates/aspis-wallet/src/notes.rs, salt_with). These functions are not in the translated code, so this is a fact about the source that the proof takes as given. It is not a library row and not an allocation hypothesis.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:67`):

<!-- BIND2 hwallet -->
```lean
(hwallet : (p.recipient_commitment[7]!).val ≠ 0)
```

## Class (v): scope and execution premises (including data binders) (19)

### D

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the byte-protocol decoder of the model experiment (an object, not a Prop)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:54`):

<!-- BIND2 D -->
```lean
(D : LiteralByteProtocol.Decoder)
```

### X

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the extractor of the model experiment (an object, not a Prop)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:55`):

<!-- BIND2 X -->
```lean
(X : LiteralByteProtocol.Extractor)
```

### c

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the compiled payment (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:59`):

<!-- BIND2 c -->
```lean
(c : CompiledPayment)
```

### st

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the wallet state-only store (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:60`):

<!-- BIND2 st -->
```lean
(st : StateOnlyMaskNonceStore Store)
```

### p

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the public statement of the payment (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:61`):

<!-- BIND2 p -->
```lean
(p : PoolV1PrivateTransferPublicV1)
```

### w_rust

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the witness (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:62`):

<!-- BIND2 w_rust -->
```lean
(w_rust : PoolV1PairForestPrivateTransferWitnessV1)
```

### ctx

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the payment-relation context (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:63`):

<!-- BIND2 ctx -->
```lean
(ctx : PoolV1PaymentRelationContextV1)
```

### s

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the live snapshot (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:64`):

<!-- BIND2 s -->
```lean
(s : PoolV1PairLiveSnapshotV1)
```

### wrap32

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the `Zeroizing` wrapper function for 32-byte arrays (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:93`):

<!-- BIND2 wrap32 -->
```lean
(wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
```

### wrap64

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the `Zeroizing` wrapper function for 64-byte arrays (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:94`):

<!-- BIND2 wrap64 -->
```lean
(wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
```

### failure

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the entropy failure pattern (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:108`):

<!-- BIND2 failure -->
```lean
(failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
```

### fallback

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the fallback field pair (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:109`):

<!-- BIND2 fallback -->
```lean
(fallback : FieldInstance54.QM31 × FieldInstance54.QM31)
```

### pc

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the coin assignment (data)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:110`):

<!-- BIND2 pc -->
```lean
(pc : PC50)
```

### entryCtx

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: data binder: the stage-2 entry context (a structure; data of the model, see the definition)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:138`):

<!-- BIND2 entryCtx -->
```lean
(entryCtx : AspisRefine.Stage2.EntryContext)
```

### hpay

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: the payment is the private transfer `p` (execution premise: which payment is meant)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:65`):

<!-- BIND2 hpay -->
```lean
(hpay : c.payment = .PrivateTransfer p)
```

### hcompile

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: the compiler returns the compiled payment `c.compiled` (execution premise: the translated compiler `compile_pool_v1_pair_forest_private_transfer_merged_c1_v1` ran and produced it)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:66`):

<!-- BIND2 hcompile -->
```lean
(hcompile : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w_rust ctx s = ok (.Ok c.compiled))
```

### hEnv

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: first call from a fresh wallet: entropy available on all 8 attempts and 16 slots, non-zero coins, 8 distinct nonces
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:111`):

<!-- BIND2 hEnv -->
```lean
(hEnv : FreshCallEnvOk c pc)
```
- **Definition** (`proofs/completeness/real-prover-link/CpAlignPrecheck.lean:60`):

<!-- DEF2 hEnv -->
```lean
structure FreshCallEnvOk (c : CompiledPayment) (pc : PC50) : Prop where
  entropy_avail : ∀ (k : Fin 8) (i : Fin 16), (c.effects.data k.val).available i = true
  coins_nonzero : ∀ k : Fin 8,
    PVSim.Prelude.nonzero (pc (k, .nonce)) ∧
    ∃ i : Fin 16, PVSim.Prelude.nonzero (pc (k, .root i)) ∧ PVSim.Prelude.nonzero (pc (k, .saltSeed i))
  nonces_distinct : Function.Injective (fun k : Fin 8 => pc (k, .nonce))
```

### htg

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: the payment record's `traceGuard` callback is the model's `realModelTraceGuard` (a property of the payment object `c`; the privacy page theorem builds it by definition, OWNER-APPROVAL-LIST section 1 item 2; here it is a premise)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:107`):

<!-- BIND2 htg -->
```lean
(htg : c.effects.traceGuard = realModelTraceGuard)
```
- **Definition** (`proofs/privacy/many-payments-guards/lean/QuickRealSatisfier.lean:39`):

<!-- DEF2 htg -->
```lean
def realModelTraceGuard (ch : PublicChallenges7) : Bool :=
  decide (PTOP.GuardModel.traceGuard (realIssued ch))
```

### hres_agree

- **Class**: (v) SCOPE AND EXECUTION PREMISE
- **Where adopted / why this class**: agreement between the wallet store's `reserve` and the model's `reserve` (a callback premise of the execution, stated in the binder)
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:98`):

<!-- BIND2 hres_agree -->
```lean
(hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
```

## NOT ON ANY ADOPTED LIST (13)

Each of these is a hypothesis of the theorem that is not the text of any entry of the privacy list (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), of part one of this document, or of the three rows adopted on 8 December 2026. The note says what was found.

### mapRow

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: privacy list: not listed. `OWNER-ROWS-S7.md` calls `StdArrayMapPointwise19` "the generic pointwise map row that is itself not adopted". It is proved from the adopted `arrayMapProver` (A-1) by `stdArrayMapPointwise19_of_arrayMapProver` (proofs/privacy/real-prover/release/Fix32RowDerivations.lean:119), but `arrayMapProver` is not a hypothesis of this theorem.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:68`):

<!-- BIND2 mapRow -->
```lean
(mapRow : I3.StdArrayMapPointwise19)
```
- **Definition** (`proofs/prover-rust/trace-and-checks/lean/I3StdMapPointwise.lean:11`):

<!-- DEF2 mapRow -->
```lean
def StdArrayMapPointwise19 : Prop :=
  ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F)
    (f : T → Result U)
    (_pure : ∀ a, inst.call_mut state a = (do let b ← f a; ok (b,state)))
    (output : Array U n), core.array.Array.map inst input state=ok output →
    ∀ i : Fin n.val, f input[i.val]! =ok output[i.val]!
```

### contents_exact

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed under this name. The adopted A7-2 row `PTOP.R2L.C.StdVecTryReserveExactContents` (covers Ok and Err) implies this weaker statement (Ok case only), but this text is not the adopted text.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:69`):

<!-- BIND2 contents_exact -->
```lean
(contents_exact : PTOP.R2L.StdTryReserveExactContents)
```
- **Definition** (`proofs/privacy/many-payments/lean-emcarry/R2LInterfaces.lean:978`):

<!-- DEF2 contents_exact -->
```lean
def StdTryReserveExactContents : Prop :=
  ∀ (T A : Type) (v out : alloc.vec.Vec T) (n : Usize),
    alloc.vec.Vec.try_reserve_exact A v n = ok (.Ok (), out) → out.val = v.val
```

### intoIter

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: privacy list section 3: "DISCHARGED (no longer a binder)": proved from `Aeneas.Std` alone by `stdVecIntoIterU16_of_aeneas` (proofs/privacy/real-prover/release/Rel2Defs.lean:303); still a hypothesis here, not an adopted row.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:79`):

<!-- BIND2 intoIter -->
```lean
(intoIter : StdVecIntoIterU16)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueActiveRowMasks.lean:26`):

<!-- DEF2 intoIter -->
```lean
def StdVecIntoIterU16 : Prop :=
  ∃ items : alloc.vec.into_iter.IntoIter U16 → List U16,
    (∀ v : alloc.vec.Vec U16,
      ∃ it, alloc.vec.IntoIteratorVec.into_iter v = ok it ∧ items it = v.val) ∧
    (∀ it : alloc.vec.into_iter.IntoIter U16,
      match items it with
      | [] => ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (none, it')
      | x :: rest =>
        ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x, it') ∧ items it' = rest)
```

### htry_arr

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: privacy list section 3: "DISCHARGED (no longer a binder)": `stdTryFromSliceArrayRow_of_aeneas` (Rel2Defs.lean:293); still a hypothesis here, not an adopted row.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:85`):

<!-- BIND2 htry_arr -->
```lean
(htry_arr : StdTryFromSliceArrayRow)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueC1Write.lean:90`):

<!-- DEF2 htry_arr -->
```lean
def StdTryFromSliceArrayRow : Prop :=
  ∀ {T : Type} (n : Usize) (s : Slice T) (a : Array T n),
    core.array.TryFromSharedArraySlice.try_from n s = ok (.Ok a) → a.val = s.val
```

### hrev

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed. The adopted A-13 is a different text (`PTOP.R2L.C.StdU32ReverseBits`: `reverse_bits x = ok (reverseWord32 x)`).
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:84`):

<!-- BIND2 hrev -->
```lean
(hrev : StdU32ReverseBitsRow)
```
- **Definition** (`proofs/prover-rust/attempt-glue/R2LGlueDomainPt.lean:45`):

<!-- DEF2 hrev -->
```lean
def StdU32ReverseBitsRow : Prop :=
  ∀ x : U32, ∃ y : U32, core.num.U32.reverse_bits x = ok y ∧
    ∀ b : Fin 32, y.val.testBit b.val = x.val.testBit (31 - b.val)
```

### hmap

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed as stated. Proved from the adopted `arrayMapProver` (A-1) by `stdArrayMapTotal_of_arrayMapProver` (Fix32RowDerivations.lean:99); `arrayMapProver` is not a hypothesis of this theorem.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:86`):

<!-- BIND2 hmap -->
```lean
(hmap : Pin3Con.StdArrayMapTotal)
```
- **Definition** (`proofs/prover-rust/folded-sumcheck/surrounding-contracts/Pin3ConFieldTotal.lean:39`):

<!-- DEF2 hmap -->
```lean
def StdArrayMapTotal : Prop :=
  ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F)
    (f : T → Result U)
    (_pure : ∀ a, inst.call_mut state a = (do let b ← f a; ok (b, state)))
    (_tot : ∀ i : Fin n.val, ∃ y, f input[i.val]! = ok y),
    ∃ output : Array U n,
      core.array.Array.map inst input state = ok output ∧
      ∀ i : Fin n.val, f input[i.val]! = ok output[i.val]!
```

### guard2

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed (a structure of library rows of the guard stage).
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:90`):

<!-- BIND2 guard2 -->
```lean
(guard2 : GuardLibraryRows2)
```
- **Definition** (`proofs/prover-rust/attempt-core/R2LGuards2Rows.lean:65`):

<!-- DEF2 guard2 -->
```lean
abbrev GuardLibraryRows2 : Prop :=
  GuardLibraryRows2Spec
    System.Platform.numBits
    alloc.collections.TryReserveError
    @alloc.vec.Vec.try_reserve_exact
    @core.array.Array.map
    (core.slice.Slice.sort_unstable core.cmp.OrdU16)
    (alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16)
    @core.option.Option.Insts.CoreOpsTry_traitTry.branch
    core.num.U32.reverse_bits
```

### hmapQ

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed as stated. Proved from the adopted `arrayMapProver` (A-1) by `arrayMapQueryWords8_of_arrayMapProver` (Fix32RowDerivations.lean:147); `arrayMapProver` is not a hypothesis of this theorem.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:91`):

<!-- BIND2 hmapQ -->
```lean
(hmapQ : ArrayMapQueryWords8)
```
- **Definition** (`proofs/prover-rust/attempt-effects/R2LFacts2Queries.lean:26`):

<!-- DEF2 hmapQ -->
```lean
def ArrayMapQueryWords8 : Prop :=
  ∀ (a : Array U32 8#usize),
    ∃ out : Array U32 8#usize,
      core.array.Array.map
        aspis_core.r0_transcript.query_words.closure.Insts.CoreOpsFunctionFnMutTupleU32U32
        a () = ok out ∧
      ∀ j, j < 8 → out.val[j]!.val = a.val[j]!.val % 2 ^ 18
```

### hRevSpec

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed. The adopted A-13 is `PTOP.R2L.C.StdU32ReverseBits`; this is `PTOP.QuickPin3.StdU32ReverseBits`, a different text (`y.val = rev32 x.val`).
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:92`):

<!-- BIND2 hRevSpec -->
```lean
(hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
```
- **Definition** (`proofs/prover-rust/quick-check-tables/QuickPin3FibreBridge.lean:30`):

<!-- DEF2 hRevSpec -->
```lean
def StdU32ReverseBits : Prop :=
  ∀ x : U32, ∃ y : U32, core.num.U32.reverse_bits x = ok y ∧ y.val = rev32 x.val
```

### hAny

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed. Part one: "hAny is unprovable" (two unrelated `Iterator.any.default` constants); the adopted replacement is `hAnyPA` plus `ContractAny`, which the composed theorem does not use (see CPPORT2-RESULT.md, fourth step, part B).
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:121`):

<!-- BIND2 hAny -->
```lean
(hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
```

### hResPA

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed as stated. Part one: derivable from the adopted A7-2 by `CpRows.paTryReserveExactContents_of_adopted` (CpRowsDerivations.lean:61), but A7-2 is not a hypothesis of this theorem.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:130`):

<!-- BIND2 hResPA -->
```lean
(hResPA : PATryReserveExactContents)
```
- **Definition** (`proofs/completeness/real-prover-link/CpLinkVerifyCoeffs.lean:47`):

<!-- DEF2 hResPA -->
```lean
def PATryReserveExactContents : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError)
    (v' : alloc.vec.Vec T),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = ok (r, v') → v' = v
```

### hUnwrapPA

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed. The adopted A7-4 is the narrower `StdResultUnwrapOrElseCircle`; `PAUnwrapOrElse` is the general statement over all types and closures.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:135`):

<!-- BIND2 hUnwrapPA -->
```lean
(hUnwrapPA : PAUnwrapOrElse)
```
- **Definition** (`proofs/completeness/real-prover-link/CpLinkVerifySemantic.lean:43`):

<!-- DEF2 hUnwrapPA -->
```lean
def PAUnwrapOrElse : Prop :=
  ∀ {T E F : Type} (inst : core.ops.function.FnOnce F E T)
    (r : core.result.Result T E) (f : F),
    _root_.core.result.Result.unwrap_or_else inst r f =
      match r with
      | .Ok x => ok x
      | .Err e => inst.call_once f e
```

### hMapPA

- **Class**: NOT ON ANY ADOPTED LIST
- **Where adopted / why this class**: not listed as stated. Part one: derivable from the adopted `arrayMapProver` (A-1) by `CpRows.paArrayMap_of_adopted` (CpRowsDerivations.lean:87), which is not a hypothesis of this theorem.
- **Binder** (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean:136`):

<!-- BIND2 hMapPA -->
```lean
(hMapPA : PAArrayMap)
```
- **Definition** (`proofs/completeness/real-prover-link/CpLinkVerifyPrepare.lean:44`):

<!-- DEF2 hMapPA -->
```lean
def PAArrayMap : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← _root_.core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys, _) ← AspisContracts.CoreArraySliceOps.mapList inst a.val f
        Result.ok ys)
```

## `HostCoreAttemptAgree` (premise of the `prove_for_publication` form only)

Definition (`proofs/completeness/real-prover-link/CpAlignFinalComposed.lean:745`):

<!-- DEF2 HostCoreAttemptAgree -->
```lean
def HostCoreAttemptAgree (H : Hash) {S : Type} (st : StateOnlyMaskNonceStore S)
    (pub : r0.Public) (compiled : PoolV1PairForestMergedC1CompilationV1) : Prop :=
  ∀ (val : StateOnlyAttemptSecrets) (s : S),
    prover.prove_masked_attempt_timed_with_digest
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 st
      prover.CoreCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 () val s () =
    prover.prove_masked_attempt_timed_with_digest
      Asm.oracleDigest st
      PTOP.R2L.Asm3.nonDegenerateCheckInst
      pub compiled transport.Variant.S2 H val s ()
```
