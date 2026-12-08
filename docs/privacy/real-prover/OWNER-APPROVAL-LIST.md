# Owner Approval List — `PTOP.R2L.Rel2.privacy_browser_page_release`

**Target theorem**: `PTOP.R2L.Rel2.privacy_browser_page_release` (`proofs/privacy/real-prover/release/Rel2RelBrowser.lean:65-191`; the statement as it stands after the prover pin step, see `docs/privacy/real-prover/CHANGES-PIN-STEP.md`)
**Rust / crate / page pins**: this tree (`codex/release-unified-20261207`): the wallet function is `crates/aspis-wallet` at this tree, the page crate and page JS are this tree's `demo-solflare-browser`; the page built from these sources has run on devnet since 7 December 2026 (wasm sha256 `c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3`, `docs/pq-notes/PQ-PIN-RECORD-DRAFT.md` section 4.6). The translated wallet package `proofs/extracted/page-wrapper/WrapD` is regenerated from this tree by `build/proofs/emission/page-wrapper/` (see `docs/privacy/UNIFIED-RESULT.md`). Rust toolchain `nightly-2026-09-17`, `zeroize 1.8.1`. Status of the theorems: closed pending the release rebuild.
**Recounted directly from**: `proofs/privacy/real-prover/release/Rel2RelBrowser.lean:65-130` by script (32 type/data parameters, **34 explicit hypotheses** = 33 `Prop`-sorted + the structure hypothesis `wc`; the statement before the pin step had 43 = 42 + `wc`), **0** Class (B) unapproved library rows, **0** `PlatformWord64` / word-size hypotheses, **0** atomic or progress-sink hypotheses

### Five-Line Summary for Record

1. **Class (A) — Adopted before 7 December 2026 (14 library rows still bind, plus 3 exhibit-only fields)**: 14 of the 19 Rust standard-library rows adopted in earlier owner records (5 no longer bind: `contents`, `hopt32`, `andT`, `andW`, `has_slice`) (16 Nov, 19 Nov, 23 Nov, 1 Dec, and 2 Dec 2026).
2. **Class (A7) — Adopted by the owner on 7 December 2026 with `"yes to both"` (8 library rows still bind)**: the owner approved all 15 rows of `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md` (`archive wip/privacy/pv-fix32`). Of those 15 rows, **7 are gone** (`hAtom` removed with the atomic counter in `cf78a80c7ce`; `intoIter` and `htry_arr` proved unconditionally from `Aeneas.Std` alone; `rangeRow`, `tfRow`, `optEq`, `hopt_as_ref` no longer needed after the prover pin step), **7** remain verbatim, and **1** (`zRow : ZeroizingArray32Row`) is used strictly in its one-clause consequence `zZeroize : ZeroizingArray32ZeroizeRow`.
3. **Class (B) — Unapproved library rows (0)**: **zero** library rows await owner approval; every library row in the final statement has its text in a cited owner adoption record.
4. **Allocation-success assumptions (6 rows = 4 host-RAM + 2 model allocation callbacks, separate from library rows)**: `reserve72`, `hAlloc57`, `halloc`, `havail8` (finite host/WASM RAM `Vec` reservations up to 16 MiB). `reserve72` now has the type `I2.StdVecTryReserveExactRows72Success`: it says that one specific `try_reserve_exact` of 72 elements on a 64-element vector succeeds. It is not a library row and was not put to the owner as one; the old `reserve72` row (`StdVecReserveRows72Success`, a `Vec::reserve` claim) was explicitly not adopted on 19 Nov 2026, plus `weights_total` and `evaluation_total` (model-level allocation-success callbacks, discharged in the exhibit).
5. **External model assumptions (2, outside the Lean binders) & allowlisted externals (45)**: (1) SHA-256 random oracle (the page calls the emitted 1-line `HostSha256` caller `WrapD.spend.browser_prover.prove_payment_for_publication` where the theorem passes `oracleWrapDDigest`); (2) the page's fixed-size OPFS nonce file (`nonces.bin`, `K = 65,536`, `demo-solflare-browser/web/rpc_bridge.js` at this tree) behaves as `pageNonceFileStore`. External constants: **45** `ProverAspis` allowlisted externals (all **6** `core.sync.atomic.*` constants from `WrapAspis` are gone).

---

## 0. Summary Count by Class

| Class / Group | Count | Notes |
|---|---:|---|
| **Class (A) — Library rows adopted before 7 December 2026, still binding** | **14** | Verified in repository adoption records (16 Nov, 19 Nov, 23 Nov, 1 Dec, 2 Dec 2026); 19 before the pin step, 5 no longer bind (`contents`, `hopt32`, `andT`, `andW`, `has_slice`). Includes `harrayMap` (1 Dec 2026) and 3 of the 5 Soundness Lead rows (`hrange`, `hpair`, `optBranch`; `andT` and `andW` no longer bind). |
| **Class (A7) — Library rows adopted on 7 December 2026 (`"yes to both"`), still binding** | **8** | Subset still present from the 15 rows of `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md`: 7 gone (`hAtom`, `intoIter`, `htry_arr`, and after the pin step `rangeRow`, `tfRow`, `optEq`, `hopt_as_ref`), 7 verbatim (`tryReserveContents`, `hclone`, `hunwrap`, `sortTotal`, `row32`, `row64`, `hasref32`), 1 used in its one-clause consequence (`zZeroize : ZeroizingArray32ZeroizeRow`, derived from `zRow.zeroize_ok`). |
| **Class (B) — Library rows awaiting approval** | **0** | Every library row in the final statement is in a cited owner adoption record. |
| **Allocation-success assumptions (separate from library rows)** | **6** | 4 host-RAM `Vec` reservation rows (`reserve72 : I2.StdVecTryReserveExactRows72Success`, `hAlloc57`, `halloc`, `havail8`) + 2 per-payment model allocation callbacks (`weights_total`, `evaluation_total`, discharged in the exhibit). |
| **Store & per-payment conditions (discharged in store instances / exhibit)** | **5** | `wc`, `h0`, `hdistinct`, `returned`, `hA`. `wc` is discharged unconditionally in `_nonceFile` (`pageNonceFileStore_contractLive`) and `_inMemoryStore` (`inMemoryPairKeyStore_contractLive`), and all 5 are discharged in `Rel2Exhibit`. |
| **Adversary campaign budget definition** | **1** | `hclass' : CBoundedPost C' q k n p`. |
| **Total explicit hypotheses** | **34** | `14 + 8 + 0 + 6 + 5 + 1 = 34` (33 `Prop`-sorted plus the structure hypothesis `wc`). Before the pin step: `19 + 12 + 0 + 6 + 5 + 1 = 43`, and 42 of those were `Prop`-sorted; `PINSTEP-HEADLINE-DIFF.tsv` counts the `Prop`-sorted ones, 42 before and 33 after. The earlier steps (54 in `Fix32`, 52 in `WrapD`, 47 in `Fix35`) are recorded in the section below. |
| **External / theorem-boundary model assumptions** | **2** | Random oracle (`HostSha256` vs `oracleWrapDDigest`) and JS nonce file behaving as `pageNonceFileStore` (progress callback removed). |
| **Allowlisted external constants in final headlines** | **45** | All 45 are `ProverAspis` externals; all **6** `WrapAspis` `core.sync.atomic.*` constants are gone (`AXIOMS.json`: `ok=True`, `27/27`, `violations=[]`). |
| **Extra std fields used ONLY by the exhibit (`StdRowsNoPlatform`)** | **3** | `iterAll`, `iterAny`, `chunks16` — all 3 adopted verbatim in `StdRows3` on 2 Dec 2026 (§6). `rangeUsize` is no longer in the bundle. |

### Hypotheses Removed or Narrowed Since `Fix32` (54 → 43), and by the Prover Pin Step (43 → 34)

The numbered list gives the changes from `Fix32` to the wallet commit `cf78a80c7ce`. The prover pin step (Rust rewrites listed in the section "No longer assumed after the prover pin step" below) then removed 9 library rows and changed the type of `reserve72`, taking the statement from 43 to 34.


1. **Wrapper atomic counter & progress callback (`-2` hypotheses: `hAtom`, `hSink`, plus `-4` data binders `{P, sink, cp, notify}` and `-6` atomic external constants)**: removed from `crates/aspis-wallet/src/spend.rs` and `demo-solflare-browser/src/browser_payment.rs` at wallet commit `cf78a80c7ce`, re-emitted as `WrapD` (`evidence/wrap-emission-20261207/WrapD/`).
2. **Real effects (`-5` hypotheses: `heg`, `htg`, `hg4`, `hmu`, `hnu`)**: payments are quantified over `U : List RealCompiledPayment` (`proofs/privacy/real-prover/release/Rel2Defs.lean:47-54`, zero `Prop` fields), constructing `realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`, `walletMu`, and `walletNu` by definition; `RealCompiledPayment.map_toCompiledPayment_ofCompiledPayment` proves every list satisfying the 5 old equalities is recovered identically.
3. **Randomness schedule (`-2` hypotheses: `havBelow`, `havFail`)**: availability is constructed as `schedAvail A rngCap availTail` (`proofs/privacy/real-prover/release/Rel2Defs.lean:205-212`); `schedAvail_below` and `schedAvail_fail` hold unconditionally, and `schedAvail_eq_of_old` proves completeness.
4. **Two `Aeneas.Std` rows proved unconditionally (`-2` hypotheses: `intoIter`, `htry_arr`)**:
   - `stdTryFromSliceArrayRow_of_aeneas : StdTryFromSliceArrayRow` (`proofs/privacy/real-prover/release/Rel2Defs.lean:293-299`, 3 standard axioms only, 0 external constants; also in `Fix35ImplicationCheck.lean:30-36`).
   - `stdVecIntoIterU16_of_aeneas : StdVecIntoIterU16` (`proofs/privacy/real-prover/release/Rel2Defs.lean:303-323`, 3 standard axioms only, 0 external constants; also in `Fix35ImplicationCheck.lean:40-60`).
5. **One-clause wiping row (`ZeroizingArray32Row` narrowed to `ZeroizingArray32ZeroizeRow`)**: `byteZeroize32_eq` (`rfl`) confirms identical `Zeroize` instances, `zeroizingArray32ZeroizeRow_of_adopted` projects the single remaining clause directly from the 7 Dec 2026 adopted `ZeroizingArray32Row`, and `zeroizingArray32Row_of_rows` (`proofs/privacy/real-prover/release/Rel2Defs.lean:280-287`) proves the dropped `new_ok` clause from `row32` and `hasref32`.

---

## 1. Verification of the Soundness Lead's 5-Row Adoption Claim (record of 7 December 2026; `andT` and `andW` no longer bind)

All five rows flagged by the Soundness Lead were checked character-by-character against the git records:

| # | Binder & Type in `Rel2RelBrowser.lean` | Adoption Record (commit, file, line, owner words) | Character-by-Character Comparison | Verdict |
|---:|---|---|---|---|
| 1 | `andT : I1.StdFeeAndThenTransfer22` *(no longer a binder after the pin step; record of adoption kept)* (`proofs/privacy/one-payment-relayer/prepared-terminal-s7/CompilerRowValueEntry22.lean:31-35`) | 1 Dec 2026, owner `"ys to tesxtsz"` (`PENDING-RESUME-NOTES.txt:2370`); text at `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:77-81` | **Character-identical** to `OWNER-ROWS-S7.md:77-81`. | **Class (A)** |
| 2 | `andW : I1.StdFeeAndThenWithdrawal22` *(no longer a binder after the pin step; record of adoption kept)* (`proofs/privacy/one-payment-relayer/prepared-terminal-s7/CompilerRowValueEntry22.lean:37-41`) | 1 Dec 2026, owner `"ys to tesxtsz"` (`PENDING-RESUME-NOTES.txt:2370`); text at `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:83-87` | **Character-identical** to `OWNER-ROWS-S7.md:83-87`. | **Class (A)** |
| 3 | `hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver` (`proofs/privacy/one-payment-relayer/lean/PartialCellLawsS7.lean:21-28`) | 1 Dec 2026, owner `"ys to tesxtsz"` (`PENDING-RESUME-NOTES.txt:2370`); text at `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:145-152` | **Character-identical** to `OWNER-ROWS-S7.md:145-152`. | **Class (A)** |
| 4 | `hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver` (`proofs/privacy/one-payment-relayer/lean/PartialCellLawsS7.lean:30-33`) | 1 Dec 2026, owner `"ys to tesxtsz"` (`PENDING-RESUME-NOTES.txt:2370`); text at `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:158-161` | **Character-identical** to `OWNER-ROWS-S7.md:158-161`. | **Class (A)** |
| 5 | `optBranch : PTOP.R2L.C.OptionTryBranchSome` (`proofs/prover-rust/attempt-core/R2LBridge4Wide.lean:318-321`) | 2 Dec 2026, owner `"yes"` to the 6 rows of `StdRows3` (`PENDING-RESUME-NOTES.txt:2935-2936`); text at `1534c2425e3:evidence/r2l-20261130/lean/R2LInhab3Rows.lean:56-57,80` | **Alpha-equivalent (definitionally equal)**: binder `{α : Type}` vs `{T : Type}` and implicit vs explicit `@` (biconditional proved by `rfl` in `Fix32RowDerivations.optionTryBranchSome_iff_stdOptionTryBranch`). | **Class (A)** |

---

## 2. Class (A) — Library Hypotheses Adopted Before 7 December 2026 (14 Rows Bind After the Pin Step; Row Numbers Kept From the Earlier List, 5 Moved to the Closing Section)

Every entry below cites the exact repository adoption record, the Rust function and `nightly-2026-09-17` std source line, a one-line plain-English reading, and the exact Lean text.

### A-1. `harrayMap : AspisContracts.CoreArraySliceOps.arrayMapProver`
- **Rust function & std source**: `core::array::<impl [T; N]>::map` (`core/src/array/mod.rs:609`)
- **Plain-English reading**: Mapping `[T; N]` with `FnMut` closure `f` returns an array whose elements equal left-to-right monadic traversal of `a.val` by `f`.
- **Adoption record**: 1 Dec 2026, owner `"ys to tesxtsz"` (`PENDING-RESUME-NOTES.txt:2370`); **character-identical** to `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:10,27-30`.
- **Exact Lean text** (`proofs/privacy/one-payment-relayer/lean/I3ArrayMapLawS7.lean:20-25`):
```lean
def _root_.AspisContracts.CoreArraySliceOps.arrayMapProver : Prop :=
  ∀ {T F U : Type} {N : Usize} (inst : core.ops.function.FnMut F T U)
      (a : Array T N) (f : F),
    (do let b ← core.array.Array.map inst a f; Result.ok b.val) =
    (do let (ys,_) ← AspisContracts.CoreArraySliceOps.mapListProver inst a.val f
        Result.ok ys)
```

### A-3. `hco : I3.StdU16CountOnesAdopted16Nov`
- **Rust function & std source**: `core::num::<impl u16>::count_ones` (`core/src/num/uint_macros.rs:84`)
- **Plain-English reading**: `u16::count_ones` always succeeds and returns the popcount (0..=16) as a `u32`.
- **Adoption record**: 16 Nov 2026 (`f068a607d04`, `"all fine on my decission"`; `1f947df4ac9:evidence/pv-cand2-20261117/adopted-client-new-rows.md:13-18`, prose-to-Lean transcription).
- **Side-by-side comparison**:
  - *Adopted record (`adopted-client-new-rows.md:18`)*: `Contract: number of 1 bits of x, in 0..=16, as u32; total.`
  - *Exact Lean text (`proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean:15-17`)*:
```lean
def StdU16CountOnesAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.count_ones m = ok n ∧
    n.val = (List.range 16).countP (fun i => m.val.testBit i)
```

### A-4. `htz : I3.StdU16TrailingZerosAdopted16Nov`
- **Rust function & std source**: `core::num::<impl u16>::trailing_zeros` (`core/src/num/uint_macros.rs:177`)
- **Plain-English reading**: `u16::trailing_zeros` always succeeds and returns the count of trailing zero bits (16 iff 0) as a `u32`.
- **Adoption record**: 16 Nov 2026 (`f068a607d04`; `1f947df4ac9:evidence/pv-cand2-20261117/adopted-client-new-rows.md:21-26`).
- **Side-by-side comparison**:
  - *Adopted record (`adopted-client-new-rows.md:26`)*: `Contract: number of trailing 0 bits of x, in 0..=16 (16 iff x = 0), as u32; total.`
  - *Exact Lean text (`proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean:21-24`)*:
```lean
def StdU16TrailingZerosAdopted16Nov : Prop :=
  ∀ m : U16, ∃ n : U32, core.num.U16.trailing_zeros m = ok n ∧
    (m.val = 0 → n.val = 16) ∧
    (m.val ≠ 0 → n.val < 16 ∧ m.val.testBit n.val = true ∧ ∀ j, j < n.val → m.val.testBit j = false)
```

### A-8. `hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver`
- **Rust function & std source**: `core::iter::Iterator::any` on `core::ops::Range<usize>` (`core/src/iter/traits/iterator.rs:2897`)
- **Plain-English reading**: Calling `(lo..hi).any(f)` with a non-panicking pure predicate always returns `true` iff some `lo ≤ i < hi` satisfies `predicate i`.
- **Adoption record**: 1 Dec 2026, owner `"ys to tesxtsz"` (`PENDING-RESUME-NOTES.txt:2370`); **character-identical** to `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:145-152`.
- **Exact Lean text** (`proofs/privacy/one-payment-relayer/lean/PartialCellLawsS7.lean:21-28`):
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

### A-9. `hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver`
- **Rust function & std source**: `<(usize, usize) as PartialEq>::eq` (`core/src/tuple.rs:30`)
- **Plain-English reading**: Comparing two `(usize, usize)` tuples with `==` always succeeds and decides pair equality.
- **Adoption record**: 1 Dec 2026, owner `"ys to tesxtsz"` (`PENDING-RESUME-NOTES.txt:2370`); **character-identical** to `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:158-161`.
- **Exact Lean text** (`proofs/privacy/one-payment-relayer/lean/PartialCellLawsS7.lean:30-33`):
```lean
def _root_.AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver : Prop :=
  ∀ x y : Usize × Usize,
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize x y =
      .ok (decide (x = y))
```

### A-10. `sortAdopted : I3.StdSortUnstableU16Adopted16Nov`
- **Rust function & std source**: `core::slice::<impl [u16]>::sort_unstable` (`core/src/slice/mod.rs:3150`)
- **Plain-English reading**: Whenever `<[u16]>::sort_unstable` returns `ok s'`, `s'` is a non-decreasing permutation of `s` (projection-only; totality is separate in A7-5).
- **Adoption record**: 16 Nov 2026 (`f068a607d04`; `1f947df4ac9:evidence/pv-cand2-20261117/adopted-client-new-rows.md:78-84`).
- **Side-by-side comparison**:
  - *Adopted record (`adopted-client-new-rows.md:83`)*: `Contract: returns a permutation of s that is non-decreasing under Ord; precondition: Ord is a total order (since Rust 1.81 sort may panic on an inconsistent Ord: contract 'sorted permutation, or abort'); no allocation.`
  - *Exact Lean text (`proofs/prover-rust/trace-and-checks/lean/CompilerRowPadActive26e.lean:14-16`)*:
```lean
def StdSortUnstableU16Adopted16Nov : Prop :=
  ∀ (s s' : Slice U16), core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s' →
    List.Perm s'.val s.val ∧ List.Pairwise (fun a b => a.val ≤ b.val) s'.val
```

### A-11. `dedupAdopted : I3.StdVecDedupU16Adopted16Nov`
- **Rust function & std source**: `alloc::vec::Vec::<u16>::dedup` (`alloc/src/vec/mod.rs:3802`)
- **Plain-English reading**: Whenever `Vec<u16>::dedup` returns `ok v'`, `v'` keeps the first element of each maximal run of consecutive equal elements.
- **Adoption record**: 16 Nov 2026 (`f068a607d04`; `1f947df4ac9:evidence/pv-cand2-20261117/adopted-client-new-rows.md:139-144`).
- **Side-by-side comparison**:
  - *Adopted record (`adopted-client-new-rows.md:144`)*: `Contract: removes every element equal (PartialEq) to its retained predecessor: from each maximal run of consecutive equal elements the first is kept; order preserved; total.`
  - *Exact Lean text (`proofs/prover-rust/trace-and-checks/lean/CompilerRowPadActive26e.lean:30-32`)*:
```lean
def StdVecDedupU16Adopted16Nov : Prop :=
  ∀ (v v' : alloc.vec.Vec U16), alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v' →
    v'.val = dedupConsec26 v.val
```

### A-12. `optBranch : PTOP.R2L.C.OptionTryBranchSome`
- **Rust function & std source**: `<Option<T> as core::ops::Try>::branch` (`core/src/option.rs:2875`)
- **Plain-English reading**: Evaluating `?` (`Try::branch`) on `Some(x)` always returns `ControlFlow::Continue(x)`.
- **Adoption record**: 2 Dec 2026, owner `"yes"` to the 6 rows of `StdRows3` (`PENDING-RESUME-NOTES.txt:2935-2936`); text at `1534c2425e3:evidence/r2l-20261130/lean/R2LInhab3Rows.lean:56-57,80`.
- **Side-by-side comparison** (alpha-equivalent; `Fix32RowDerivations.optionTryBranchSome_iff_stdOptionTryBranch` proves exact equivalence by `rfl`):
  - *Adopted 2 Dec 2026 (`1534c2425e3:evidence/r2l-20261130/lean/R2LInhab3Rows.lean:56-57`, instantiated at line `80` with `@core.option.Option.Insts.CoreOpsTry_traitTry.branch`)*:
```lean
  optBranch : ∀ {T : Type} (x : T),
    branch (some x) = ok (core.ops.control_flow.ControlFlow.Continue x)
```
  - *Exact Lean text (`proofs/prover-rust/attempt-core/R2LBridge4Wide.lean:318-321`)*:
```lean
def OptionTryBranchSome : Prop :=
  ∀ {α : Type} (x : α),
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) =
      ok (core.ops.control_flow.ControlFlow.Continue x)
```

### A-13. `revBits : PTOP.R2L.C.StdU32ReverseBits`
- **Rust function & std source**: `core::num::<impl u32>::reverse_bits` (`core/src/num/uint_macros.rs:829`)
- **Plain-English reading**: `u32::reverse_bits` always succeeds and returns the 32-bit bit-reversal of `x`.
- **Adoption record**: 16 Nov 2026 (`f068a607d04`, `adopted-client-new-rows.md:29-34`) and 19 Nov 2026 `OWNER-DECISIONS-20261118.md` §15 (candidate D, explicitly naming `StdU32ReverseBits`).
- **Side-by-side comparison**:
  - *Adopted record (`adopted-client-new-rows.md:34`)*: `Contract: bit i of the result = bit 31 - i of x, for i in 0..32; total.`
  - *Exact Lean text (`proofs/prover-rust/attempt-core/R2LGuards2Rows.lean:11-14`)*:
```lean
def reverseWord32 (x : U32) : U32 := ⟨x.bv.reverse⟩

def StdU32ReverseBits : Prop :=
  ∀ x : U32, core.num.U32.reverse_bits x = ok (reverseWord32 x)
```

### A-15. `dedupTotal : GlueVecDedupU16Total`
- **Rust function & std source**: `alloc::vec::Vec::<u16>::dedup` (`alloc/src/vec/mod.rs:3802`)
- **Plain-English reading**: `Vec<u16>::dedup` always succeeds without panicking or allocating.
- **Adoption record**: 16 Nov 2026 (`f068a607d04`; `1f947df4ac9:evidence/pv-cand2-20261117/adopted-client-new-rows.md:144`, explicitly states `; total.`).
- **Exact Lean text** (`proofs/prover-rust/attempt-glue/R2LGlueActiveRowsList.lean:24-26`):
```lean
def GlueVecDedupU16Total : Prop :=
  ∀ v : alloc.vec.Vec U16,
    ∃ v', alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v'
```

### A-16. `mt1 : StdMemTakeVecM31Total`
- **Rust function & std source**: `core::mem::take::<Vec<M31>>` (`core/src/mem/mod.rs:894`)
- **Plain-English reading**: `core::mem::take` on `Vec<M31>` always returns `ok (v, s)` — the old vector `v` and some new state `s` (does not say what `s` is; strictly weaker than the adopted 16 Nov contract).
- **Adoption record**: 16 Nov 2026 (`f068a607d04`; `1f947df4ac9:evidence/pv-cand2-20261117/adopted-client-new-rows.md:5-10`, `take(x) = (old value of x, T::default()); ...; total.`).
- **Exact Lean text** (`proofs/prover-rust/attempt-glue/R2LGlueApplyTotal.lean:25-27`):
```lean
def StdMemTakeVecM31Total : Prop :=
  ∀ v : alloc.vec.Vec aspis_core.field.M31,
    ∃ s, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31) v = ok (v, s)
```

### A-17. `mt2 : StdMemTakeArrVecM31Total`
- **Rust function & std source**: `core::mem::take::<[Vec<M31>; 10]>` (`core/src/mem/mod.rs:894`)
- **Plain-English reading**: `core::mem::take` on `[Vec<M31>; 10]` always returns `ok (a, s)` — the old array `a` and some new state `s` (`DefaultArray` is an Aeneas definition, not an axiom).
- **Adoption record**: 16 Nov 2026 (`f068a607d04`; `adopted-client-new-rows.md:5-10`, `core::mem::take` + `Vec::default`, both total).
- **Exact Lean text** (`proofs/prover-rust/attempt-glue/R2LGlueApplyTotal.lean:30-33`):
```lean
def StdMemTakeArrVecM31Total : Prop :=
  ∀ a : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
    ∃ s, core.mem.take (core.default.DefaultArray 10#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) a = ok (a, s)
```

### A-18. `mt3 : StdMemTakeVecQM31Total`
- **Rust function & std source**: `core::mem::take::<Vec<QM31>>` (`core/src/mem/mod.rs:894`)
- **Plain-English reading**: `core::mem::take` on `Vec<QM31>` always returns `ok (v, s)` — the old vector `v` and some new state `s` (strictly weaker than the adopted 16 Nov contract).
- **Adoption record**: 16 Nov 2026 (`f068a607d04`; `adopted-client-new-rows.md:5-10`).
- **Exact Lean text** (`proofs/prover-rust/attempt-glue/R2LGlueApplyTotal.lean:36-38`):
```lean
def StdMemTakeVecQM31Total : Prop :=
  ∀ v : alloc.vec.Vec aspis_core.field.QM31,
    ∃ s, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) v = ok (v, s)
```

### A-19. `hopt64 : StdOptionEqU64`
- **Rust function & std source**: `<Option<u64> as PartialEq>::eq` (`core/src/option.rs:2441`)
- **Plain-English reading**: Comparing two `Option<u64>` values with `==` always succeeds and decides equality.
- **Adoption record**: 19 Nov 2026 `OWNER-DECISIONS-20261118.md` §14 (candidate C: `Option<u64>` equality return equation) & 23 Nov 2026 §23; **character-identical** up to `U64` instantiation.
- **Exact Lean text** (`proofs/prover-rust/stage-8-prelude/R2LX8ValidPublic.lean:25-28`):
```lean
def StdOptionEqU64 : Prop :=
  ∀ a b : Option U64,
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 a b =
      ok (decide (a = b))
```

---

## 3. Class (A7) — Library Hypotheses Adopted on 7 December 2026 (8 Rows Bind; 7 of 15 Gone)

**Adoption record**: Owner decision on **7 December 2026** with the words **`"yes to both"`**, adopting all 15 Class (B) rows in the exact list version `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md` (`archive wip/privacy/pv-fix32`).

### Accounting of the 3 Adopted Rows Already Gone Before the Pin Step (4 More Gone After It: See the Closing Section)

#### Rows No Longer Present in `PTOP.R2L.Rel2.privacy_browser_page_release`

- **Former B-1 (`hAtom : AtomicCounterRelaxedRow`, `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:311-343`)**: **GONE** — `PROGRESS_HASH_CALLS` and `ProgressSink` were deleted from `crates/aspis-wallet/src/spend.rs` at wallet commit `cf78a80c7ce` (`WrapD`), eliminating `hAtom` and all 6 `core.sync.atomic.*` external constants.
- **Former B-7 (`intoIter : StdVecIntoIterU16`, `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:412-427`)**: **DISCHARGED (no longer a binder)** — proved unconditionally from `Aeneas.Std` alone by `PTOP.R2L.Rel2.stdVecIntoIterU16_of_aeneas` (`proofs/privacy/real-prover/release/Rel2Defs.lean:303-323`; identical proof in `Fix35ImplicationCheck.lean:40-60`, 3 standard Lean axioms only, 0 external constants).
- **Former B-9 (`htry_arr : StdTryFromSliceArrayRow`, `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:442-451`)**: **DISCHARGED (no longer a binder)** — proved unconditionally from `Aeneas.Std` alone by `PTOP.R2L.Rel2.stdTryFromSliceArrayRow_of_aeneas` (`proofs/privacy/real-prover/release/Rel2Defs.lean:293-299`; identical proof in `Fix35ImplicationCheck.lean:30-36`, 3 standard Lean axioms only, 0 external constants).

### The 8 Class (A7) Rows Used in `PTOP.R2L.Rel2.privacy_browser_page_release`

### A7-2. `tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents` *(was B-3 in `0f94d4d622e`)*
- **Rust function & std source**: `alloc::vec::Vec::try_reserve_exact` (`alloc/src/vec/mod.rs:1578`)
- **Plain-English reading**: Whenever `Vec::try_reserve_exact` returns (`Ok(())` or `Err(TryReserveError)`), the vector's element list is unchanged (projection-only; does not assert allocation success).
- **Adoption record**: 7 Dec 2026 (`"yes to both"`), **character-identical** to `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:360-370`.
- **Exact Lean text** (`proofs/prover-rust/attempt-core/R2LGuardsRows.lean:65-68`):
```lean
def StdVecTryReserveExactContents : Prop :=
  ∀ (T A : Type) (v v' : alloc.vec.Vec T) (n : Usize)
    (r : core.result.Result Unit alloc.collections.TryReserveError),
    alloc.vec.Vec.try_reserve_exact A v n = ok (r, v') → v'.val = v.val
```

### A7-3. `hclone : Pin3Con.StdRangeCloneUsizeTotal` *(was B-4 in `0f94d4d622e`)*
- **Rust function & std source**: `<core::ops::Range<usize> as Clone>::clone` (`core/src/ops/range.rs:84`, derived `Clone` on `usize` fields)
- **Plain-English reading**: Cloning a `Range<usize>` always succeeds and returns the identical range.
- **Adoption record**: 7 Dec 2026 (`"yes to both"`), **character-identical** to `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:372-381`.
- **Exact Lean text** (`proofs/prover-rust/folded-sumcheck/surrounding-contracts/Pin3ConFieldTotal.lean:51-53`):
```lean
def StdRangeCloneUsizeTotal : Prop :=
  ∀ input : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize input = ok input
```

### A7-4. `hunwrap : StdResultUnwrapOrElseCircle` *(was B-5 in `0f94d4d622e`)*
- **Rust function & std source**: `core::result::Result::unwrap_or_else` (`core/src/result.rs:1613`) at `sampler::circle_sample`
- **Plain-English reading**: For the single type `Result<SecureCirclePoint, CirclePointError>` with `sampler::circle_sample`'s fallback closure, `Result::unwrap_or_else` returns `ok v` on `Ok(v)` and equals invoking that fallback closure on `Err(e)` (preserving any failure of the closure).
- **Adoption record**: 7 Dec 2026 (`"yes to both"`), **character-identical** to `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:383-400`.
- **Exact Lean text** (`proofs/prover-rust/stage-5-7/R2LS57Sampler.lean:33-43`):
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

### A7-5. `sortTotal : GlueSortUnstableU16Total` *(was B-6 in `0f94d4d622e`)*
- **Rust function & std source**: `core::slice::<impl [u16]>::sort_unstable` (`core/src/slice/mod.rs:3150`)
- **Plain-English reading**: Calling `<[u16]>::sort_unstable` on any `[u16]` slice always returns `ok s'` for some slice `s'` (`u16` has total `Ord`; totality companion to A-10).
- **Adoption record**: 7 Dec 2026 (`"yes to both"`), **character-identical** to `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:402-410`.
- **Exact Lean text** (`proofs/prover-rust/attempt-glue/R2LGlueActiveRowsList.lean:16-17`):
```lean
def GlueSortUnstableU16Total : Prop :=
  ∀ s : Slice U16, ∃ s', core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s'
```

### A7-9. `zZeroize : ZeroizingArray32ZeroizeRow` *(one-clause consequence of B-12 `ZeroizingArray32Row` adopted in `0f94d4d622e`)*
- **Rust function & crate source**: `<zeroize::Zeroizing<[u8; 32]> as zeroize::Zeroize>::zeroize` (`zeroize-1.8.1/src/lib.rs:702`)
- **Plain-English reading**: Calling `.zeroize()` on any `Zeroizing<[u8; 32]>` returns `ok z0` for some `z0`. It says only that the call returns; it does NOT claim memory is scrubbed or specify what `z0` contains.
- **Adoption record & derivation from the adopted text**:
  - On 7 Dec 2026 (`"yes to both"`), the owner adopted the strictly stronger two-clause structure `ZeroizingArray32Row` (`0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:480-503`, quoting `proofs/prover-rust/attempt-glue/R2LGlueStage13Exit.lean:41-57`).
  - `ZeroizingArray32ZeroizeRow` is literally its second field `zeroize_ok` (proved by `zeroizingArray32ZeroizeRow_of_adopted (zRow : ZeroizingArray32Row) : ZeroizingArray32ZeroizeRow := zRow.zeroize_ok`, `proofs/privacy/real-prover/release/Rel2Defs.lean:274-276`), while its dropped `new_ok` field is derived unconditionally from A7-10 (`row32`) and A7-12 (`hasref32`) in `zeroizingArray32Row_of_rows` (`proofs/privacy/real-prover/release/Rel2Defs.lean:280-287`).
- **Adopted 7 Dec 2026 Lean text** (`proofs/prover-rust/attempt-glue/R2LGlueStage13Exit.lean:33-49`):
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
- **One-clause consequence & derivation in the final theorem** (`proofs/privacy/real-prover/release/Rel2Defs.lean:266-287`):
```lean
def ZeroizingArray32ZeroizeRow : Prop :=
  ∀ z : zeroize.Zeroizing (Array U8 32#usize),
    ∃ z0, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok z0

/-- Direct projection showing `ZeroizingArray32ZeroizeRow` is a one-clause consequence of the
owner-adopted `ZeroizingArray32Row` (adopted 7 Dec 2026 in `lean-fix32/OWNER-APPROVAL-LIST.md`). -/
theorem zeroizingArray32ZeroizeRow_of_adopted (zRow : ZeroizingArray32Row) :
    ZeroizingArray32ZeroizeRow :=
  zRow.zeroize_ok

/-- Full `ZeroizingArray32Row` follows from `row32` (`new_eq`, `deref_eq`), `hasref32`,
and the single remaining clause `ZeroizingArray32ZeroizeRow`. -/
theorem zeroizingArray32Row_of_rows
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (zZeroize : ZeroizingArray32ZeroizeRow) :
    ZeroizingArray32Row where
  new_ok := fun a => ⟨wrap32 a, row32.new_eq a, row32.deref_eq a, hasref32 a⟩
  zeroize_ok := zZeroize
```

### A7-10. `row32 : Asm.ZeroizingArrayRow 32#usize wrap32` *(was B-13 in `0f94d4d622e`)*
- **Rust function & crate source**: `zeroize::Zeroizing::<[u8; 32]>::{new, deref, deref_mut, as_mut}` (`zeroize-1.8.1/src/lib.rs:630, 658, 670, 691`)
- **Plain-English reading**: `Zeroizing<[u8; 32]>` acts as a transparent, non-panicking wrapper `wrap32` for `new`, `deref`, `deref_mut`, and `as_mut::<[u8]>` (with slice writeback).
- **Adoption record**: 7 Dec 2026 (`"yes to both"`), **character-identical** to `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:505-521`.
- **Exact Lean text** (`proofs/privacy/real-prover/assembly/R2LAsmEntropy.lean:45-54`):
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

### A7-11. `row64 : Asm.ZeroizingArrayRow 64#usize wrap64` *(was B-14 in `0f94d4d622e`)*
- **Rust function & crate source**: `zeroize::Zeroizing::<[u8; 64]>::{new, deref, deref_mut, as_mut}` (`zeroize-1.8.1/src/lib.rs:630, 658, 670, 691`)
- **Plain-English reading**: Same transparent, non-panicking wrapper property `wrap64` for `Zeroizing<[u8; 64]>` (with slice writeback).
- **Adoption record**: 7 Dec 2026 (`"yes to both"`), **character-identical** to `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:523-526` (same `ZeroizingArrayRow` definition at `n := 64#usize` with witness `wrap64`).

### A7-12. `hasref32 : ZeroizingAsRef32Row wrap32` *(was B-15 in `0f94d4d622e`)*
- **Rust function & crate source**: `<zeroize::Zeroizing<[u8; 32]> as AsRef<[u8]>>::as_ref` (`zeroize-1.8.1/src/lib.rs:680`)
- **Plain-English reading**: Calling `AsRef::<[u8]>::as_ref` on `wrap32 a` (`Zeroizing::new(a)` for `[u8; 32]`) always succeeds and returns the 32-byte slice of `a`.
- **Adoption record**: 7 Dec 2026 (`"yes to both"`), **character-identical** to `0f94d4d622e:evidence/r2l-pin3-20261202/lean-fix32/OWNER-APPROVAL-LIST.md:528-541`.
- **Exact Lean text** (`proofs/prover-rust/stage-8-opening/R2LS8PrefixSetup.lean:36-42`):
```lean
def ZeroizingAsRef32Row (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)) :
    Prop :=
  ∀ a : Array U8 32#usize,
    zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (wrap32 a) = ok (Array.to_slice a)
```

---

## 4. Allocation-Success Assumptions (6 Rows = 4 Host-RAM + 2 Model Callbacks — Separate From Library Rows)

These six hypotheses are **allocation-success assumptions**, NOT Rust stdlib functional laws; the first four assume finite host/WASM linear-memory RAM for Rust `Vec` reservations, and the last two are the corresponding model-level allocation-success assumptions on each payment's `allocateWeights`/`allocateEvaluation` callbacks:

1. **`reserve72 : I2.StdVecTryReserveExactRows72Success`** (`alloc::vec::Vec::try_reserve_exact`, `alloc/src/vec/mod.rs:1578`, `< 1 KiB` for 72 `PoolV1PairCopyRowLinkV1` items on a 64-element `Vec`). **This is not a library row and was not put to the owner as one.** It is an allocation-success hypothesis: it says that one specific `try_reserve_exact` call, asking for 72 elements on a 64-element vector of `PoolV1PairCopyRowLinkV1`, returns `Ok`. It replaces the earlier `reserve72 : I2.StdVecReserveRows72Success`, which made the same claim about `Vec::reserve`; the prover pin step rewrote the Rust to call `try_reserve_exact`.
   - **Record note on the old row**: **Explicitly NOT adopted as a library row on 19 November 2026** (`docs/research/future-version/OWNER-DECISIONS-20261118.md` §16: *"NOT adopted by this answer: `StdVecReserveRows72Success` (an allocation-success claim, rejected by the privacy lead)"*).
   - **Exact Lean text** (`proofs/prover-rust/merkle-and-storage/lean/StdReserveSuccess10.lean:8-14`):
   ```lean
   def StdVecTryReserveExactRows72Success
       (tryReserve : Type → alloc.vec.Vec PoolV1PairCopyRowLinkV1 → Usize →
         Result (core.result.Result Unit alloc.collections.TryReserveError ×
           alloc.vec.Vec PoolV1PairCopyRowLinkV1) := @alloc.vec.Vec.try_reserve_exact _) : Prop :=
     ∀ v : alloc.vec.Vec PoolV1PairCopyRowLinkV1, v.val.length = 64 →
       ∃ out, tryReserve alloc.alloc.Global v 72#usize = ok (.Ok (), out)

   ```
2. **`hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements`** (`proofs/prover-rust/stage-5-7/R2LS57ModelDef.lean:53`; `alloc::vec::Vec::try_reserve_exact`, `alloc/src/vec/mod.rs:1578`): pure `Vec::try_reserve_exact` calls in Stages 5–6 succeed (max single `Vec`: 8 MiB).
3. **`halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess`** (`proofs/privacy/real-prover/publication-fixes/FixClosureDomainNew.lean:37-51`; `alloc::vec::Vec::try_reserve_exact`, `alloc/src/vec/mod.rs:1578`): 4 pure `Vec::try_reserve_exact` calls for Stage 4 salts and `EncodingDomain` succeed (max single `Vec`: 8 MiB).
4. **`havail8 : NativeAllocationSuccess Stage8AllocationRequirements`** (`proofs/prover-rust/stage-8-prelude/R2LX8Settled.lean:40-48`; `alloc::vec::Vec::try_reserve_exact`, `alloc/src/vec/mod.rs:1578`): pure `Vec::try_reserve_exact` calls in Stage 8 (`Weights.materialize`, `EncodingDomain.evaluate`, `derive_private_salts`) succeed (max single `Vec`: 16 MiB, `< 0.8%` of 32-bit `isize::MAX`).
5. **`weights_total`** (`∀ r ∈ U, ∀ material key, r.allocateWeights material key = true`, `Rel2RelBrowser.lean:107`): model-level allocation-success assumption that the `allocateWeights` callback succeeds (discharged in `Rel2Exhibit` by `allSlotsSatEffects`).
6. **`evaluation_total`** (`∀ r ∈ U, ∀ query, r.allocateEvaluation query = true`, `Rel2RelBrowser.lean:108`): model-level allocation-success assumption that the `allocateEvaluation` callback succeeds (discharged in `Rel2Exhibit` by `allSlotsSatEffects`).

---

## 5. External / Theorem-Boundary Model Assumptions (2) & Allowlisted Externals (45)

Not binders of `PTOP.R2L.Rel2.privacy_browser_page_release` itself, but required to interpret the theorem as a claim about the target browser page (the former 3rd assumption — non-throwing JS `demoProgress` callback — is **gone**: the progress callback was removed in the Rust wallet, and the page JS in this tree has the time-based progress bar and the fixed-record nonce file). The page that has run on devnet since 7 December 2026 is built from this tree's wallet and page sources (cutover record: `docs/pq-notes/PQ-PIN-RECORD-DRAFT.md` section 4.6, page wasm sha256 `c969b643102ea2e1b61c8c36af21799ea2536f34bf306ad593a3a4310ce2c5f3`). The theorem is about the Lean translation of the wallet function, not about the page's JavaScript or the wasm bytes; it applies to the deployed page only through the translation recipe and the release rebuild, and it is closed pending the release rebuild. The note-encryption change of the same cutover (`crates/aspis-pq-notes`) is outside this theorem, which covers the proof transcript; see `docs/pq-notes/PQ-PIN-RECORD-DRAFT.md`.

1. **Random-Oracle Model for Host SHA-256 (`prover::HostSha256` vs `oracleWrapDDigest`)**:
   - The theorem is proved directly over the unmodified emitted parameterized wallet function `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` (`proofs/extracted/page-wrapper/WrapD/Funs.lean:160-262`) instantiated at the oracle digest provider `oracleWrapDDigest` (definitionally `Asm.oracleDigest`) and campaign entropy `Asm.callEntropy`.
   - The shipped page calls the emitted one-line entry `WrapD.spend.browser_prover.prove_payment_for_publication`, which differs ONLY by passing `prover::HostSha256` and `OsEntropy {}`:
   - **Emitted one-line caller** (`proofs/extracted/page-wrapper/WrapD/Funs.lean:266-282`):
   ```lean
   def spend.browser_prover.prove_payment_for_publication
     {S : Type _} (aspis_proverstate_only_hidingStateOnlyMaskNonceStoreInst :
     aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
     (payment :
     aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
     (compiled :
     aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
     (store : S) (keys : Array (Array Std.U8 32#usize) 8#usize) :
     Result ((core.result.Result
       aspis_r1_cost_probe.RealR1_client.publication.Publication
       aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S)
     := do
     spend.browser_prover.prove_payment_for_publication_with_digest
       aspis_prover.state_only_entropy.OsEntropy.Insts.Aspis_proverState_only_entropyEntropySource
       aspis_r1_cost_probe.prover.HostSha256.Insts.Aspis_coreDigestDigest32
       aspis_proverstate_only_hidingStateOnlyMaskNonceStoreInst payment compiled
       store () () keys
   ```
   - **Verified identity (`PTOP.R2L.WrapDCore.thin_hostSha256_caller_eq`)** (`proofs/privacy/real-prover/page-object/WrapDCore.lean:155-164`):
   ```lean
   theorem thin_hostSha256_caller_eq {S : Type}
       (st : WrapD.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
       (payment : WrapD.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
       (compiled : WrapD.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
       (store : S) (keys : Array (Array Std.U8 32#usize) 8#usize) :
       WrapD.spend.browser_prover.prove_payment_for_publication st payment compiled store keys =
       WrapD.spend.browser_prover.prove_payment_for_publication_with_digest
         WrapD.aspis_prover.state_only_entropy.OsEntropy.Insts.Aspis_proverState_only_entropyEntropySource
         WrapD.aspis_r1_cost_probe.prover.HostSha256.Insts.Aspis_coreDigestDigest32
         st payment compiled store () () keys := rfl
   ```
2. **The page's nonce file behaves as `pageNonceFileStore` (or `inMemoryPairKeyStore` when OPFS is absent)**:
   - External assumption that the shipped browser page's OPFS nonce file (`nonces.bin`, `K = 65,536` records of `80` bytes, `demo-solflare-browser/web/rpc_bridge.js`, called from `demo-solflare-browser/src/rpc_bridge.rs`; line numbers of the earlier page commit `2e72c4532a4` are not repeated here) behaves as `PTOP.R2L.Rel2.pageNonceFileStore` (`Rel2NonceFile.lean`, unconditionally satisfying `WalletStoreContractLive` via `pageNonceFileStore_contractLive`), with a secret-independent device write/flush schedule `writeFlushOk`.
   - In browsers where OPFS is absent (`typeof navigator.storage?.getDirectory !== 'function'`), the page uses `in-memory-fallback` (`rpc_bridge.js:21,35,66`), modelled by `inMemoryPairKeyStore` (`privacy_browser_page_release_inMemoryStore`, `inMemoryPairKeyStore_contractLive`).
   - Until Safari and Firefox are tested for pre-allocation quota charging, storage exhaustion on those browsers is an additional device-dependent (not note-dependent) failure source (see `SCOPE-PAGE-PRIVACY.md` §2).
3. **45 allowlisted Aeneas external opaque constants (down from 51; all 6 atomic constants gone)**:
   - Every `Rel2` privacy headline uses ONLY the 3 standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus **45** `ProverAspis` allowlisted external constants (`AXIOMS.json`: `ok=True`, `27/27`, `violations=[]`).
   - **6 constants removed** (all 6 `WrapAspis` `core.sync.atomic.*` constants): `core.sync.atomic.Atomic`, `core.sync.atomic.private.Align4`, `core.sync.atomic.AtomicU32Align4U32.new`, `core.sync.atomic.AtomicU32Align4U32.load`, `core.sync.atomic.AtomicU32Align4U32.store`, `core.sync.atomic.AtomicU32Align4U32.fetch_add`.
   - Neither `aspis_prover.host_hashv` nor `OsEntropy::fill` appears in any `Rel2` headline (they appear only in the 1-line emitted caller `WrapD.spend.browser_prover.prove_payment_for_publication`). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero new axioms.

---

## 6. Extra Stdlib Fields Used ONLY by the Exhibit (`Rel2Exhibit.lean`, 3 Fields)

To discharge `returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled` on `[allSlotsSatRealWithdrawal, allSlotsSatRealTransfer]`, `PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release` takes `std : PTOP.R2L.W32i.StdRowsNoPlatform` (`proofs/privacy/real-prover/platform-free/W32iStdRowsNoPlatform.lean:21-63`), bundling 2 rows already in `privacy_browser_page_release` (`optBranch`, and `arrayMap` proved from `harrayMap`) together with **3 extra stdlib fields**; the earlier `optEqU32`, `rangeIncl` and `rangeUsize` fields are gone after the pin step. **All 3 extra fields are Class (A) — adopted verbatim in `StdRows3` by the owner on 2 December 2026** (`PENDING-RESUME-NOTES.txt:2935-2936`, owner `"yes"` to the 6 rows of `StdRows3`; `1534c2425e3:evidence/r2l-20261130/lean/R2LInhab3Rows.lean:48-68,77-83`):

| # | Field in `StdRowsNoPlatform` | Rust Function & Std Source | Plain-English Reading | Comparison vs Adopted `1534c2425e3:R2LInhab3Rows.lean` | Class |
|---:|---|---|---|---|---|
| E-1 | `iterAll` (`proofs/privacy/real-prover/platform-free/W32iStdRowsNoPlatform.lean:30-34`) | `core::iter::Iterator::all` on `core::slice::Iter<T>` (`core/src/iter/traits/iterator.rs:2840`) | If pure predicate `f` returns `true` on every element of slice `s`, `s.iter().all(f)` succeeds and returns `true`. | **Character-identical** to `StdRows3.iterAll` (`R2LInhab3Rows.lean:48-50,77`). | **Class (A)** |
| E-2 | `iterAny` (`proofs/privacy/real-prover/platform-free/W32iStdRowsNoPlatform.lean:35-39`) | `core::iter::Iterator::any` on `core::slice::Iter<T>` (`core/src/iter/traits/iterator.rs:2897`) | If pure predicate `f` returns `false` on every element of slice `s`, `s.iter().any(f)` succeeds and returns `false`. | **Character-identical** to `StdRows3.iterAny` (`R2LInhab3Rows.lean:51-53,78`). | **Class (A)** |
| E-3 | *(`rangeUsize`: no longer in `StdRowsNoPlatform` after the pin step)* | | | | |
| E-4 | `chunks16` (`proofs/privacy/real-prover/platform-free/W32iStdRowsNoPlatform.lean:53-63`) | `core::slice::<impl [M31]>::chunks` (`core/src/slice/mod.rs:1156`) and `Chunks::next` | Calling `s.chunks(8)` on a 16-element `[M31]` slice yields `s[0..8]`, then `s[8..16]`, then `None`, without panicking. | **Character-identical** to `StdRows3.chunks16` (`R2LInhab3Rows.lean:62-68,81-83`). | **Class (A)** |

---

## 7. Store/Per-Payment Discharged Conditions (5) & Campaign Budget (1)

Listed for completeness so all **34** explicit hypotheses of `PTOP.R2L.Rel2.privacy_browser_page_release` are accounted for (`14 + 8 + 0 + 6 + 5 + 1 = 34`):
- **5 store & per-payment conditions**: `wc` (discharged unconditionally for `pageNonceFileStore` in `privacy_browser_page_release_nonceFile` and for `inMemoryPairKeyStore` in `privacy_browser_page_release_inMemoryStore`), plus `h0`, `hdistinct`, `returned`, `hA` (all 5 — together with the 2 model allocation callbacks `weights_total`, `evaluation_total` in §4 — are jointly discharged on `[allSlotsSatRealWithdrawal, allSlotsSatRealTransfer]` + `pageNonceFileStore` in `PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release`, `proofs/privacy/real-prover/release/Rel2Exhibit.lean:323-481`).
- **1 adversary budget definition**: `hclass' : CBoundedPost C' q k n p`.


---

## 8. No Longer Assumed After the Prover Pin Step

The prover pin step rewrote small pieces of the prover Rust so that nine library rows are no longer used. Each row below was a binder of `PTOP.R2L.Rel2.privacy_browser_page_release` before the step and is not a binder now. The owner's adoption of each row stays on record as written above (the adoption date is repeated here); nothing was adopted or withdrawn by this change. The row text can be read in the earlier version of this file in git. The source for each line is `docs/privacy/PREMISES-TO-DROP.tsv`; the before/after statement is in `docs/privacy/real-prover/CHANGES-PIN-STEP.md`.

| Row (earlier number) | Class and adoption | Rust rewrite that removed the need |
|---|---|---|
| `contents : I2.StdVecReserveContents` (A-2) | A, 19 Nov 2026 | Covered by the polymorphic `tryReserveContents`, which still binds (A7-2); its statement did not change. |
| `hopt32 : I1.StdOptionEqU32` (A-5) | A, 19 and 23 Nov 2026 | Plain `match` on the `Option<u32>` in both merged C1 compiler entries. |
| `andT : I1.StdFeeAndThenTransfer22` (A-6) | A, 1 Dec 2026 | Plain `match` on `U32.checked_add` in `compile_pool_v1_pair_forest_private_transfer_merged_c1_v1`. |
| `andW : I1.StdFeeAndThenWithdrawal22` (A-7) | A, 1 Dec 2026 | Plain `match` on `U32.checked_add` in `compile_pool_v1_pair_forest_withdrawal_merged_c1_v1`. |
| `has_slice : StdVecAsSliceRow` (A-14) | A, 16 Nov 2026 | Vec-to-slice coercion (`Vec.deref`, modelled in `Aeneas.Std`) at the four `host_semantic.rs` sites. |
| `rangeRow : I2.StdRangeInclusiveContains` (A7-1) | A7, 7 Dec 2026 | Plain `usize` `<=` comparisons in `pair_forest_copy_builder.{node_kind,zero_kind}`. |
| `tfRow : StdTryFromVecQM31Row` (A7-6) | A7, 7 Dec 2026 | Length check plus `core::array::from_fn` (modelled in `Aeneas.Std`) in `prover.prove_masked_with_attempt`. |
| `optEq : StdOptionEqQM31Total` (A7-7) | A7, 7 Dec 2026 | Plain `match` on `Option<QM31>` plus `QM31.eq` in `host_semantic.build_with_helper_mode`. |
| `hopt_as_ref : OptionAsRefCommitmentRow` (A7-8) | A7, 7 Dec 2026 | Plain `match` on the `Option` in `prover.publish_compact`. |

Two related changes:

- `reserve72` stays a binder with a different type. The old `I2.StdVecReserveRows72Success` is replaced by `I2.StdVecTryReserveExactRows72Success` (section 4), because the Rust now reserves with `try_reserve_exact`. It is an allocation-success hypothesis, not a library row.
- `harrayMap` stays (A-1): it is still needed at 11 shared sites. The host-only use in `pair_forest_copy_builder.digest` became an explicit `[M31; 8]` literal, which removed the row `I2.StdArrayMapIdentityM31` from the compiler theorem `compileReturn32_to_walletHonest20`. The exhibit bundle `StdRowsNoPlatform` no longer has the field `rangeUsize` (section 6).

Status: these statements are closed pending the release rebuild; the compiled objects for them are focused results on the build host, not a coherent release replay.
