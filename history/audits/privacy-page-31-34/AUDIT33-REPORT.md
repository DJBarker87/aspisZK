Findings: 0 HIGH, 2 MEDIUM, 4 LOW | Status: REDUCED — ASSUMED, not proved: 19 Class (A) adopted stdlib rows (+ 4 exhibit-only Class (A) fields), 15 Class (B) stdlib/`zeroize`/atomic rows awaiting owner approval (all 15 verified TRUE of `nightly-2026-09-17` / `zeroize 1.8.1`), 4 finite-RAM allocation-success rows (including `reserve72`, explicitly NOT adopted on 19 Nov), 51 allowlisted Aeneas externals (`45` `ProverAspis` + `6` `WrapAspis`, 0 `Prop` axioms), ROM (`HostSha256IsRandomOracle H`), JS OPFS store behaving as `jsOpfsJournalStore` with secret-independent reservation failures (shared-quota caveat), and non-throwing JS `demoProgress`.

# Audit 33 — Short Hostile Check of `gm-fix32` Deltas (`PTOP.R2L.Fix32.*`)

Targets audited at `archive wip/privacy/pv-fix32` commit `b3743d19cef` (Rust pin `141b8f6681f`, wallet pin `280434a9ef7`, page JS `archive/codex/demo-sol-solflare-20261203`, pinned toolchain `nightly-2026-09-17`, `zeroize 1.8.1`): the five deltas of `evidence/r2l-pin3-20261202/lean-fix32/`. **All Audit 32 HIGH/MEDIUM Lean-proof defects are genuinely repaired** (0 HIGH findings). Two MEDIUM documentation/approval-list defects must be fixed before presenting `OWNER-APPROVAL-LIST.md` to the owner.

---

## Findings (Most Serious First)

- **[MEDIUM-1] `OWNER-APPROVAL-LIST.md:306-327` (B-1 `AtomicCounterRelaxedRow`) pastes a fabricated/stale `∀ a` `structure` instead of the actual `∃ a` `def` in `Fix32WrapEquiv.lean:43-68`** (Delta 1 & Delta 4):
  - `Fix32WrapEquiv.lean:43-68` actually defines `def AtomicCounterRelaxedRowOver (A : Type) (init : Result A) (load ...) (store ...) (fetch_add ...) : Prop := ∃ a : A, init = ok a ∧ (∃ v, load a Ordering.Relaxed = ok v) ∧ store a 0#u32 Ordering.Relaxed = ok () ∧ (∃ v, fetch_add a 1#u32 Ordering.Relaxed = ok v)` (existential `∃ a` for the single handle `PROGRESS_HASH_CALLS`).
  - `OWNER-APPROVAL-LIST.md:306-327` cites wrong lines `:45-59` and pastes a non-existent `structure AtomicCounterRelaxedRowOver` with `∀ a` over all `AtomicU32` handles, missing `A : Type`, and reordered arguments `(storeFn, fetchAddFn, loadFn)`. All other 26 quoted Lean blocks in `OWNER-APPROVAL-LIST.md` matched their source files character-for-character.
  - **Compiled witness**: `Audit33.ownerList_atomic_shape_strictly_stronger` (`docs/research/future-version/refine/audit33/Audit33Check.lean:39-50`, 3 std axioms) proves the two shapes are **not equivalent**: on carrier `Bool` (`init = ok true`, panicking on invalid handle `false` and on Rust's 4 invalid orderings), the actual `Fix32WrapEquiv.AtomicCounterRelaxedRowOver` holds while the `∀ a` structure pasted into `OWNER-APPROVAL-LIST.md:308-320` is false.
  - **Fix**: replace `OWNER-APPROVAL-LIST.md:306-327` with the verbatim `Fix32WrapEquiv.lean:43-68` text (and fix `:45-59` → `:43-68` at `SCOPE-PAGE-PRIVACY.md:117`) before owner sign-off.

- **[MEDIUM-2] Misleading / imprecise plain-English readings in `OWNER-APPROVAL-LIST.md` (especially B-12 `zRow`, B-8 `tfRow`, B-5 `hunwrap`, B-2 `rangeRow`, B-10 `optEq`, A-16..A-18 `mt1..mt3`)** (Delta 4):
  - **B-12 (`zRow : ZeroizingArray32Row`, `:466`)**: reads *"and wiping via `.zeroize()` never panic or allocate and preserve the bytes until wiped"*. Misleading to a non-Lean reader: `R2LGlueStage13Exit.lean:54-57` asserts ONLY `∀ z, ∃ z0, zeroize z = ok z0` (returns without panicking; says nothing about memory wiping or `z0` being zero).
  - **B-8 (`tfRow : StdTryFromVecQM31Row`, `:415`)**: quantifies `∀ (n : Usize)` and omits the stack-fit caveat (`alloc/src/vec/mod.rs:4663` returns `[QM31; N]` by value on the stack via `ptr::read`; true in Aeneas's no-stack-overflow model).
  - **B-5 (`hunwrap : StdResultUnwrapOrElseCircle`, `:369`)**: reads as a generic `Result::unwrap_or_else` law, whereas `R2LS57Sampler.lean:33-43` is specialized to `Result<SecureCirclePoint, CirclePointError>` with `sampler::circle_sample`'s fallback closure (and preserves closure failure on `Err`).
  - **B-2 (`rangeRow`, `:331`)**: should state *fresh (un-iterated)* `(lo..=hi)` (an exhausted `RangeInclusive` returns `false`, whereas `RangeInclusive.new lo hi` is fresh).
  - **B-10 (`optEq`, `:440`)**: omits that `OWNER-DECISIONS-20261118.md` §30 already adopted `StdOptionEqQM31` in projection form (so B-10 is specifically the totality upgrade).
  - **A-16..A-18 (`mt1..mt3`, `:252,263,275`)**: read *"plus a default value"*, whereas Lean (`R2LGlueApplyTotal.lean:25-38`) asserts only `∃ s, take default v = ok (v, s)` (strictly weaker).
  - Corrected plain-English readings for all 15 Class (B) rows are given in the Verified Approval List below.

- **[LOW-1] Factual/citation slips in `lean-fix32/SCOPE-PAGE-PRIVACY.md` against Lean, Rust, and JS** (Delta 5):
  - `:26` cites non-existent `PTOP.R2L.Fix32.wrap_public_of_eq_publicOf32 (Fix32WrapEquiv.lean)` — actual theorem is `PTOP.R2L.FixWrap.wrap_public_of_eq_publicOf32` (`FixWrapEquiv.lean`).
  - `:117` cites `Fix32WrapEquiv.lean:45-59` instead of `:43-68` (`AtomicCounterRelaxedRow` is `:62-68`).
  - `:38-41` names the Rust function at `state_only_entropy.rs:390-405` `get_secrets` with `root`/`salt_seed` halves — in Rust (`:384-405`) it is `StateOnlyAttemptSecrets::generate_for_mask_nonce_with_entropy` with `field_mask_entropy`/`leaf_salt_seed` halves.
  - `:151` writes `POST /submit` instead of `POST /submit/async` (`flow-worker.js:116`); §3 also omits the demo test-harness `POST flow-receipt` (`flow-worker.js:137`), which posts `{run, role, step, outcome, journal}` (including `{error, adapter_error}` on proving failure) to the page origin even when `POST /submit/async` is not called.
  - `:202` says superseded theorems *"are superseded by `PTOP.R2L.Fix32.*` and removed from `HEADLINES`"* — `evidence/r2l-pin3-20261202/w32/HEADLINES.tsv` was NOT edited (`FIX32-RESULT.md:241`), so the 22 legacy rows still sit there pending lead cleanup.

- **[LOW-2] `fix32Exhibit_midRetry_reached_by_allowed_campaign` (`Fix32RelExhibit.lean:109-174`) is a schedule/`maskObs`-level reachability witness on an abstract `(allowedB, req)` and assumed `rawObs`** (Delta 2):
  - It genuinely closes Audit 32 MEDIUM-2's masking bug: on an explicit 4-call campaign (`CBounded C 0 0 4 0`) with `allowedB req = true`, Call 0 has `sC0 = 2`, so `truncateReply 2 (some (w0, 1)) = some (w0, 1)` (NOT truncated by the store) while `maskObs` truncates Call 0 to `none` strictly via `fix32ExhibitRngCap 0 = 1`, followed by Call 1 (randomness-dead), Call 2 (live despite `fix32ExhibitAvail 2 0 1 = false`), and Call 3 (store-dead + sticky stop `u4 = (3, true)`).
  - Caveat: it takes `rawObs` with `.reply (some (w0, 1))` as an input rather than constructing a concrete `PostCampaign C'` and `Draw d` where `pexecution` refuses attempt 0 and succeeds on attempt 1.

- **[LOW-3] Legacy module `Fix32WrapTheorem.lean` remains in `PTOP.R2L.Fix32.*` (outside the 17 release headlines)** (Delta 1):
  - `Fix32WrapTheorem.privacy_browser_page_final` (`:305`) retains old global-`ioOk` `WalletStoreContract`, full-`Fin 16` `callLive`, un-eliminated array-map binders, and rounded bound `((q+k+n+p)/2^100)`. It is correctly excluded from `FIX32-RESULT.md` §5.1's 17 release headlines, though §4.2 (`:223`) loosely calls its 3 theorems "headlines".

- **[LOW-4] `Fix32Manifest.json` omitted `optionTryBranchSome_iff_stdOptionTryBranch` from `audit.declarations` (audited clean here: 3 std axioms); Audit 32 HIGH-2 release-tree prerequisites remain open (disclosed in `SCOPE-PAGE-PRIVACY.md` §4)** (Deltas 3, 4, 5).

---

## Delta-by-Delta Verification Summary

1. **Delta 1 (`AtomicCounterRelaxedRow` & Refuted-Hypothesis Closure)**:
   - **Call sites (`WrapAspis/Funs.lean` vs `280434a9ef7:crates/aspis-wallet/src/spend.rs`)**: Checked all 406 lines of `WrapAspis/Funs.lean`. Exact and only atomic operations: `PROGRESS_HASH_CALLS := AtomicU32Align4U32.new 0#u32` (`Funs.lean:90-95`, `spend.rs:879`), `fetch_add a 1#u32 Ordering.Relaxed` (`Funs.lean:138-141`, `spend.rs:888`), `store a 0#u32 Ordering.Relaxed` (`Funs.lean:186-188`, `spend.rs:908`), `load a Ordering.Relaxed` (`Funs.lean:300-303`, `spend.rs:960`). No other atomic call, ordering, or argument exists.
   - **Truth at `nightly-2026-09-17` & wrapping `fetch_add`**: Verified directly in pinned `library/core/src/sync/atomic.rs:3541-3548,4299-4326,4350-4361`: `load(Relaxed)`, `store(0, Relaxed)`, and `fetch_add(1, Relaxed)` never panic or allocate; `fetch_add` wraps on overflow. Neither `AtomicCounterRelaxedRow` (which asserts only `∃ v, ... = ok v`) nor `Fix32WrapEquiv.progressDigest_digest_eq_hostSha256` (`:162-170`, which uses total `U32.wrapping_add i 1#u32`, `u32_mod_2048_ok`, and `hSink : ∀ kind value, sink.notify notify kind value = ok ()`) assumes non-wrapping. Compiled witness `Audit33.atomicCounterRelaxedRow_wrapping_overflow_ok` (`Audit33Check.lean:55-59`) confirms compatibility at `u32::MAX`.
   - **Consistency model (`atomicCounterRelaxedRow_rustModel`, `Fix32WrapEquiv.lean:90-92`)**: Instantiates ONLY the parameterised predicate `AtomicCounterRelaxedRowOver` on dummy `(Unit, ok (), rustAtomicLoad, rustAtomicStore, rustAtomicFetchAdd)` — it does **not** (and cannot) prove `AtomicCounterRelaxedRow` for the opaque Aeneas axioms. Plainly: this proves **relative consistency (satisfiability of the predicate shape)** compatible with Rust's exact panic matrix (contrasted with `atomicCounterRowOver_false_on_rustModel`), and because no other equations constrain the 6 `WrapAspis` atomic axioms, any model of the remaining axioms extends to satisfy `AtomicCounterRelaxedRow`.
   - **Refuted-hypothesis scan across `PTOP.R2L.Fix32.*`**: **0** theorems in `PTOP.R2L.Fix32.*` take `AtomicCounterRow`, `LedgerE2Clauses`, `hresInj`, `hres_agree`, `KeysProduct55`, or `PlatformWord64` as `numBits = 64` (note: `I1.PlatformWord64` in `Fix32Live*`/`Fix32WrapTheorem` is `abbrev PlatformWord64 := PlatformWord := numBits = 32 ∨ numBits = 64`, `Scan.lean:6`, `PlatformWord.lean:18-23`, and all `Fix32Rel*` headlines have 0 platform hypotheses).

2. **Delta 2 (`havBelow` Slot 0, Conditioning & Reachability)**:
   - **Text**: `havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0` (`Fix32RelBrowser.lean:188`, `Fix32LiveCampaign.lean:88`, `Fix32LivePerCall.lean:180`, `Fix32LiveNoTerm.lean:277`).
   - **Conditioning soundness**: Confirmed in Rust (`141b8f6681f:crates/aspis-prover/src/state_only_entropy.rs:384-405`, `generate_for_mask_nonce_with_entropy`): if `mask_nonce != [0; 32]`, iteration 0 fills 64 bytes and returns immediately when `field_mask_entropy != [0; 32] && leaf_salt_seed != [0; 32]`; draws `1..15` are unread. Confirmed in Lean (`Fix31LiveNoTerm.lean:166-190`, `Fix32LiveNoTerm.lean:46-192,268`, `Fix32LivePerCall.lean:59-109`): `attemptCode21` depends on `available` solely through `getSecrets`, which ignores slots `1..15` on `BatchNonZeroTape0`.
   - **`40 * n / 2^256` accounting**: `n` calls × `8` attempts = `8n` attempts, each consuming one 512-bit draw 0 (two 256-bit halves) + one 256-bit `mask_nonce`. `¬ NonZeroTape0Aux` has mass `≤ 8n · (2/2^256) = 16n/2^256` (`Fix31LiveCampaign.randAuxLaw_not_nonZeroTape0Aux_le`), charged twice across the real/ideal triangle hop (`32n/2^256`), plus `insert zeroState (seen s0)` adds 1 to `L`, contributing `8n/2^256` → `40n/2^256` (`Fix32RelRust.lean:565-597`). Sound (conservative by 2× on `16n/2^256`).
   - **Reachability**: See LOW-2 above.

3. **Delta 3 (`Fix32RowDerivations` & `arrayMapProver`)**:
   - **Exact old types proved**: All 4 old array-map hypotheses (`Pin3Con.StdArrayMapTotal`, `I3.StdArrayMapPointwise19`, `PTOP.R2L.Facts.ArrayMapQueryWords8`, `I2.StdArrayMapIdentityM31`) plus `PTOP.R2L.Inhab2.StdArrayMapPure` are genuinely proved in `Fix32RowDerivations.lean:101-185` with zero restated assumptions (4 axioms: 3 std + `core.array.Array.map`).
   - **Adopted text match**: `I3ArrayMapLawS7.lean:20-25` has zero diff since `451375d7133` and is character-identical to `451375d7133:evidence/v2carry-20261127/OWNER-ROWS-S7.md:29-33` (adopted 1 Dec 2026, `"ys to tesxtsz"`, `PENDING-RESUME-NOTES.txt:2370`).
   - **Totality & failing closures**: `arrayMapProver` equates `Array.map` (projected to `.val`) with left-to-right monadic `mapListProver`. If the closure fails (`fail .panic`/`div`/`vis`), `mapListProver` short-circuits and propagates that exact failure (no false totality on failing closures); if the closure succeeds on every element, `Array.map` succeeds. All derived total rows (`StdArrayMapTotal` under `_tot`, `StdArrayMapPure` under pure total `f`, `ArrayMapQueryWords8` on proven-total `w & 0x3ffff`) hold for their call-site closures (`StdArrayMapPointwise19` and `StdArrayMapIdentityM31` are projection-only).

---

## Verified Owner Approval List (`PTOP.R2L.Fix32.privacy_browser_page_release`)

Recounted directly from `Fix32RelBrowser.lean:118-203`: **36** type/data parameters + **54** explicit propositional hypotheses (`19` Class A + `15` Class B + `4` allocation + `15` exhibit-discharged + `1` budget `hclass'`) + **0** `PlatformWord64`.

### Class (A) — Adopted Earlier: **19 rows** (+ **4** exhibit-only `StdRowsNoPlatform` fields)
All 19 verified directly against their cited commits/records:
- **1 Dec 2026 (`"ys to tesxtsz"`, `PENDING-RESUME-NOTES.txt:2370`; `451375d7133:OWNER-ROWS-S7.md`, character-identical)** — 5 rows: `harrayMap` (`arrayMapProver`), `andT` (`StdFeeAndThenTransfer22`), `andW` (`StdFeeAndThenWithdrawal22`), `hrange` (`rangeUsizeProver`), `hpair` (`pairUsizeEqProver`).
- **2 Dec 2026 (`"yes"` to 6 rows of `StdRows3`, `PENDING-RESUME-NOTES.txt:2935-2936`; `1534c2425e3:R2LInhab3Rows.lean:48-68,77-83`)** — 1 row in main theorem + 4 exhibit-only fields: `optBranch` (`OptionTryBranchSome`, alpha-equivalent to `StdOptionTryBranch`; `Iff.rfl` proof IS in tree at `Fix32RowDerivations.lean:188-190`, verified by `Audit33.optBranch_defeq`); plus exhibit-only `iterAll`, `iterAny`, `rangeUsize`, `chunks16` (all 4 character-identical to `StdRows3`).
- **19 & 23 Nov 2026 (`OWNER-DECISIONS-20261118.md` §14, §15, §16, §23)** — 4 rows: `contents` (§16, projection-only), `hopt32` (§14+§23), `hopt64` (§14+§23), `revBits` (16 Nov + §15).
- **16 Nov 2026 (`f068a607d04`, `1f947df4ac9:adopted-client-new-rows.md`)** — 9 rows: `hco` (total), `htz` (total), `sortAdopted` (projection-only), `dedupAdopted` (projection), `dedupTotal` (`; total.`), `has_slice` (total), `mt1`, `mt2`, `mt3` (`mem::take` + `Vec::default`, total; Lean `∃ s` is strictly weaker than `s = default`).

### Class (B) — Awaiting Owner Approval Now: **15 rows** (All 15 Verified TRUE of `nightly-2026-09-17` / `zeroize 1.8.1`)
| # | Binder & Type | Final Verified Plain-English Reading (Exact Match to Lean Text) |
|---:|---|---|
| B-1 | `hAtom : AtomicCounterRelaxedRow` (`Fix32WrapEquiv.lean:43-68`) | The static counter `PROGRESS_HASH_CALLS` (`AtomicU32::new(0)`) evaluates to a handle `a` on which `load(Relaxed)` returns some `u32`, `store(0, Relaxed)` returns `()`, and `fetch_add(1, Relaxed)` returns some `u32` (no panic, no allocation, no claim on any non-`Relaxed` ordering or on non-wrapping values). *(Fix `OWNER-APPROVAL-LIST.md:306-327` to paste `:43-68` verbatim.)* |
| B-2 | `rangeRow : I2.StdRangeInclusiveContains` (`StdRangeRow.lean:7-13`) | Calling `.contains(&x)` on a fresh (un-iterated) `RangeInclusive::new(lo, hi)` over `usize` always succeeds and returns `lo <= x && x <= hi`. *(Totality confirmation over §16 prose.)* |
| B-3 | `tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents` (`R2LGuardsRows.lean:69-72`) | Whenever `Vec::try_reserve_exact` returns (`Ok(())` or `Err(TryReserveError)`), the vector's element list is unchanged (projection-only; does not assert allocation success). |
| B-4 | `hclone : Pin3Con.StdRangeCloneUsizeTotal` (`Pin3ConFieldTotal.lean:51-53`) | Cloning a `Range<usize>` always succeeds and returns the identical range. *(Totality upgrade of §16 `StdRangeCloneUsize19`.)* |
| B-5 | `hunwrap : StdResultUnwrapOrElseCircle` (`R2LS57Sampler.lean:33-43`) | On `Result<SecureCirclePoint, CirclePointError>` with `sampler::circle_sample`'s fallback closure, `Result::unwrap_or_else` returns `ok v` on `Ok(v)` and equals invoking that fallback closure on `Err(e)` (preserving any failure of the closure). |
| B-6 | `sortTotal : GlueSortUnstableU16Total` (`R2LGlueActiveRowsList.lean:16-17`) | Calling `<[u16]>::sort_unstable` on any `[u16]` slice always succeeds without panicking or allocating (`u16` has total `Ord`). *(Totality companion to A-10.)* |
| B-7 | `intoIter : StdVecIntoIterU16` (`R2LGlueActiveRowMasks.lean:26-34`) | Converting any `Vec<u16>` via `.into_iter()` and stepping `.next()` always succeeds without panicking or allocating and yields the vector's elements in order until `None`. |
| B-8 | `tfRow : StdTryFromVecQM31Row` (`R2LGlueStage13Exit.lean:33-37`) | Converting a `Vec<QM31>` of length `n` into `[QM31; n]` via `TryFrom::try_from` returns `Ok(a)` without heap allocation or panic (assuming the stack fits `[QM31; n]`), and whenever `Ok(a)` is returned `a` has the exact same elements as the vector. |
| B-9 | `htry_arr : StdTryFromSliceArrayRow` (`R2LGlueC1Write.lean:96-98`) | Whenever converting `&[T]` to `&[T; n]` via `TryFrom::try_from` returns `Ok(a)`, the array has the exact same elements as the slice (projection-only). |
| B-10 | `optEq : StdOptionEqQM31Total` (`R2LS57Stage6Cols.lean:40-47`) | Comparing two `Option<QM31>` values with `==` always succeeds without panicking or allocating and returns `true` iff they are structurally equal. *(Totality upgrade of §30 `StdOptionEqQM31`.)* |
| B-11 | `hopt_as_ref : OptionAsRefCommitmentRow` (`R2LS8PublishCompact.lean:25-27`) | Calling `Option::as_ref` on `Some(c)` for a `Commitment` always succeeds and returns `Some(&c)`. |
| B-12 | `zRow : ZeroizingArray32Row` (`R2LGlueStage13Exit.lean:41-57`) | For any `[u8; 32]`, `Zeroizing::new` succeeds and returns a wrapper whose `Deref` and `AsRef<[u8]>` succeed returning the same bytes; calling `.zeroize()` on any `Zeroizing<[u8; 32]>` returns `ok z0` without panicking or allocating (does not assert memory-scrubbing content of `z0`). |
| B-13 | `row32 : Asm.ZeroizingArrayRow 32#usize wrap32` (`R2LAsmEntropy.lean:45-54`) | `Zeroizing<[u8; 32]>` acts as a transparent, non-panicking, non-allocating wrapper `wrap32` for `new`, `deref`, `deref_mut`, and `as_mut::<[u8]>` (with slice writeback). |
| B-14 | `row64 : Asm.ZeroizingArrayRow 64#usize wrap64` (`R2LAsmEntropy.lean:45-54`) | Same transparent, non-panicking, non-allocating wrapper property `wrap64` for `Zeroizing<[u8; 64]>`. |
| B-15 | `hasref32 : ZeroizingAsRef32Row wrap32` (`R2LS8PrefixSetup.lean:36-42`) | Calling `AsRef::<[u8]>::as_ref` on `wrap32 a` (`Zeroizing::new(a)` for `[u8; 32]`) always succeeds and returns the 32-byte slice of `a`. |

### Allocation-Success Assumptions: **4 rows** (Separate From Library Rows)
1. `reserve72 : I2.StdVecReserveRows72Success` (`pair_forest_hiding.rs:170`, `< 1 KiB`, explicitly NOT adopted on 19 Nov §16).
2. `hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements` (Stages 5–6 `try_reserve_exact`, max 8 MiB).
3. `halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess` (Stage 4 `try_reserve_exact`, max 8 MiB).
4. `havail8 : NativeAllocationSuccess Stage8AllocationRequirements` (Stage 8 `try_reserve_exact`, max 16 MiB).

### External Model Assumptions (**3**) & Allowlisted External Constants (**51**: `45 ProverAspis` + `6 WrapAspis`)
- **3 external model assumptions**: (1) ROM `HostSha256IsRandomOracle H` (single-call bridge `prove_payment_for_publication_progress_with_entropy_eq_oracle_live` only; adds `aspis_prover.host_hashv`); (2) JS OPFS store satisfies `WalletStoreContractLive` (`jsOpfsJournalStore`) with secret-independent reservation failures (shared `ledger.jsonl` quota caveat); (3) JS `demoProgress` does not throw (`browser_payment.rs:17` omits `#[wasm_bindgen(catch)]`).
- **Hidden assumptions check on the 51 allowlisted externals**: Directly verified `0` `Prop`-valued axioms across all `ProverAspis` (`TypesExternal.lean`: 9 type axioms, `FunsExternal.lean`: 67 function axioms; 45 appear in `privacy_browser_page_release`) and `WrapAspis` (`TypesExternal.lean`: 2 type axioms, `FunsExternal.lean`: 4 function axioms; all 6 appear). No hidden behavioral/library law exists outside the 54 hypotheses (the remaining non-hypothesized `ProverAspis` symbols such as `into_boxed_slice`, `BoxArray.try_from`, `Pair.ne`, `Slice.eq/ne`, `from_residual`, `TryFromIntError.fmt` appear syntactically in emitted `ProverAspis.Funs` bodies on unreachable/unused branches).
- **The 6 `WrapAspis` external constants and what each assumes**:
  1. `core.sync.atomic.Atomic` (`WrapAspis/TypesExternal.lean:23`): uninterpreted type constructor (assumes no equations; models Rust's `Atomic<T, Storage>` abstractly).
  2. `core.sync.atomic.private.Align4` (`WrapAspis/TypesExternal.lean:20`): uninterpreted storage-alignment marker type (assumes no equations).
  3. `core.sync.atomic.AtomicU32Align4U32.new` (`WrapAspis/FunsExternal.lean:178`): uninterpreted pure function `U32 → Result (Atomic ...)` (erases interior mutability into a pure handle value).
  4. `core.sync.atomic.AtomicU32Align4U32.load` (`WrapAspis/FunsExternal.lean:157`): uninterpreted pure function `Atomic ... → Ordering → Result U32` (erases global mutable state; harmless because `ProgressSinkRow` makes the proof invariant to the loaded `u32`).
  5. `core.sync.atomic.AtomicU32Align4U32.store` (`WrapAspis/FunsExternal.lean:171`): uninterpreted pure function `Atomic ... → U32 → Ordering → Result Unit` (erases mutation side effect; harmless for the same reason).
  6. `core.sync.atomic.AtomicU32Align4U32.fetch_add` (`WrapAspis/FunsExternal.lean:164`): uninterpreted pure function `Atomic ... → U32 → Ordering → Result U32` (erases counter mutation; harmless because `ProgressDigest` only passes the result to `notify` and `ProgressSinkRow` holds for all `u32`).

---

## Compiled Audit Receipts (`BUILD_USER@BUILD_HOST`, Single-Environment Quick)

- **Environment (`w32i_env_check.py --mode quick` on `pv_w32i_quick_paths.txt`)**: `exit=0`, `OWN_OBJECTS=2055`, `TRANSITIVE_TOTAL=5994`, `STALE_CROSS_ROOT_EDGES=0`, `PROVER_ASPIS_ALL_IN_OWN_ROOT=True` (`ProverAspis.Funs` sha `7d0bf309c3b5`), `STALE_PROVER_CONE_OBJECTS=0`, `REUSED_NON_EMISSION_INDEPENDENT=0`, `VERDICT=SINGLE_ENVIRONMENT_QUICK_OK`. `PAIRWISE_OVERLAPS_AMONG_6_QUICK_ROOTS = 0` (`audit33b`: 1, `fix32`: 10, `fix31j`: 4, `fix31a`: 6, `fix31b`: 9, `pv-w32i-quick`: 2055).
- **Compile & seal** (runner rev 7 `11a6a063781d`, `format=pin3`, `$W = project-offloads/codex-pv-audit33b-pin3-20261207`, `Audit33Paths.txt` with `$W/objects` first, `6G/8G/-M7000`, `swap=0`, foreground, base `b3743d19cef`): `Audit33Check.lean` (`src 82767c5dce3e`, `closure dd676bee0274`, sealed `.olean 50e475424833`): `exit=0`, `wall=2.14s`, `rss=5,679,688 KiB`, `swap=0`, `sealed=1`.
- **Axioms audit (`$W/AXIOMS.json`)**: `exit=0`, `wall=2.11s`, `rss=5,661,176 KiB`, `swap=0`, `ok=True`, `declarations=18/18`, `violations=[]` (`Audit33.*` & `optionTryBranchSome_iff_stdOptionTryBranch`: 3 std axioms; `privacy_browser_page_release` + corollaries + exhibit: 54 = 3 std + 45 `ProverAspis` + 6 `WrapAspis`; `privacy_rust_page_release`: 48 = 3 + 45; `eq_oracle_live`: 46, adding only `aspis_prover.host_hashv`; `0 sorryAx`, `0 native_decide`, `0` new axioms).
