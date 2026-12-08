Default cone objects 2,143 of 2,143; quick cone objects 2,079 of 2,079; page theorem hypotheses before/after 43 to 34 (of these 42 to 33 are Prop-sorted, plus the structure hypothesis `wc`); headlines whose conclusion changed 0 (final proposition identical in all 40; let-bound helper terms differ in 34, see section 2); new hypotheses 1 (`reserve72 : I2.StdVecTryReserveExactRows72Success`, replacing `I2.StdVecReserveRows72Success`) and 2 retypes (`reserve : I2.StdVecTryReserveExactContents` in the two allSlots headlines); axiom audit: no sorryAx, Lean.ofReduceBool or Lean.trustCompiler in 40 of 40, none of the seven removed externals; environment verdicts SINGLE_ENVIRONMENT_DEFAULT_OK and SINGLE_ENVIRONMENT_QUICK_OK; stale objects 0; both roots sealed: yes.

> Note added 8 December 2026. This is a dated record of work done on 7 December 2026, when the prover had two builds. The release of 8 December 2026 retires the default build (`client-default`) and keeps the build the page uses (`client-quick`). Mentions of the default build below describe what was run at the time; its translation and the proofs compiled against it are kept in the archive and are not part of this release.

# PINREP result, 7 December 2026 (Part 3: evidence)

Worktree tip `aa24812569e` (branch codex/pin-repair-20261207). Objects were compiled at `455241fce7b` (default)
and `f7c3c80408b` (quick); no source file in the tip differs from what was compiled (section 4).
Host names are written BUILD_USER@BUILD_HOST; OFFLOADS is the host's project-offloads folder.
No proof module was changed in this part.

## 1. Page theorems: hypotheses before (20995d1cb69) and after (tip)

Applies to PTOP.R2L.Rel2.privacy_browser_page_release and PTOP.R2L.Rel2.privacy_rust_page_release (identical lists).
The explicit binders were read from the statement text by script; whether each is a Prop was decided by Lean
(probe module `tools/pinrep/probes/PinrepBinderProbe*.lean`, elaborated in each environment) for the AFTER side.
BEFORE = AFTER plus the removed rows (each removed row is a `def ... : Prop`, found by grep in the old tree).

* Explicit binders: 75 before, 66 after. Of these, Prop-sorted hypotheses: 42 before, 33 after.
* `wc : WalletStoreContractLive ...` is a `structure` (not Prop-sorted) that carries the store contract. Counting it as a
  hypothesis, as the brief did, gives 43 before and 34 after. The number to quote is therefore 43 to 34 with `wc`,
  or 42 to 33 Prop-sorted.
* Before (Prop-sorted, 42): h0, hdistinct, rangeRow, harrayMap, contents, reserve72, hco, htz, hopt32, andT, andW, hrange,
  hpair, sortAdopted, dedupAdopted, optBranch, revBits, tryReserveContents, has_slice, sortTotal, dedupTotal, mt1, mt2, mt3,
  tfRow, optEq, hclone, hopt64, hunwrap, hopt_as_ref, zZeroize, row32, row64, hasref32, hAlloc57, halloc, havail8,
  weights_total, evaluation_total, returned, hA, hclass'  (plus wc).
* After (Prop-sorted, 33): h0, hdistinct, harrayMap, reserve72, hco, htz, hrange, hpair, sortAdopted, dedupAdopted, optBranch,
  revBits, tryReserveContents, sortTotal, dedupTotal, mt1, mt2, mt3, hclone, hopt64, hunwrap, zZeroize, row32, row64, hasref32,
  hAlloc57, halloc, havail8, weights_total, evaluation_total, returned, hA, hclass'  (plus wc).
* Removed (9 rows): rangeRow, contents, hopt32, andT, andW, has_slice, tfRow, optEq, hopt_as_ref. Also removed: the old
  type of reserve72, `I2.StdVecReserveRows72Success`.
* Added (1): `reserve72 : I2.StdVecTryReserveExactRows72Success` (same binder name, new proposition). Nothing else.
  The other binders (data, stores, parameters) are unchanged by name and type.

Exact text, `proofs/prover-rust/merkle-and-storage/lean/StdReserveSuccess10.lean`, lines 6 to 13:

    /-- Standalone allocation-success hypothesis for `try_reserve_exact` of 72 on the
    64-element vector of `PoolV1PairCopyRowLinkV1` returning `ok (.Ok (), out)`. -/
    def StdVecTryReserveExactRows72Success
        (tryReserve : Type → alloc.vec.Vec PoolV1PairCopyRowLinkV1 → Usize →
          Result (core.result.Result Unit alloc.collections.TryReserveError ×
            alloc.vec.Vec PoolV1PairCopyRowLinkV1) := @alloc.vec.Vec.try_reserve_exact _) : Prop :=
      ∀ v : alloc.vec.Vec PoolV1PairCopyRowLinkV1, v.val.length = 64 →
        ∃ out, tryReserve alloc.alloc.Global v 72#usize = ok (.Ok (), out)

(namespace I2, lines 2 and following; model theorem `stdVecTryReserveExactRows72Success_model` right below it shows it is satisfiable.)

## 2. All 40 headlines (`docs/privacy/PINSTEP-HEADLINE-DIFF.tsv`, by script, `tools/pinrep/headline_diff.py`)

* No headline still has a binder whose type mentions any of the 13 dropped row propositions (grep over the 40 statements: 0 hits).
* The only Prop binder added anywhere is `reserve72 : I2.StdVecTryReserveExactRows72Success`; it replaces the old `reserve72` row in 33
  headlines (20 default, 13 quick). 5 headlines have no hypothesis change (WrapDCore x2, WrapD, pageNonceFileStore_contractLive,
  rel2Exhibit_regimes_reached_by_allowed_campaign).
  Two headlines, ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots and
  ...privacy_two_exhibited_payments_quick_real_allSlots, have `reserve : I2.StdVecReserveContents` retyped to
  `reserve : I2.StdVecTryReserveExactContents` (the existing adopted row for the new function; same slot, not an extra hypothesis).
* Eleven headlines (the `privacy_two_exhibited_payments_*` family) have the data binder `tailSeed` retyped, because its type
  mentions `allSlotsSatRows std andT andW e1 e2` and that function no longer takes `andT andW`.
* Conclusion text: after removing the leading `let` helper bindings, the final proposition is identical character for character
  (whitespace-normalised) in 40 of 40. The raw statement text including the `let` bindings differs in 34 headlines. By token diff the changes are
  confined to argument lists: removed names rangeRow, contents, mapId, hopt32, andT, andW (and std.toStdRows3 fields, harrayMap-wrapper),
  added `(i2_tryReserveContents_of_c tryReserveContents)`. The changed `let` bindings the conclusion refers to are
  `side` (the `finite_compiled_schedule_side` application, 24 headlines), `U'` (5) and, in the two-payment headlines, `U`, `c0`, `h0`
  (`U := allSlotsSatRows std.toStdRows3 e1 e2`, now without andT andW). NOT checked by script: that these re-argued helper terms, and the
  repaired `allSlotsSatRows`, denote the same objects as before. They are proof arguments or functions defined in repaired modules; a reader
  who relies on "conclusion unchanged" for the two-payment headlines should check `allSlotsSatRows` and its `_h0` lemma in the repaired module.

## 3. Axiom audit (runner `audit`, revision 7 `11a6a063781d`; `docs/privacy/PINREP-AXIOMS-default.json`, `-quick.json`)

* Default: 22 headlines against `tools/pinrep/default_paths.txt`. Quick: 18 headlines (including
  PTOP.R2L.Rel2.pageNonceFileStore_contractLive, which is one of the 40 rows) against `quick_paths.txt`.
* No `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler` in any of the 40. All 40 contain the three standard axioms
  (propext, Classical.choice, Quot.sound) where non-standard ones appear.
  The runner reports `ok=false` only because its allowlist is the three standard axioms; the extra ones are translated opaque library functions.
* Non-standard axioms: default 34 distinct (16 to 34 per headline), quick 40 distinct (0 to 38 per headline; only
  pageNonceFileStore_contractLive and rel2Exhibit_regimes_reached_by_allowed_campaign have none). All are Aeneas-translated library or host
  functions (alloc.vec.*, core.slice.*, core.option.*, core.num.*, zeroize.*, getrandom_1.error.Error, Pair/Slice eq,
  BoxArray try_from) and, in quick only, `aspis_prover.host_hashv` and `aspis_prover.state_only_entropy.OsEntropy...fill`.
* The new external `alloc.vec.Vec.try_reserve_exact` appears in all 22 default and 16 of 18 quick headlines (expected), together with
  `alloc.collections.TryReserveError`.
* Grep of all 40 axiom lists for the seven removed externals (Array.Insts.CoreConvertTryFromVecVec.try_from, alloc.vec.Vec.as_slice,
  alloc.vec.Vec.reserve, core.ops.range.Range.contains, core.ops.range.RangeInclusive.contains, core.option.Option.and_then,
  core.option.Option.as_ref): 0 hits, also 0 as substrings.
* Not checked: whether the remaining axioms are the right ones for the release claim (that is the library-row audit, not this job).

## 4. Environment and source checks

`tools/pinrep/pinrep_env_check.py` (output in `docs/privacy/PINREP-ENV-CHECK.txt`), replay plan `replay-pin3-20261202-final5-staged/plan.json`:

    MODE=default OWN_OBJECTS=2143 TRANSITIVE_TOTAL=8344
      ROOT .../codex-pv-pinrep-default-20261207/objects: 2143 / pv-w32d-pin3-20261206/objects: 3 / replay-pin3-20261202/objects: 6198
    PROVER_ASPIS_ALL_IN_OWN_ROOT=True
    STALE_CROSS_ROOT_EDGES=0
    STALE_PROVER_CONE_OBJECTS=0
    REUSED_NON_EMISSION_INDEPENDENT=0
    VERDICT=SINGLE_ENVIRONMENT_DEFAULT_OK

    MODE=quick OWN_OBJECTS=2079 TRANSITIVE_TOTAL=6018
      ROOT .../codex-pv-pinrep-quick-20261207/objects: 2079 / pv-w32d-pin3-20261206/objects: 3 / replay-pin3-20261202/objects: 3936
    PROVER_ASPIS_ALL_IN_OWN_ROOT=True
    STALE_CROSS_ROOT_EDGES=0
    STALE_PROVER_CONE_OBJECTS=0
    REUSED_NON_EMISSION_INDEPENDENT=0
    VERDICT=SINGLE_ENVIRONMENT_QUICK_OK

Many own modules also exist in the lower roots (default 1,555 in replay-pin3 and 1,510 in w32d; quick 1,458 and 1,415): they are shadowed by the
own root through the path order, and the check shows no module from a lower root imports a shadowed one (0 stale edges). That is the "single version" meaning used.

Source check (`tools/pinrep/source_check.py`, output `docs/privacy/PINREP-SOURCE-CHECK.txt`, ledgers copied to `build/proofs/pinrep/LEDGER-*.tsv`):
default 2,143 compiled targets, quick 2,079, each with the source sha256 in the tip equal to the one the runner recorded: 0 mismatches,
0 missing. Stale objects: 0. Failed attempts that exist in the ledgers (default 35 rows, quick 1) were repair iterations; each target's last row is exit 0.
One of them, CompilerRowValueBounds22 (a later experimental edit that failed with an application type mismatch), was reverted; the object in the
root and the tip file both correspond to the earlier passing hash 17dd3829a109. As a second check, `lane_run.py plan` on both source cones reports SKIP
(receipt matches source and dependency-closure hash) for 2,143 and 2,079 targets, nothing else.

## 5. Seals (runner `seal`)

* Default root: sealed, 2,143 objects. `SHA256SUMS` sha256 `fbb0b1c85473a81898847fede4379478b073e52b2cc3816a7668b2255119b861`; digest over the sorted
  object hashes `2ba6c6244fad871c7092baf9f8bcfe2c61871fcdc7338c9ccf7776395b1c4001`.
* Quick root: sealed, 2,079 objects. `SHA256SUMS` sha256 `c3d30240306ae5bd4bc8220ae5872e35f05736e7da61b7242bc6fc9edb344b54`; digest over the sorted
  object hashes `2ce3dcfebd671a96d947bda036c27cc838e61204a2e31082f849938b85fa6691`.
* Copies of both `SHA256SUMS` files: `build/proofs/pinrep/SHA256SUMS-default.txt`, `-quick.txt`.
* The 20 object hashes for the completeness repair: `docs/privacy/PINREP-G37-READY.md`.

## 6. Receipts

| target | exit | wall | peak RSS | swap | source revision |
|---|---|---|---|---|---|
| default cone, 2,143 modules (runner run, from `LEDGER-default.tsv`, last exit-0 rows) | 0 | 5,716.6 s sum; max 83.22 s (ValidJoin44e) | 6,685,620 KiB max (R2LRepairJoinBranches) | 0 | 455241fce7b |
| quick cone, 2,079 modules | 0 | 6,381.7 s sum; max 103.95 s (ProverAspis.Funs) | 6,686,512 KiB max (R2LRepairJoinBranches) | 0 | f7c3c80408b |
| axiom audit, default (22 declarations, one Lean run) | 0 | 2.11 s | 5,576,312 KiB | 0 | aa24812569e |
| axiom audit, quick (18 declarations) | 0 | 2.17 s | 5,624,256 KiB | 0 | aa24812569e |
| binder probes (final runs), default / quick | 0 / 0 | 2.06 s / 2.05 s | 5,691,732 / 5,715,712 KiB | 0 | aa24812569e |
| env check x2, seal x2, plan x2, source check, headline diff | 0 | python only, not timed | not measured | n/a | aa24812569e |

All Lean runs went through the runner (scope MemoryHigh 6G, MemoryMax 8G, MemorySwapMax=0, -M7000). Free disk on the host before starting: 76 GiB (floor 66).
The first probe compile failed on a type error in my own probe source (`OfNat MessageData`, exit 1, 2.1 s); it was fixed in the generator, not in any proof module. The probe was then re-run once more after adding the data-binder list.
No `#print axioms` was run on the page theorems' premises other than as listed; nothing was rebuilt. No package-wide replay was started.

## 7. What was checked by script and what was not

By script: hypothesis names and types from statement text; Prop-sortedness (Lean, AFTER side only); final-proposition text; axioms (Lean); environment check; source hashes; seals.
Not checked: BEFORE-side Prop-sortedness by Lean (the old objects were not loaded; the 13 dropped row definitions were read in the old tree and are all `: Prop`);
semantic equality of the let-bound helper terms (section 2); the satisfiability of the premises of the repaired headlines beyond the existing model theorem
for the new row; the owner-approval list rows that no longer bind (not edited here); whether the 7 removed externals are absent from non-headline modules.

## 8. Files

`docs/privacy/PINSTEP-HEADLINE-DIFF.tsv`, `PINREP-AXIOMS-default.json`, `PINREP-AXIOMS-quick.json`, `PINREP-ENV-CHECK.txt`, `PINREP-SOURCE-CHECK.txt`,
`PINREP-G37-READY.md`, `build/proofs/pinrep/{SHA256SUMS,LEDGER}-{default,quick}.*`, tools `tools/pinrep/{headline_diff,source_check,make_audit_manifests}.py`,
`tools/pinrep/audit_manifest_{default,quick}.json`, `tools/pinrep/probes/`.
