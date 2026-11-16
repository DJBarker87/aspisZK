# Lead's checks of the pin candidate, and the pin commit (16 November 2026)

Status: target not yet established. This is a tool record by the one-transaction lead (zk-73); nothing here is a proof.

## Pin commit

aspis-next was moved to `3df10bfced17a0b4a4ef65c638c03291e0d46cc5` (tree 578d3db79385e7d981115d5fda7c6a6091cb6a01), a
fast-forward from `d634ff96a62`, and pushed. origin/aspis-next equals it: 0 ahead, 0 behind.

The commit lands the privacy lead's client candidate `ad4956469732866a4310d4832699d6ca584c136e` (j9, branch
codex/pv-aspis-cand-20261115, tree af11d709ab5e3f9d724cf68b54f30a66584278f1) as one commit, with the source only.
- `pin-tree-equality.tsv`: of the 34 top-level entries, the 33 other than evidence/ have the tree or blob id they
  have in ad4956469732. evidence/ is d634ff96a62's (5c1033cf…).
- The candidate carries 191 commits and 3,067,978 added lines over d634ff96a62, almost all under evidence/pv-*. That
  evidence stays on the privacy lead's branches.
- Against d634ff96a62 the pin changes 48 files: 40 under crates/ and tools/, and 8 in
  docs/research/v8-r0-zk-20261009/z4.
- The privacy lead agreed to the commit's shape. Pushing aspis-next falls under the lead's standing overnight
  direction from the owner ("get the pin, start the proofs").
- A git archive of a commit embeds the commit id and time, so archive sha256s differ per commit. The pin commit's
  equality with the checked candidate is stated by tree ids.

**Final for privacy (16 November):** the privacy lead's re-emission of the client from 3df10bfced17 (T-pin-reemit)
passed. It is identical in every declaration to the ad4956469732 emission. Only the source-tree directory prefix in
Source comments differs, because the client driver gives Charon absolute paths. The pin's own emission is the client
emission of record (ASPIS-PIN-RECORD.md).

## Checks on the candidate (`tools/lead_cand_checks.sh`, `tools/rows_cmp.py`)

The checks ran on host tree `lead/src-cand-ad4956469732`, made by fv_frz_tree.sh. Its archive sha256 7c63a4023fd8e176…
equals git archive of the commit. `copied-paths.txt` shows that the paths copied from src-cand1 equal the candidate's
for everything an on-chain build resolves. z4 differs; it is the client-only crate behind r1p-check and absent from
every on-chain resolve.

| Check | ad4956469732 | e653c389b5b (the same minus the M31::pow token) |
|---|---|---|
| (a) emitted item spans, `check_a_spans.py` | exit 0: 3,515 spans, 23,999 lines, 70 files; 0 differences; 2 lines allowed, as listed | exit 0; 1 line allowed |
| (b) five ELFs | all equal: meas 6d0b85c5, deploy ef97ff9e, Pool ef97f4f2, upload 9b2ab3d4, registry 7ad46f0d | all equal |
| (c) eight raw Lean files, both externals | byte-identical to X7-d634ff96a62 | byte-identical |
| (c) gate summary | same set of lines, 42 pass | same |
| (c) rows tables, `rows_cmp.py` | exit 0: Pool equal; verifier equal except the one allowed source hash | exit 0, the same |

Listed exceptions (`allow/r6-r3c-onchain-lines.tsv`):
1. `crates/aspis-r1-cost-probe/src/r1_semantic.rs:473`, inside verify_finish_unobserved: `#[cfg(feature = "prover")]`
   becomes `#[cfg(all(feature = "prover", feature = "trace"))]`. It was accepted earlier; the reasons are in
   `lead-merge-d634ff96a62/README.md`.
2. `crates/aspis-core/src/field.rs:206`, inside M31::pow: `exp >>= 1;` becomes `exp >>= 1u32;`. The privacy lead's
   client emission prints `Std.U64.wrapping_shr exp 1#i32` for the first form, which does not elaborate (I32 supplied
   where U32 is expected), and `1#u32` for the second. The shift amount is 1 either way. On-chain, M31::pow is an
   unreferenced declaration of the verifier LLBC, and Aeneas does not print it (`copied-paths.txt`).
   No route without a source change was accepted:
   - a translator patch moves the tool pin;
   - editing emitted Lean breaks the rule of one scripted emission;
   - overflow checks on would misdescribe the deployed build.

Correction to (c) as first scripted. lead_cand_checks.sh compared the rows tables strictly and reported "verifier
rows DIFFER" for both candidates. The rows table carries each item's source_sha256, which is the sha256 of its
file_lines span, newline-terminated. A listed line therefore moves that item's hash. `rows_cmp.py` passes a hash
change only on a row whose span holds a listed line, and only when each side's hash equals the hash recomputed from
its own tree. Every other column and row must be equal.
- Plants, all reported first: a changed column, a changed hash on a row without a listed line, a wrong hash on the
  allowed row.
- Control with no allow file: exit 1, with exactly that row.
- The one difference is verify_finish_unobserved, r1_semantic.rs:441-513: 5b4e3c2e… at the merge, 922fcd08… at the
  candidate.
- ad4956469732's rows equal e653c389b5b's with no allow file. M31::pow has no row.

LLBC (`llbc-e653-vs-ad49/`, `tools/llbc_item_diff.py`): the two candidates' LLBCs differ in exactly one
declaration, the verifier's M31::pow (fun_decls 1391). Charon's options differ only in the two output paths. The Pool
LLBC has no differing declaration.

## SBF stack report (`stack/`)

The driver's stack report for the candidates differs from the merge run's for two functions in each program:
- aspis_core::r0::encoder::eval_message: 33,112 at the merge, 16,688 at the candidates;
- aspis_core::r0::opening::row_eq_weight: verifier 33,040 to 33,056, Pool 33,208 to 33,072.

The driver's linked ELFs are byte-identical to the merge's. Both functions, like every over-limit function in the
report (including at the merge), are reached=no from the program root in the LLBC. The report reads compiler
diagnostics, not the linked ELF. The move comes with the candidate's aspis-core source changes in encoder.rs and
opening.rs, which lie outside every emitted item span (check (a)). The e653c389b5b and ad4956469732 reports are
identical.

So this is a change in compiler diagnostics on unreached code; the stack use of the deployed programs is unchanged.
The merge's "34 of 34, 28 of 28 equal to the frozen build" describes the merge's compile.

## Runs

`x7-run-phases.txt`: both candidate runs exited 0 in every phase.
- ad4956469732: emit 12:52, native 2:34, post 50:23, sbf 4:50; peak 3,387,868 KiB.
- e653c389b5b: emit 19:30, native 3:20, post 58:19, sbf 5:50.

Both ran with `FV_TRUST_ROOT` set to the trust root of record (research 3dbb6b35d88 maps, mirrored at
W/lead/trust-recheck-d634ff96a62/trust). The receipts are on the host under W/receipts/LEAD-cand-<short>-*.

## Client results carried from the privacy lead (not rerun by the lead)

On ad4956469732:
- four ELFs equal the pins;
- whole-client translation with the unpatched pair and zero edits, four Lean modules exit 0;
- exactly 16 allowed externals;
- the retry, failing-path and fixture tables;
- prover suite T-j9-prover: exit 101 from exactly the two known failures (public_bytes_match_independent_p1_fixture,
  equal_circle_points_reject_without_resampling); the 39 other result lines are ok. Wall 1:56:17, peak 2,582,128 KiB,
  swap 0.
