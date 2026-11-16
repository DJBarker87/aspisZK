# Lead's merge run of round 2i + R2I-B on aspis-next (15 November 2026)

Status: target not yet established. Tool record by the one-transaction lead (zk-73); nothing here is a proof.

## What landed

aspis-next was fast-forwarded on 15 November from `677d4b17d78` to
`d634ff96a62d499a5d9553e1fef4983efbc4b9ef` (tree `cb6f4a4cbcb34f9ab4104e17df5d942e89ff7df5`). That is round 2i
(6d34780d5d0..f75314f3394) plus R2I-B (d634ff96a62). Records: `r2i-returndata/` and `r2i-returndata/b/`. The
soundness lead re-signed the CU gate for R2I-B beforehand.

Host source tree `lead/src-merge-d634ff96a62` was made with `fv_frz_tree.sh` from `git archive` of the commit. Its
archive sha256 is 26be16e7fba5e7dac70539941599d208195869476ee613ed5a19d76fc49909ce, equal to R2I-B's tree.
`diff -rq` against R2I-B's tree finds only the two marker files.

## Driver installed

`W/x7/bin` is now X7F's consolidated driver (`host-final/X7F-results/`) with R2I-B's checks folded in. The earlier
driver is kept as `W/x7/bin.pre-r2i-20261115`. The installed file manifest is `driver/INSTALLED-MANIFEST.sha256`
(sha256 of the manifest: 4af4760d1b6060f6c4e52e1df059415f6fa3fb8db088306850247510c9ffe489).

How it was assembled:
- Five files were changed by both X7F and R2I-B: fv_emit_candidate.sh, fv_emit_job.sh, fv_emit_sbf.sh,
  fv_emit_rac_reasons.py and r2i_return_sites.py. They were merged with `diff3 -m` (X7F, round 2i base, R2I-B).
  The only conflicts were the default output-root line of the three shell scripts, resolved to `${FV_X7_ROOT:-$W/x7}`.
- Four files are R2I-B only: r2i_rac_seen.py, r2i_rac_teeth.py, r2ib_bindings.py and r2ib_output_value.py.
- All nine are in `driver/`.
- R2I-B's scripts were hash-checked unchanged between staging and install.
- No process was using `W/x7/bin` when it was renamed into place.

## The run (X7-d634ff96a62)

`env FV_TRUST_ROOT=W/lead/trust-merge-d634ff96a62 bash W/x7/bin/fv_emit_candidate.sh lead/src-merge-d634ff96a62 d634ff96a62 --ref frz-3d700effcabe`

Trust root (`trust-root/`): the soundness lead's maps, uncommitted when the run started, taken by sha256 from the
research checkout:

| File | sha256 |
|---|---|
| verifier map (f75314f3394) | 730ab9b3… |
| Pool map (f75314f3394) | 81398015… |
| changelog, section "Round 2i" | 4dc61f70… |
| previous verifier map (80a44547ef4) | 4e243027… |
| previous Pool map (80a44547ef4) | 475a7396… |

| Phase | Exit | Wall | Peak RSS (KiB) |
|---|---|---|---|
| emit | 0 | 15:13.81 | 2,549,604 |
| native | 0 | 3:37.20 | 3,379,572 |
| post (gates) | 0 | 48:04.25 | 2,716,948 |
| sbf | 0 | 4:19.26 | 650,712 |

Results:
- **Lean.** All eight raw Lean files are byte-identical to R2I-B's emission of the same source.
  - Verifier: Funs.lean 7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3; Types.lean 83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40.
  - Pool: Funs.lean af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13; Types.lean dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35.
- **Externals** (`run/`): verifier 1ef7b95a22bf940545c56c1491af277f69b8431374d455db5bfe05c86454404d, Pool aa73702322b02a904378bcf396da21b8baa73c25efc4f972a1e8b405fdb083c0. Against R2I-B's tables, exactly two cells differ. These are X7F's relabel of the two boundaries:
  - verifier line 39, `set_return_data_v1`: "runtime wrapper" → "return-data boundary (form 5)";
  - Pool line 65, `invoke_for_return_data_v1`: "CPI read boundary" → "return-data boundary (form 6)".
- **Rows tables:** identical to R2I-B's apart from paths.
- **Gates** (`run/gates.txt`, sha256 0897e695…): 46 lines, 42 verdicts, all pass. They are the same set of lines as R2I-B's final run after path normalisation; only the order differs. With the soundness lead's maps:
  - ix-C rows, ix-C2 externals and ix-C3 changelog pass for both programs;
  - ix-teeth 24 of 24.
- **SBF and stack.** Verifier 6d0b85c5…, Pool ef97f4f2…. Stack offsets equal the frozen build's: verifier 34 of 34, Pool 28 of 28 (`run/stack-compare.tsv`).

## The four Aspis ELFs at the merge (`builds/`)

All rebuilt by the lead from the merge tree. The verifier and Pool equal R2I-B's builds and the driver's SBF step.

| Program | Attempt | sha256 |
|---|---|---|
| Verifier, measurement (Pool 37hdATMk…, registry 9pWwAcBg…) | LEAD-merge-meas-1 | 6d0b85c5bb502d86264b6092a17b0e0114169a4159369ae8ef1b420b1abf5806 |
| Verifier, deployable (Pool 4hxEyoU8…, registry 9pWwAcBg…) | LEAD-merge-deploy-1 | ef97ff9e3cd5ec96f515a9c4ab7507d0868af4f6c620b44ee68dc8772a7b9cd9 |
| Pool (deployed features) | LEAD-merge-pool-1 | ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e |
| Upload | LEAD-merge-upload-1 | 9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874 (equal to the deployed ELF) |
| Registry | LEAD-merge-registry-1 | 7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab (equal to the deployed ELF) |

Upload and registry were built with `lead_prog_build.sh`: cargo-build-sbf 3.1.13, no features (both crates declare
`default = []`), and the environment of `fv_pool_build.sh`. Exits, walls and peaks are in
`builds/receipts-and-hashes.txt`.

## Check (a) for the client candidate (`check-a/check_a_spans.py`)

The relaxed check (a) requires no text or line change to any emitted item.

**Correction (16 November).** The first version of the tool (LEAD-checka-self-1, LEAD-checka-ctrl2i-1 below)
compared header lines only. Charon's `item_meta.span` for a function, and for most types, covers only the header
line (for example r1_semantic.rs 441-441 for a function whose body runs to 513), and its plants changed only first
lines. So it did not check function bodies, and the description first written here overstated it. No candidate had
been checked with it. The tool now in `check-a/` covers each item's full extent. The privacy lead's request for a
listed exception found the gap.

What it checks: for every declaration in both on-chain LLBC files (functions, types, globals, trait declarations and
impls) whose source lies in a workspace file, the candidate must have the same whole lines on the same line numbers.
An item's extent is:
- functions: the header plus the body span (`body.Structured.span`; Charon's hash-consed `Value`/`Deduplicated`
  references resolved over the whole file);
- types, traits and impls: the header extended to its matching closing brace;
- every item: extended upward over its attribute and doc-comment lines.

Tree A must equal the LLBC's embedded file contents, or the check refuses. `--allow <tsv>` takes listed exceptions
(file, line, exact text before, exact text after). A span whose only differing lines are listed passes as
"allowed"; a listed line not found exactly fails.

Plants run first, and each is reported:
- a changed first line;
- an inserted line above a span;
- a changed line mid-body of the longest function (212 lines);
- a changed line inside a multi-line type;
- a changed attribute line above a function;
- with `--allow`, a wrong replacement of a listed line.

Results:
- Self-test (LEAD-checka3-self-1): 3,515 spans covering 23,999 lines in 70 workspace files, 0 differences, exit 0.
- Control against round 2i's tree f75314f3394 (LEAD-checka3-ctrl2i-1): exit 1, exactly 4 differences, the four
  functions R2I-B changed, now with their full extents (for example process 1083-1101, emit_result 987-1008, which
  holds the `to_vec` line).
- Listed-exception tests on copies of the merge tree, with `allow/r6-onchain-lines.tsv`:
  - LEAD-checka3-allow-ok-1: only that line changed. Exit 0, one span allowed (verify_finish_unobserved 439-513,
    line 473).
  - LEAD-checka3-allow-extra-1: that line plus one more change in the same function. Exit 1.
  - LEAD-checka3-allow-wrong-1: a different replacement. Exit 1, "listed exception not found exactly".
- Superseded first version: LEAD-checka-self-1 (header lines only, 0 differences) and LEAD-checka-ctrl2i-1 (the
  four changed signatures).
- Fix (16 November). The first allow check also required equal whole-file line counts. That rejected the privacy
  lead's candidate ad495646973, which appends lines after the function (outside its extent). The condition is now
  that the span's own lines exist in both trees. A shift inside the span still makes the following lines differ, so
  it still fails. Retested: LEAD-checka4-allow-ok-1 exit 0, LEAD-checka4-allow-extra-1 exit 1,
  LEAD-checka4-allow-wrong-1 exit 1 (`check-a/tests-v4-allow.txt`).

Limit: the entry's emitted body also changed in R2I-B while its source did not. That kind of change is caught by
check (c), re-emission byte-identity, not by (a). Source outside every item's extent (imports, module attributes,
macros) is not covered by (a); a change there that affects the programs shows in (b) and (c).

Listed exception accepted for the client candidate (privacy lead's r6, 16 November):
- `crates/aspis-r1-cost-probe/src/r1_semantic.rs:473`, inside `verify_finish_unobserved`.
- `#[cfg(feature = "prover")]` becomes `#[cfg(all(feature = "prover", feature = "trace"))]`, on the same line, with
  the line count unchanged.
- The deployed resolved features of aspis-r1-cost-probe, for both the host build the emission translates and the
  SBF build (`tree/verifier-{host,sbf}-pkgfeatures.txt`), include neither `prover` nor `trace`. So the block is
  compiled out before and after, and (b) and (c) must show no change.
- `trace = ["prover"]`, so the new condition is equivalent to `trace`.
- The block only calls `crate::trace::value`, which with `trace` off discards its arguments.

## Not done here

- No proof work.
- No deployment.
- No check of the client candidate yet: it has not been rebased.

## Trust root of record (16 November)

The soundness lead committed the maps for d634ff96a62 on research: 3dbb6b35d880f5124de55a9e48595aa34515a849, with the
S1 and refinement re-key in 8149aa2cdef9f0959b0def966b910d39403c275a.
- The committed maps were regenerated from this run's externals. Against the f75314f3394 maps the merge run used,
  exactly one cell moves: the descriptive x7_class of the two boundary rows (verifier line 39, Pool line 65). The
  lead checked this by diff; trust classes and notes are unchanged.
- Committed map hashes: verifier 0c712150618d55ab2944672f4b28da3771655585dd1cf754015cd7a5bdd1a6d3 (45 rows),
  Pool 449a328fb9a21fd6b33339b6ac70550a67e617deded48b35c9b91901a0993e3a (74 rows).
- The f75314f3394 maps are committed unedited, so the merge run's trust-root hashes resolve in the repository.

The lead reran the driver's four trust-map gate steps (ix-C rows, ix-C2, ix-C3, ix-teeth) with these committed maps
(LEAD-trustpin-d634ff96a62-1, exit 0, `trust-of-record/`).
- Commands: exactly the driver's, run on a mirror of this run's inputs: externals, listings and raw Lean.
- C3: against the committed 80a44547ef4 maps (now with a SUPERSEDED first line) and section "Round 2i".
- Result: all pass for both programs, and ix-teeth 24 of 24.
- These committed maps are the trust root of record for the pin's on-chain programs.
