Tool record, nothing proved. Module source selection for artefact/aspis-20261124: one source per Lean module.

`SELECTION.tsv` lists every project module reached by the soundness and privacy environments, the rule applied to it, and the single source chosen. Columns: module, rule, source path, commit, sha256, and the environment that supplied the row. `tools/make_selection.py` regenerates it from git objects alone, so the file is reproducible from origin.

Inputs:
- Soundness: the four resolution manifests at b91c1d3933f, under docs/research/future-version/refine/manifest-soundness/ (X20 RR-LEAN, X20 RR-KS, X20 with the item-29 package, X21 fund).
- Privacy: the code-level environment at 84d7fb237ab and the composition environment at 47a33a7680e, evidence/repro-20261124/{code,compose}/MANIFEST.tsv, and the specification environment, which is exactly lean/ on codex/pv-ptheory-20261118 at 9c0df5bf43e (35 modules: 18 of its own, 17 byte-identical to the composition or code selection).
- The certificate environment at 931f76314fe, evidence/repro-20261124/instance/MANIFEST.tsv (2,240 modules: 2,004 already selected from the other inputs, 236 added as privacy-only rows, 234 AspisPrivacyCertificate modules, AspisPrivacyInstance48P and ComposeReplayXvs). Adding it changes no previously selected source; 37 modules previously labelled sound-only are now labelled shared, with the same soundness source. The module counts in the table below predate this addition: shared 1,642, sound-only 2,601, privacy-only 1,993.

Rules, agreed by the soundness and privacy leads on 25 November 2026:

| rule | modules | source |
|---|---|---|
| shared | 1,605 | in both trees: the soundness canonical source (x6-ported or future-version at 64ad7991862) |
| sound-only | 2,638 | its soundness canonical source |
| privacy-only | 1,757 | its privacy selected source |
| library | 5,934 | Aeneas (the x20 build, carrying the 16 November Discriminant joint-import hunk), Mathlib and its dependencies, Lake: by reference |
| emission | 12 | ProverAspis.*, AspisX1.*, AspisX2.*: per environment, as each recipe pins them; not unified here |

Of the 1,605 shared modules, 140 have bytes that differ between the two trees; the privacy environments switch to the soundness copy for these. The privacy environments then recompile once against this selection on the x20 Aeneas. Before and after that recompile, the full statement and the `#print axioms` output of every privacy headline are recorded. A compile failure, or any change to a headline statement or to its axioms, is a fork, recorded with its diff. The soundness objects are already built from these sources and are not recompiled.

Six modules had two privacy sources (CausalInterface14mP, CausalOneTxEncoderFacts12c, ComposeInstance43P, MaskValidity2Pivot, TypedCall, TypedCallPivot): a composition copy and a code-level copy under lean/vendor-pv-compose-20261118/. The privacy lead selected the composition copy for all six. Five differ only by one import the composition rebuild dropped, and ComposeInstance43P carries a proof-only repair (statements unchanged). A code-level dependant that relied on one of those dropped imports gets the explicit import in the recompile, with statements untouched.

The comparison of the 37 repaired foundation modules is at codex/milestone-replay-20261124, evidence/milestone-replay-20261124/overlap37/.

Sources in this branch's own tree. Column `tip_path` gives the path at which this branch holds each selected source, with bytes equal to `commit:source_path`. It equals `source_path` for every row except 14 privacy-only modules selected from the composition environment at 47a33a7680e: their selection path already holds an older copy in this tree, which is left unchanged, so the selected bytes are under `artefact/sources/privacy-47a33a7680e/` followed by the selection path. A build recipe stages each module from `tip_path`. The check is: for every non-library row, the blob at `tip_path` in this branch equals the blob at `commit:source_path`, and its sha256 equals the table's.

Campaign closure. The soundness input now also includes x20-rr-ksc-final-resolution.json (root AspisRRKSC5Final, 3,120 project modules), read with the four earlier manifests at 5cc3a4f0244. It adds 155 sound-only modules and changes no previously selected source; for 42 existing rows only the commit and environment labels changed, with the same path and sha256. Counts now: shared 1,642, sound-only 2,756, privacy-only 1,993.

Unified privacy environment. The three manifests of evidence/unify-20261125/ at 6c1c460b2c7 (3,573 modules: first walk 3,286, certificate prerequisites 51, certificate layer 236) are a fourth privacy input. Effect: 14 modules previously labelled sound-only are labelled shared (same soundness source), and one source changes: TraceReadDecomposeP is taken from the unified build at 19df1f91f72 (sha256 8238d2a1c9f74cb9eb01c354aab42bded3c50e3073f625797da400bda162af01) in place of a0a4e095b7e711cfc9da4f7e86a7e4044ca0deb5462685fa51e5b891a7299fc2, a fixture extension forced by a shared structure (privacy lead's ruling U2). Counts now: shared 1,656, sound-only 2,742, privacy-only 1,993. The three earlier privacy inputs stay until the 80 modules they alone reach have been reviewed.

Contract comment (owner-decisions item 45). The soundness inputs are read at cd103c48816. One source changes: contracts.SdkAddressDerivation_poolFindCreate is taken at 22db05da038 (sha256 4cdfd297663274429c6ed6b658dfa8631800ee7f970f2004ed3d59e6960ea893) in place of 5baa1a370f7e1fcae75f6c7b063098ff03108d186c45e09dc362eb3b34360a79; one line of its header comment was rewritten, no declaration changed.

## Regeneration after the node-format switch (26 November 2026)

The table was regenerated once from the landed switch (future-version 06c7f8c01ba, merged into this line).
Soundness rows now come from two manifests: `x22-root-switch-resolution.json` (the campaign closure at the
item-29 node layout and verifier emission) and `x21-fund-root-switch-resolution.json` (the fund environment
re-keyed to it). Privacy rows of the unified environment come from its three `-66` manifests. The emitted
modules have one source each. Result: 12,318 rows, 6,384 with a source (1,656 shared, 2,723 soundness only,
1,993 privacy only, 12 emitted), no conflict row, and every source present at its `tip_path` with the
recorded sha256.

Against the previous table: 48 modules changed source and 19 left (`REMOVED-20261126.tsv`): seven
redirect-resistance end modules of the previous verifier format, and twelve modules about the item-29 emitted
node functions that are outside the campaign closure. Redirect resistance and salt hiding therefore appear
here only as sources inside the campaign closure; neither has a result of its own in this artefact.
The three `x20` manifests remain in the tree as records of the previous-format closures.

## Two corrections from the unified build (26 November 2026, same day)

The first build of every selected module from repository sources found two things, both corrected here; the
table now has 12,250 rows, 6,316 with a source (1,650 shared, 2,729 soundness only, 1,925 privacy only,
12 emitted).

- The Pool emission. AspisX2.Funs and AspisX2.Types now come from `evidence/pool-emission-r3a-20261117/`,
  the emission of record that the fund environment's objects were built from. Until this commit it was not
  in the repository, and the table named the earlier emission; the first fund module that unfolds a changed
  Pool function failed to compile. See `docs/research/future-version/refine/LANDING-CORRECTIONS.md`.
- The older privacy inputs (compose, code, instance, specification) are no longer selection inputs. Six
  retained counterexamples, corrections and probes whose imports all lie inside the unified environment
  stay selected (`from` = retained; ProverCompleteness is an authored completeness model at an older pin).
  The other 68 modules that only the older inputs named are outside the unified privacy environment (its `DROPPED.tsv`), and 11 of
  them did not compile in one tree with the soundness sources. They are listed in `REMOVED-20261126.tsv`.
  No module of the unified privacy environment is affected.

## After the unified build (26 November 2026)

Two groups were compiled in the unified build as labelled trials outside the table, and joined it once every
module of each had compiled: the twelve modules about the item-29 emitted node functions (sources as the
previous-format manifest `x20-item-29` records them) and the 64 modules of the privacy self-check-term carry
(`evidence/epschk66-20261126/MANIFEST-ADD-66.tsv`). The table now has 12,326 rows, 6,392 with a source
(1,650 shared, 2,741 soundness only, 1,989 privacy only, 12 emitted). `REMOVED-20261126.tsv` lists the 75
modules that left on this day: seven redirect-resistance end modules of the previous format and 68 privacy
modules outside the unified environment. The build record is `artefact/build/unified/`.

## Relayer landing (1 December 2026, branch codex/landing-20261201)

The selection now also reads the soundness x24 closure (6af2f8d9632), the privacy v2 carry (b369aef260b) and the fund v3 manifest (0ae4e66df97), replacing the source of any module they name; the twelve emitted modules come from the stage-8 pin (e56c8f396a8) only. 7,761 sources (7,670 before; 91 new, 935 changed or moved). `SUPERSEDED-20261201.tsv` lists every changed or new module, `LANDING-LOG-20261201.tsv` the emission re-points, the 28 lane disagreements and the fund manifest corrections, `LANDING-INSTALL-20261201.tsv` the blobs added to this branch, and `tools/check_selection.py` checks the table. The build record is `../build/unified/LANDING-20261201.md`.


F2 completion (2 December 2026): the retained System-page genesis/rollover cone now selects the fund scaled-unit sources for AspisGenesisSysClauses38 and AspisGenesisSysStatement38 at c5034f26415. The fund manifest includes both System-page transaction roots; no premise is added. The incremental landing accepts all 7,816 targets, including the unchanged 48 consumers, and the fund audit is refreshed. See landing-20261201/RECORD-L1.md and its f2/ receipt directory.
