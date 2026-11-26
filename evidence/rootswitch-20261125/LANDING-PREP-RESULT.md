MISSING closure: 4; hash check equal / different: 7 / 0; privacy-only files: 5; preflight found / missing / different: 1655 / 1918 / 0; source branch tip: 13327bf3db1.

The landing branch is `codex/pv-landing-20261126`, based on soundness tip `88ad6b0386d`. The first line identifies the source and recipe commit tested; the report commit necessarily follows it. The four layout roots and three soundness-patched unified modules match the recorded privacy walk. `HASH-CHECK.tsv` also lists 1,923 unified source paths absent from the soundness tip. These absences are not hash mismatches. The five switched privacy-only files are listed in `LANDING-CHANGES.tsv`; their bytes match `236d308faed`. The client-emission edit removes the old copied attachment because the item-29 emission supplies those declarations. `CONE-COMPARISON.md` compares the empty soundness privacy table with the four layout edits and the emission edit.

The three new manifests retain the previous manifests and orders, switch the seven shared rows, five privacy rows and four ProverAspis rows, and name the item-29 union-src. `SELECTION-REQUEST.md` gives old and new selection fields, with revisions checked against their git objects. The runner uses those manifest source paths, accepts an output containing only launcher/runner files, skips a package only if the object index has no entries for it, and obtains Lean from `TOOLCHAIN_ROOT/bin/lean`. The direct source preflight ran against a synthetic tree extracted exclusively from commit `7cf86da1d83`; it exited 1. `LANDING-PREFLIGHT.tsv` lists the 1,918 missing modules. The subsequent commit only records that result and adjusts runner output-directory handling and documentation; no manifest or source path changed.

Closure check on the source and recipe commit, for the five changed privacy files:

```
commit 13327bf3db1: roots 5, closure modules found 5
MISSING from the commit: 4
AMBIGUOUS (more than one copy): 0
```

The missing immediate imports are `CompilerRowClient28g`, `ComposeFactor33P`, `HonestPrefix`, and `HonestPrelude`. This pass makes no new theorem or compile claim; Lean and all proof work were not run. The earlier scratch-walk results remain the separate records in this directory.

LEAD RULING REQUIRED: the requested soundness-based branch plus only the five changed privacy source files lacks 1,918 source paths needed by the requested complete preflight, including the item-29 emission sources. The specified source inclusion restriction and complete source-closure requirement cannot both be met with the current base. Choose whether to include the missing selected baseline sources and emission sources from the artefact and privacy commits, or supply a combined base and revise the branch-base constraint. The non-P bindings in `UNSELECTED.tsv` remain LEAD TO CONFIRM. The incomplete branch is not ready to land.

Tool record, nothing proved.
