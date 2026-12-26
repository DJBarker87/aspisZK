# Lean sources and theorems

[HEADLINES.tsv](HEADLINES.tsv) lists 367 declarations by module, name and source. The [release selection](SELECTION-RELEASE.tsv) identifies the packages for the public theorems and for the proofs that require separate Lean environments. Each row records the hash of the source in the repository and the hash after staging. For example, the staging script adapts the imports in the note conservation proof before Lean reads the file.

[SELECTION-V2.tsv](SELECTION-V2.tsv) gives the import order for 2,272 modules of the main source tree, together with 11 toolchain and library pins and four binary fixtures. [SELECTION-COUPLING.tsv](SELECTION-COUPLING.tsv) lists the older coupling variants separately because several variants define the same Lean names. The [release driver](../release1/replay.sh) builds the dependencies of the composed theorems in stages, so some source modules have more than one compilation receipt. The [2,788 receipts](../release1/results-main/runs-release1.tsv) identify each compilation by package, module and source digest.

From the repository root, run

```sh
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

The first command checks the source hashes, declarations and package selections. With `--staged-src "$WORK/main/src"` it recomputes the main selection from the staged Lean imports. The second command checks the theorem links in the public documents, the [focused audits](../release1/results-main/headlines.tsv) and the axiom sets from the [release replay](../MAINCAND.md#lean-replay).
