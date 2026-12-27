# Lean sources, manifests and theorem audits

The files in `proofs/v2/replay` index the Lean 4 declarations, package selections and compilation receipts of the base 2,788-module release manifest; the full 2,829-module V2-PIN-7 replay built on top of this manifest is recorded in [PIN7CLOSE.md](../PIN7CLOSE.md) and [`pin7close/clean/`](../pin7close/clean/). [HEADLINES.tsv](HEADLINES.tsv) catalogues 367 Lean declarations by module, name and source path, while [SELECTION-RELEASE.tsv](SELECTION-RELEASE.tsv) maps the public headline theorems and separate-environment proofs to both their repository source hash and their staged compilation hash (for example, after staging adjusts imports in the note-conservation proof).

[SELECTION-V2.tsv](SELECTION-V2.tsv) records the dependency order of 2,272 modules in the main source tree alongside 11 toolchain and library pins and four binary fixtures, and [SELECTION-COUPLING.tsv](SELECTION-COUPLING.tsv) lists earlier coupling variants that share declaration names. Because the [release replay driver](../release1/replay.sh) builds composed-theorem dependencies in isolated stages, some source modules compile in more than one stage; all [2,788 compilation receipts](../release1/results-main/runs-release1.tsv) record the package, module, source digest, wall time, peak memory and zero-swap status of every compilation.

From the repository root, run the two manifest checkers:

```sh
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

The first command checks every source digest, declaration entry and package selection (and with `--staged-src "$WORK/main/src"` recomputes the main selection directly from staged Lean imports). The second command cross-checks every `.lean` theorem link in the public documents against the [focused audits](../release1/results-main/headlines.tsv) and verifies that all 181 audited base declarations use only the 86 names recorded by the [release replay](../MAINCAND.md#lean-replay).
