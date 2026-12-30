# Lean sources, manifests and theorem audits

The files in `proofs/v2/replay` index the Lean 4 declarations, package selections and compilation receipts of the complete 3,251-module V2-PIN-9 clean-room replay ([REPLAY9.md](../REPLAY9.md)), the preceding V2-PIN-8 replay ([REPLAY8.md](../REPLAY8.md)) and the base 2,788-module release manifest underneath them.

For V2-PIN-9, [SELECTION-PIN9.tsv](SELECTION-PIN9.tsv) records all 3,251 closure modules (all 2,829 V2-PIN-7 modules from [PIN7CLOSE.md](../PIN7CLOSE.md) plus `Cost3`, `b3model`, `Rank5`, the staged V2-PIN-9 translations, `AspisTree16`, `nkmodel`, `nkwallet`, `nkrefine` and all 33 `complete9` modules), [HEADLINES-PIN9.tsv](HEADLINES-PIN9.tsv) catalogues all 46 V2-PIN-7, V2-PIN-9 and `complete9` headline declarations audited by [AuditPin9.lean](AuditPin9.lean), and [runs-pin9.tsv](runs-pin9.tsv), [axioms-pin9.tsv](axioms-pin9.tsv) and [SUMMARY-pin9.txt](SUMMARY-pin9.txt) record all 3,255 compilation receipts (exit 0, 6,958.47 seconds elapsed, 6.82 GiB peak RSS, zero swap) and all 236 audited declaration axiom sets (exact 86/86 match against [axioms-pin6.tsv](../auditfix/axioms-pin6.tsv), zero extra axioms). The replay driver is [replay_pin9.py](replay_pin9.py) and its receipt verifier is [collect_pin9.py](collect_pin9.py).

For the base release layer, [HEADLINES.tsv](HEADLINES.tsv) catalogues 367 base Lean declarations, [SELECTION-RELEASE.tsv](SELECTION-RELEASE.tsv) maps public base headline theorems to their repository and staged hashes, and [SELECTION-V2.tsv](SELECTION-V2.tsv) records the base dependency order alongside [runs-release1.tsv](../release1/results-main/runs-release1.tsv).

From the repository root, run the two manifest checkers:

```sh
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

The first command verifies all 3,251 module entries in `SELECTION-PIN9.tsv`, all 291 repository-backed file SHA-256 digests, all 2,829 PIN-7 module digests and all 46 `HEADLINES-PIN9.tsv` entries against `AuditPin9.lean`. The second command cross-checks every `.lean#L...` theorem link in the public documents (`README.md`, `REVIEWERS.md`, `TRUST.md`, `docs/COVERAGE.md`) against the focused base audits, the 228-declaration V2-PIN-8 audit and the 236-declaration V2-PIN-9 axiom audit, confirming that every audited declaration stays within the exact 86-name baseline.
