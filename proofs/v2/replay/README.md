# Lean sources, manifests and theorem audits

The files in `proofs/v2/replay` index the Lean 4 declarations, package selections and compilation receipts of both the complete 3,208-module V2-PIN-8 clean-room replay ([REPLAY8.md](../REPLAY8.md)) and the base 2,788-module release manifest underneath it.

For V2-PIN-8, [SELECTION-PIN8.tsv](SELECTION-PIN8.tsv) records all 3,208 closure modules (all 2,829 V2-PIN-7 modules from [PIN7CLOSE.md](../PIN7CLOSE.md) plus `Cost3`, `b3model`, `Rank5`, the staged V2-PIN-8 translations, `AspisTree16`, `nkmodel`, `nkwallet` and `nkrefine`), [HEADLINES-PIN8.tsv](HEADLINES-PIN8.tsv) catalogues all 38 V2-PIN-7 and V2-PIN-8 headline declarations audited by [AuditPin8.lean](AuditPin8.lean), and [runs-pin8.tsv](runs-pin8.tsv), [axioms-pin8.tsv](axioms-pin8.tsv) and [SUMMARY-pin8.txt](SUMMARY-pin8.txt) record all 3,212 compilation receipts (exit 0, 6,654.53 seconds elapsed, 6.84 GiB peak RSS, zero swap) and all 228 audited declaration axiom sets (exact 86/86 match against [axioms-pin6.tsv](../auditfix/axioms-pin6.tsv), zero extra axioms). The replay driver is [replay_pin8.py](replay_pin8.py) and its receipt verifier is [collect_pin8.py](collect_pin8.py).

For the base release layer, [HEADLINES.tsv](HEADLINES.tsv) catalogues 367 base Lean declarations, [SELECTION-RELEASE.tsv](SELECTION-RELEASE.tsv) maps public base headline theorems to their repository and staged hashes, and [SELECTION-V2.tsv](SELECTION-V2.tsv) records the base dependency order alongside [runs-release1.tsv](../release1/results-main/runs-release1.tsv).

From the repository root, run the two manifest checkers:

```sh
python3 -B proofs/v2/replay/build_manifest.py --check
python3 -B proofs/v2/replay/check_main.py
```

The first command verifies all 3,208 module entries in `SELECTION-PIN8.tsv`, all 248 repository-backed file SHA-256 digests, all 2,829 PIN-7 module digests and all 38 `HEADLINES-PIN8.tsv` entries against `AuditPin8.lean`. The second command cross-checks every `.lean#L...` theorem link in the public documents (`README.md`, `REVIEWERS.md`, `TRUST.md`, `docs/COVERAGE.md`) against both the focused base audits and the 228-declaration V2-PIN-8 axiom audit, confirming that every audited declaration stays within the exact 86-name baseline.
