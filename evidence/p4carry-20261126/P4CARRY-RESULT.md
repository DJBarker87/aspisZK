Closure 2,941 (2,173 selected, 768 carried); compiled 768 / failed 0 / blocked 0; not-carried 152; repairs i/ii/iii/iv 6/0/0/4; needs-ruling 0; new-root audits 11/11, all axioms [propext, Classical.choice, Quot.sound]; final statements recorded, source-output comparison unavailable; manifest 768 rows, closed under imports yes; phase-2 compiles 327; peak RSS 4,920,024 KiB, swap 0; tip is this report commit.

The closure starts at the eleven phase-two declarations at source revision 117e571c4ec, following the selected copy for each -66 manifest module and the carried copy otherwise. CLOSURE-2.tsv gives all bindings and imports, ORDER-2.tsv their carry order, and UNRESOLVED-2.tsv is empty. CARRY-2.tsv lists 324 phase-two modules. The 444 previously compiled carried modules in the new closure have identical source bytes at the old and new source revisions; SOURCE-DIFF-2.tsv contains no differences. No earlier failed or blocked module remains in this closure. NOT-CARRIED.tsv records 152 outside it; 151 lane-added files were removed and one base file retained. The eight historical requests in NEEDS-RULING-PHASE1.tsv no longer apply. NEEDS-RULING.tsv is empty.

Four class iv proof-only corrections update parent width 65 to 66, including one corrected before its first compile. REPAIRS.tsv preserves old and new text. The other six retained repairs make imports explicit. HEADERS-2.tsv compares all 768 files against 117e571c4ec after excluding imports and normalizing those four recorded proof edits: zero remaining non-import differences, hence zero changed statement headers. No selected manifest source was edited.

The initial phase-two walk compiled 255, failed 1 and blocked 68. Subsequent dependent walks reused successful objects; their receipts are LEDGER-2.tsv and LEDGER-2-RETRY{,2,3}.tsv. The final status is 324/324 phase-two modules compiled. The 327 attempts include three retries, within the budget of 324 plus 80. Phase-one attempts are recorded in LEDGER.tsv (567 attempts including historical work outside the corrected closure). The largest recorded peak across phase-one, phase-two and new-root audit receipts was 4,920,024 KiB; each recorded swap value was 0. Each Lean invocation used turn.sh and a scope with MemoryHigh=5G, MemoryMax=6G and MemorySwapMax=0, with a 62 GiB free-space guard. These are individual process peaks, not aggregate host RSS. No unchanged full regression was repeated.

AUDIT-2-66.tsv contains the #check and #print axioms output for all eleven roots; AUDIT-LEDGER-2.tsv records target, exit, wall time, RSS, swap, revision and source hash. Every audit exited 0 and listed [propext, Classical.choice, Quot.sound]. FINAL-STATEMENTS-66.txt contains the full new-format #check outputs for privacy_native_final69_distinct and privacy_native_wallet69_charged. The source revision's join report describes their premises, but a search of its evidence found no recorded full #check output for either declaration. Therefore whitespace-normalized equality is unavailable, not asserted.

MANIFEST-ADD-P4-66.tsv and ORDER-ADD-P4-66.tsv contain exactly the 768 carried modules, in dependency order. FAILED-P4-66.tsv is empty. The committed validate_phase2.py checked source hashes, equality of the carry set and manifest, dependency order, and every closure import edge against selected plus carried modules: 0 missing edges. IMPORT-CHECK-2.tsv is empty. The selected bindings also resolve the two duplicated names noted by the independent generic source checker.

The eleven roots all have namespace PTOP.AspisPrivacyCertificate62. Their headline source files, all present at source commit 54d0aeb4470, are: interface69 in lean/AspisPrivacyCertificate63_69ma.lean; stableGood69 and common_compatible69 in lean/AspisPrivacyCertificate63_69lz.lean; privacy_native_final69_distinct in lean/AspisPrivacyCertificate63_69mb.lean; privacy_native_wallet69_charged in lean/AspisPrivacyCertificate63_69mc.lean; native_cellOutputGood70, native_publishing_overlap70 and native_publishing_same_cell70 in lean/AspisPrivacyCertificate63_70lc.lean; native_publishing_replay_site_census70 in lean/AspisPrivacyCertificate63_70lm.lean; native_publishing_exposure_pair70 in lean/AspisPrivacyCertificate63_70ln.lean; native_stability_exposure70 in lean/AspisPrivacyCertificate63_70lo.lean. ROOTS-2.tsv maps each root to its committed audit input.

The object search order was the lane's shared fresh objects, rootswitch emission objects, rootswitch layout objects, unified base objects, unified certificate objects, available package objects in Cli/batteries/Qq/aesop/proofwidgets/importGraph/LeanSearchClient/plausible/mathlib order, then pinned Aeneas objects. Each walk used its own committed source tree and temporary root; the shared object directory contains the successful earlier targets. The audit used the same object order. Source hashes and revision of each actual compile are in the ledgers.

Independent generic closure-check on 453a7b8327d, with the eight headline files listed above, returned exit 3:

```
commit 453a7b8327d: roots 8, closure modules found 3009
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 2
    BinMerkle32Path x 2
    BinMerkleNodeCodec x 2
```

The checker traverses source copies without the selected-binding rule; the unified selection fixes both duplicate bindings, and the selected-copy closure check above has no missing or ambiguous bindings. The report-only commit following this check leaves all source and evidence bindings unchanged. The target is not established.

CHAIN: DONE
