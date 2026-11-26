Carried modules compiled 53 / failed 0 / pending 7; repairs: 2 (import explicit 1, record fields 1, field-enumeration proofs 0); witness audit undetermined, nondegenerate audit undetermined; 60/110 Lean compiles; peak RSS 4,979,796 KiB, swap 0; branch tip is this checkpoint commit (source tip 0e4d1bf3b6a).

The 60-compile checkpoint has been reached. Two earlier attempts failed: the missing transitive import and the old record literal. Both were repaired under rulings A and B2 and subsequently compiled; five prerequisites and 53 of 60 carries have successful receipts. No later target has failed. REPAIRS.tsv records the complete old and new `copyPub` definitions and hashes. The record now uses the three values specified by B2. Statement headers changed: 0, comparing every theorem and lemma header in all 60 carried modules with 76fa70506e9. No hypothesis or theorem statement was changed.

Across Lean source in this checkout, the declarations whose statements explicitly mention `copyPub` (apart from its own definition) are `PTOP.ComposeCheckZero.accumulated_at11` in `lean/ComposeCheckZeroRowValue.lean` and `PTOP.ComposeCheckZero.balancedCopyPre_accumulated` in `lean/ComposeCheckZeroHelperBalanced.lean`. Neither `PTOP.ComposeReplayX.compose_finalW_self_check_zero_witness` nor `PTOP.ComposeCheckZero.exists_nondegenerate_validCov_unbalanced` names `copyPub` in its statement. The reference occurs in auxiliary statements and proofs. The witness theorem quantifies over an arbitrary public record, subject to its hypotheses: `(g : Public F E (SemanticChallenges22 F) 10 64 22)`; it does not fix a particular `g`.

The five prerequisites and their origins appear in CARRY-PREREQ.tsv. The manifest-selected copies supply the previously identified same-name bindings. The old read-only DROPPED-STATUS.tsv is retained. The addendum manifests are provisional pending the remaining compiles and audits.

The two headline roots are lean/ComposeCheckZeroWitnessFinal.lean and lean/ComposeCheckZeroNonzero.lean. Their audits have not yet been run and comparison with old outputs is undetermined. LEAN_PATH order is the fresh job objects; rootswitch emission objects; rootswitch layout objects; unified base objects; unified certificate objects; Cli, batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient, plausible and Mathlib; then the pinned Aeneas library objects. The selected manifest supplies source bindings and this path order resolves the known repository-wide duplicate names. Source closure check at 16b121807a0, before the B2 edit, for the two headline roots and lean/ComposeCheckZeroNumeric.lean returned exit 3:

```text
commit 16b121807a0: roots 3, closure modules found 2116
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 1429
```

LEDGER.tsv records target, status, time, peak RSS, swap, source revision and source hash for each invocation. Each Lean invocation used `turn.sh; systemd-run --user --scope MemoryHigh=5G MemoryMax=6G MemorySwapMax=0 lake env lean -j1 -M5000 -DElab.async=false`; free space was checked against 62 GiB before admission and before each compile. The new serial controller used 1G/2G and swap cap 0; it exited 60 at the required checkpoint. No full manifest replay or security result is claimed. The target is not yet established.

CHAIN: CONTINUE
