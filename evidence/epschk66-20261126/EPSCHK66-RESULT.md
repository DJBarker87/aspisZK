Carried modules compiled 59 / failed 1; prerequisites compiled 5 / failed 0; repairs 3 (import explicit 1, record fields 1, field-enumeration proofs 0, length proof 1, elaboration annotation 0); witness audit check unavailable / axioms equal, nondegenerate audit check unavailable / axioms equal; compiles 70/110; peak RSS 4,979,796 KiB; swap 0; branch tip is this report commit (source tip f5b2c3f811c).

The dedicated new-format #check and #print axioms runs both exited 0. AUDIT-66.tsv contains their complete whitespace-normalized check output and both axiom lists. The old branch's recorded outputs do not contain either dedicated #check text, so check equality is unavailable, not yes or no. There is no basis to identify a differing token. The old j123 individual witness axiom list and old j075 individual nondegenerate axiom list, retrieved from their original receipts, each contain propext, choice, Quot.sound; each matches the new result (Lean prints Classical.choice in the dedicated audit). The old j075 ledger reported the seven-declaration union, but the individual output was also retained in its receipt.

ComposeCheckZeroPrefixLengths now compiles: extra_kind_not_short unfolds extraKind35 and length35, splits the Boolean expand source, and uses simp and omega; its statement is unchanged. Selected lengths are statement P, precommit 112+P, maskSeed 182, sourceSeed 184, attemptBinding 280, dSeed 110, expand 79 or 83, and salt 138. Subject to the existing P ≠ 33 and P ≠ 39 hypotheses, none hits either value. ComposeCheckZeroC1Lengths also compiles. Both printed axioms are propext, choice and Quot.sound. REPAIRS.tsv records the proof-only repair.

ComposeCheckZeroOracleFinding remains failed. At PTOP.ComposeCheckZero.exists_validCov_sampled_helperSum_suffix, Lean reports `failed to synthesize instance of type class Field ℕ` at `(∀ U ch, offCubeTerminal U (List.replicate 10 2) ch ≠ 0)`. The unconstrained occurrence defaults the numeral's carrier to Nat before a Field instance can be synthesized. The carried ComposeCheckZeroNonzero defines offCubeTerminal polymorphically over its field F and is byte-identical to the old source; no changed carrier or instance in a selected module has been established as the cause. The old report calls this declaration prepared, not compiled, and the old branch contains no recorded elaborated statement for it. Therefore the requested equality condition for an elaboration annotation cannot be checked and no annotation was made. Neither headline's selected import closure includes ComposeCheckZeroOracleFinding. FAILED-66.tsv records the failure.

The five prerequisites and their origins appear in CARRY-PREREQ.tsv. MANIFEST-ADD-66.tsv and ORDER-ADD-66.tsv list exactly 59 successful carries and five successful prerequisites; the failure is excluded. DROPPED-STATUS.tsv is retained. The earlier record fields repair follows lead ruling B2; the explicit import repair follows ruling A. The old and new definitions are in REPAIRS.tsv. Statement headers changed: 0, excluding no statements for the proof-only repair, whose header remains identical.

The declarations whose statements mention copyPub are PTOP.ComposeCheckZero.accumulated_at11 in lean/ComposeCheckZeroRowValue.lean and PTOP.ComposeCheckZero.balancedCopyPre_accumulated in lean/ComposeCheckZeroHelperBalanced.lean. Neither headline statement mentions copyPub. The witness statement quantifies over an arbitrary public record: `(g : Public F E (SemanticChallenges22 F) 10 64 22)`.

The two headline roots are lean/ComposeCheckZeroWitnessFinal.lean and lean/ComposeCheckZeroNonzero.lean, compiled from source revision 0e4d1bf3b6a. LEAN_PATH order is fresh job objects; rootswitch emission objects; rootswitch layout objects; unified base objects; unified certificate objects; Cli, batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient, plausible and Mathlib; then pinned Aeneas library objects. The selected manifest supplies source bindings and this path order resolves the known duplicate names. Source closure check at f5b2c3f811c, whose Lean sources match this report commit, returned exit 3:

```text
commit f5b2c3f811c: roots 2, closure modules found 2050
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 1429
```

LEDGER.tsv records each Lean invocation, exit, time, peak RSS, swap, source revision and hash. Each used turn.sh and a MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0 scope with `lake env lean -j1 -M5000 -DElab.async=false`; free space was checked against 62 GiB before admission and compile. The largest reported peak is 4,979,796 KiB and all swaps are zero. No complete manifest replay was run. The target is not yet established.

A lead decision or the missing old elaborated #check records are needed to complete the required statement comparisons; the missing old elaborated oracle statement also prevents the permitted annotation comparison.

CHAIN: BLOCKED
