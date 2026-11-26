MISSING source closure: 2; carried modules compiled 0 / failed 0 / pending 60; repairs 0; both audits not run (equality undetermined); compiles used 0/40; peak RSS and swap not applicable; branch tip is this report commit (source/tool tip b70865c3a68).

The branch starts at 2386ed90486. Comparing the self-check job from the parent of 527f6af9ee6 through 76fa70506e9 shows 60 added Lean modules and no edited Lean module. All 60 are byte-identical to that old tip; none occurs by module or path in any of the three -66 manifests. CARRY.tsv contains source hashes and direct imports. MANIFEST-ADD-66.tsv follows the six-column unified format and selects the carry source commit 35b448e717ea25caf29cf08fcbed15aa456e22f0; ORDER-ADD-66.tsv gives a valid dependency order after the unified order. No existing manifest was changed. REPAIRS.tsv is empty.

A lead ruling is needed before a compile. ComposeCheckZeroCore and ComposeCheckZeroProbe import ComposeFinalWu, and ComposeCheckZeroNumeric imports AspisPrivacyCertificate63n. These are the only three carry modules without a carry-module predecessor; every other carry module transitively depends on at least one of them. Both imports are absent from this branch and from the three -66 manifests. Both existed before the self-check job, so the instruction to bring over only Lean files added by that job excludes them. The binding closure rule requires imported non-library source in this branch before compiling and says to vendor missing branch sources. The two instructions cannot both be satisfied without a ruling. No Lean job was launched against missing source. The old sources are at lean/ComposeFinalWu.lean (last pre-job revision 66e4b09d2dc840381e47b3c181a2f6ef597a207e, SHA-256 fd7a73d4e1738913274b02f36031ac82f798b31c723ae3a71d9e3d882d345936) and lean/AspisPrivacyCertificate63n.lean (last pre-job revision eece76af3904af8f3f3572783a13711a72cf2a8f, SHA-256 6c94f1f8f520a1b6c23a55dcb258a8cba554e97d620bffecfbbd6a85b7c830f0), both also present at old tip 76fa70506e9. Their own transitive closure and compatibility with the new-format selection remain to be checked if inclusion is authorized.

Closure check on source/tool commit b70865c3a68, with headline roots lean/ComposeCheckZeroWitnessFinal.lean and lean/ComposeCheckZeroNonzero.lean plus the independent numeric entry point lean/ComposeCheckZeroNumeric.lean, exited 3:

```text
commit b70865c3a68: roots 3, closure modules found 2048
MISSING from the commit: 2
AMBIGUOUS (more than one copy): 1429
```

The missing bindings are the two listed above. Ambiguities require the selection and ordered paths to resolve; this is not a source-closure receipt. No new-format #check or #print axioms ran for PTOP.ComposeReplayX.compose_finalW_self_check_zero_witness or PTOP.ComposeCheckZero.exists_nondegenerate_validCov_unbalanced; statement and axiom comparisons are undetermined. The old witness ledger records the first theorem's axiom union as Quot.sound, choice and propext, but that is not a new-format audit.

The intended path order for focused work is this job's fresh objects, the rootswitch emission objects, the rootswitch layout objects, unified base objects, unified certificate objects, then the pinned toolchain/Mathlib and Aeneas libraries as in rootswitch BUILD.md and emission_target.sh. No new object directory or source snapshot was created on the host. The retained target.sh is unrun and needs a source-closure and selected-object receipt preflight before use. It is not an authorization to bypass the closure requirement. Host free space was 89,246,384 KiB at the read-only check; the required pre-job check must be repeated. No resource usage is claimed for a Lean run.

DROPPED-STATUS.tsv reports all 80 recorded dropped modules. None is directly imported by any row in the three selected manifests or CARRY.tsv, so the recorded non-reachability reason holds within this enumerated direct-import graph. This does not establish a compiled closure for the carry. No selection was changed.

Next: lead to resolve whether the two pre-existing sources and any further missing closure may be included despite the carry-only instruction, and which selected bindings to use. After resolution, check complete source closure and overlay receipts, then compile in dependency order within the stated budget and run the two audits. Sixty individual targets exceed the 40-compile budget even before any repairs, so further budget or a clarified scope will also be needed. The composition target is not established.

CHAIN: BLOCKED
