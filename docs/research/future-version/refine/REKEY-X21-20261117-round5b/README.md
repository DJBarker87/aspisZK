# REKEY-X21 round 5b — FixedIds

Status: target not yet established.

Merged `origin/future-version` before editing (baseline is recorded in
SIGNATURES.json). Read the host ruling, preserved in HOST-RULING.md. The narrow
binder exception is applied in place. No emitted Lean, Rust, model, toolchain,
key, or resource limit changed. Pre-R3A sources and their X20 receipts remain
in history.

The SDK source and adopted SdkAddressDerivation row attribution are the same
as round 5's PINNED-SDK-SOURCE.txt and AXIOMS.json. The old successful-only
projection is superseded by the contract in
`contracts/SdkAddressDerivation_poolFindCreate.lean`. `search` starts at 255,
tries the current bump, and decreases through 1 only after InvalidSeeds.
At zero it aborts without invoking create. A different SDK error aborts;
exhaustion is `Result.fail .panic`, never a returned key/bump. This models
find's panic and try_find/syscall failure as handler failure. Underlying
create computations retain their own failure/nonreturning behavior.
`findCreateRelation` includes equality to this search and the successful
find/create consistency projection. `poolFindCreate` instantiates it for
arbitrary two seed slices and a program, appending the singleton bump for
create. It does not prove SHA-256 or syscall fidelity.

`unit_satisfier` is the non-vacuity witness: create succeeds, and find returns
the address at bump 255. `unit_violator` rejects the returning-find / failing-
create interpretation, also using bump 255. Both have no hypotheses. Their
complete statements and definitions are in the contract source; both are
audited with `#print axioms`. These are interpretation theorems, not proofs
that the opaque SDK externals satisfy their contract.

## Authorized statement changes

For each of the 12 affected declarations in 11 files, SIGNATURES.json lists
its full before/after signature, old/new file SHA256, and unchanged sibling
declarations. SIGNATURE-DIFF.patch contains only this added binder:

```lean
(findCreate : AspisContracts.SdkAddressDerivation.poolFindCreate)
```

**STATEMENT CHANGE: added premise: contract of the adopted
SdkAddressDerivation row (find/create), forced by R3A's canonical bump
derivation.** Each file is a proof-only re-key repair for the 25693841f3e Pool
emission, subject to this explicit authorized statement change. Every other
signature byte is unchanged. EXTRACT-SIGNATURES.py checks this mechanically.
There is no other binder, hidden section parameter, conclusion weakening,
or limit increase. The witness above establishes consistency of the contract
on an explicit returning interpretation; the real SDK contract remains
assumed, not discharged.

`authority_check_stored_address` now extracts the canonical find result,
uses the emitted acceptance checks to identify the authority key and stored
bump, and applies find/create consistency. `identity_plan_fixed_keys` uses it
to authenticate the fixed directory's authority. The remaining ten changes
propagate this premise through the existing local identity-planning,
settlement, handler, and payment-process trace theorems. Their conclusions
are unchanged; full statements, every retained hypothesis, and exact theorem
names are in SIGNATURES.json and the source at the listed locations.
All existing hypotheses retain their previous caller/runtime/library
justifications. The only added hypothesis is the named adopted external
contract, authorized by HOST-RULING.md. Directory policy, runtime visibility,
frame, decode/verification contracts, source trace premises, and deployment
binding obligations are not discharged by this repair.

## Validation

CLOSURE.json records the complete transitive importer closure rooted at the
contract and FixedIds, computed from all committed refinement import lines.
It has 29 modules: the contract, FixedIds, and 27 importers. COMPILES.json
contains the final clean compile and all-owned-definition/theorem axioms
audit for every module, with exact commands, source revision/hash, LEAN_PATH,
HOLD absence, scope admission, exit, wall time, peak RSS, swap and raw logs.
RESOURCE-TABLE.md gives per-module resource totals. Existing accepted X21
dependencies outside this affected closure were reused by reference. No full
manifest regression or unrelated runtime suite was run.

All compiles used one lane scope at a time with MemoryHigh 6 GiB,
MemoryMax 8 GiB, MemorySwapMax 0, and Lean `-j1 -M7000 -DElab.async=false`.
The overlay is `W/p0/rekey/objs-x21`, before the sealed X21 joint emission;
no retired X20 Pool/verifier or pre-correction objects are on the path.
The X20 Aeneas library root is retained by the X21 environment of record.

Per-attempt records retain the failed source candidates and failures:
initial witness simplification unfolded the recursive search; replacements
used one search equation and the existing monadic return lemma. Bump-check
extraction first needed Boolean-to-value equality and then scalar
extensionality. One physical-settlement call omitted the explicit premise
across a line break and was corrected. Dependent FixedIds launches after the
first three failed contract attempts reported a missing contract object;
they are not evidence of theorem failure. The final STATE importer first lacked its previously accepted STATE object
root. Its 25 unchanged source/object hashes were verified against the accepted
STATE receipts; the root was added by reference after this lane overlay and
before the sealed joint root. Only that importer was rerun on the corrected
path. FINAL-GUARD.json verifies all 29 final source/object pairs, sealed
program objects, and the 25 reused STATE dependencies.

No attempt failed from memory
pressure; no limit was raised or unchanged failed job retried.

AXIOMS.json lists every final external axiom with its exact sealed-emission
location and adopted trust row, reusing the committed X21 attribution maps.
No non-emission axiom, sorryAx, or reduction oracle occurs in accepted logs.
Failed elaboration outputs are retained only as failed-attempt evidence.
Controller shorthand revision labels are retained separately; the collector
matches every source hash to an exact committed source revision.

## Scope and handoff

Established: conditional fixed-directory key authentication and its existing
local source/handler/payment trace consequences survive R3A on X21 with the
one authorized SDK contract premise. The contract, returning satisfier,
violator, FixedIds and every importer have clean same-landing receipts.
No unconditional real-SDK or composed-security result follows. The remaining
blockers are the real external contract discharge and existing caller,
runtime and frozen-artifact/security joins. Next deliverable: lead acceptance
of these receipts and the explicit statement changes.

Status: target not yet established.

Landing review at `ab3ee58afad` exited 0. It found all 12 changed Lean sources
with matching clean X21 receipts, no incomplete-proof axiom in a successful
entry, no unsound construct or raised limit, and no changes outside the
permitted record/source directories. LANDING-REVIEW.json preserves the exact
command, tool hash and output. X20-only credit is intentionally superseded by
the sealed X21 cutover.

Remaining blocker: the real external SDK contract and existing caller,
runtime and frozen-deployment obligations remain conditional. Next concrete
deliverable: lead review/landing of this repair, then the outstanding composed
release obligations. No composed security target is established here.

Status: target not yet established.
