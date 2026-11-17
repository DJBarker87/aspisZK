# P1-ACC Round 29 — physical write occurrence boundary (proposed only)

Status: target not yet established.

Merged `origin/future-version` first, fast-forwarding to
`8fea420a157b8ffa5f22609df7a3ab290b2dfaac`. Read the round-28 lead review in
P1-ACC-20261116.md. This is the brief's **stop for a new runtime row** outcome,
not the requested physical-effects/transport theorem. No new Lean declaration,
hypothesis, runtime contract implementation, or theorem is claimed.

## First missing clause

The existing contracts suffice to identify a successful final seeded-creation
copy with a specified invocation post-state (`copyOneState`), and to describe a
checked write's bytes, owner/lamports preservation and frame (`poolWriteData`).
`terminal_writes_physical` already composes those write functions in source
order. These facts should be reused, not replaced with field-agreement premises.
The System and token callee semantics are already in the recorded RuntimeCpi
trust class (ASPIS-TRUST-ROWS-20261112.md, corrected row at line 103); absence of
a System semantics specialization from the current Lean files is not, by
itself, a reason to request a new trust class.

The missing primitive occurrence clause is different: the supplied validator
observation for a reached direct write is not identified with that write
function's physical post-state. In RuntimeCpi_occurrence25.lean:

- `Operation.silent result after` supplies `after` without constraining its
  account state. `Conforms` merely copies it into the observation.
- `Operation` has no write constructor retaining account/start/stop/bytes.
- `Reads` constrains neither a write nor a physical account state; it is supplied
  observation data.

In AspisPoolLoggedRuntime28.lean, `CallRecord` and `logged` cover the seven
invoking runtime methods only. Direct `write_account_data_v1` calls have no
record. Consequently, reading a write effect from a `CallRecord` is impossible:
the successful source write equation can be recovered separately by existing
source theorems, but its physical occurrence is not in that log.
`RuntimeCpi.children28`, even if granted for an appropriately complete log,
compares children and cannot constrain an intervening or trailing non-CPI atom.
It is also still unadopted, with the round-28 verifier-host limitation.

## Exact proposed primitive clause: RuntimePersistence-WriteOccurrence29

Proposal for the owner only; **not adopted or assumed here**. This adds a
physical-occurrence clause to the AccountWriteBoundary/RuntimePersistence
interface, not a theorem about an Aspis handler. It does not assert marker size,
owner priority, a token delta, a handler call list or a security invariant.

Use the existing `Occurrence25.State`, `Observation`, and `Outcome`. Supply,
independently from validator/source execution, the following two relations:

```text
ReachedSuccessfulWrite : List Nat -> Nat -> AccountInfo -> Usize -> Usize ->
  Slice U8 -> Occurrence25.State -> Prop
WriteStep : List Nat -> Nat -> AccountInfo -> Usize -> Usize -> Slice U8 ->
  Occurrence25.State -> Occurrence25.Observation -> Prop
```

`ReachedSuccessfulWrite parent k account start stop bytes before` denotes an
actual reached boundary occurrence which returned `Ok ()`; it is not defined
as existence of a `WriteStep`, nor as satisfaction of the formula below. `k` is
the current immediate-CPI cursor. It is not a write index. These relations must
be tied to actual execution, not chosen as synthetic satisfiers.

For the same `writePost : WriteDataPostState` used by
`AspisContracts.AccountWriteBoundary.poolWriteData writePost`, the proposed row
is exactly the conjunction of:

```text
(forall parent k account start stop bytes before,
  ReachedSuccessfulWrite parent k account start stop bytes before <->
    exists out, WriteStep parent k account start stop bytes before out)

and

(forall parent k account start stop bytes before out,
  WriteStep parent k account start stop bytes before out ->
    account_write.write_account_data_v1 account start stop bytes =
      .ok (.Ok ()) and
    out.result = .ok .unit and
    out.after.accounts =
      writePost account start stop bytes before.accounts and
    out.after.returnData = before.returnData and
    out.segment = [] and out.cursor = k and out.actions = [])
```

Here all account, scalar and slice types and the write function are the pinned
AspisX2 types/names; `parent : List Nat`, `k : Nat`. Equality of `accounts` is
pointwise equality of the complete physical state, not just copied bytes. The
successful-only domain is explicit because the requested theorem concerns a
committed successful root. This proposal makes no assertion about a failed
borrow, an outer Aeneas abort, or divergence. Those cases require separate
clauses before use on a rejected prefix. Range/size/borrow obligations remain
caller proofs; they are not inserted into this row as assumed conclusions.

Existing `poolWriteData` then supplies the byte replacement, length preservation
at checked bounds, owner/lamports preservation, and other-account frame at THAT
occurrence. No second byte-copy semantics is introduced. The source proof must
still construct the exact reached write occurrences and their source order,
combine them with invoke occurrences, and identify the resulting physical
continuation with the selected validator root's body endpoints. In particular,
this proposed primitive clause alone does not rule out an extra unconstrained
silent transition. Exhaustive source-operation coverage and account-preserving
pure steps must be proved in that bridge, rather than assumed as a whole-handler
runtime row. This proposal is deliberately not claimed sufficient by itself.

## Why no transport or exclusion is claimed

`SourceCall21` identifies source arguments and result, not physical endpoints.
`Execution21.Valid` allows an atom whenever the supplied `atom` relation does.
`Thread21` correctly makes a root's actual exit the next root's entry, but does
not identify that exit with the source write functions. Thus the transaction
threading lemma cannot repair the missing primitive link.

The unchanged `terminal_source_size_countermodel` remains valid for its stated
open `atom`/`invoke` interpretation. No claim is made that it is an actual
validator execution, or that the countermodel also satisfies an unstated
source/physical bridge. An immediate-child equality cannot alone exclude a
trailing atom: replacing a body `b` with `.seq b (.atom b.post a)` preserves its
immediate calls, has matching internal endpoints, and changes its post-state to
`a` under the open atom interpretation. This is a structural inspection of the
existing definitions, not a newly compiled countermodel theorem. Per-CPI copy
facts do not constrain such an atom. No arbitrary 209-byte state is substituted
for the real runtime.

## Validation and handoff

P1-ACC-ROUND29-REUSE.json freshly hashes twelve unchanged inspected modules,
checks equality with the merged source, and cites successful historical compile
receipts with the same hashes. In particular it cites round-28 runtime-3,
terminal-1 and children-2; round-27's bridge obstruction; the existing physical
write module; and STATE-ROUND3-COMPILES.json for the size finding. Their recorded
axioms and resource measurements remain historical evidence; none is presented
as a fresh compile. There is no new top theorem, so a new full statement/axioms
print or compile receipt is not applicable. No full regression was repeated.
No host compile was launched. The host HOLD check reported absent during
inspection; no resource scope or reservation was needed. No emission, Rust,
Aeneas, model definition, key or account was modified. No trust row was adopted.

`review_landing.py` is run against this documentation-only landing and recorded
in P1-ACC-ROUND29-LANDING.json. The next action belongs to the owner: decide the
primitive write-occurrence clause above. After that, the next proof deliverable
is the source-derived physical operation sequence and its root-endpoint bridge,
followed by the requested per-operation effects and next-instruction transport.
Do not treat the proposed clause as proof of that bridge.

Out of scope: **STATE invariants themselves**, **native history**, and
**POOL-VAULT-CONFIG21**. Verifier-host logging remains the separate round-30
item named by the lead; it is not a substitute for this direct-write issue.

Status: target not yet established.
