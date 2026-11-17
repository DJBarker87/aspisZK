# Round 25 — invocation occurrence boundary, owner handoff

Status: target not yet established. This is a proposed boundary contract, not
an adopted trust row, a Lean theorem, or a strengthened realisation proved to
describe the pinned program. Stop at the new-runtime-interface boundary in
the brief. No contract or hypothesis is added to a Lean theorem.

## What is missing from the specified contracts

The missing interface is **occurrence-sensitive external execution**, between
the reached external call in the pinned emitted program and the ordered
validator invocation tree. It is not another account frame property.

* `contracts/RuntimeCpi_poolInvokeUnsignedFrame.lean:9` and
  `RuntimeCpi_poolInvokeSignedFrame.lean:9` constrain a supplied post-state
  outside the instruction's writable set, conditional on external success.
* `RuntimeCpi_poolInvokeFrame.lean:13` and `RuntimeCpi_poolFrame.lean:20`
  do the same for return-data and copied-account semantics.
* `RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo.lean:18` equates the
  opaque external with a supplied result function. The one-copy contract
  (`invokeSignedCopyOne.lean:15`) has the same shape. `copyOneState` and
  `copyOneFrame` constrain refreshed memory and its frame.
* `RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean:23` equates the
  clear/invoke/get external with a supplied function, initially with no return
  data. It does not expose a caller-side child occurrence.

None has a source occurrence, parent frame, trace cursor, `Execution21`,
`directCalls22`, or transaction as an argument. The values `post`, `execute`,
and `invoke` in these contracts are not the `Execution21.Valid` invocation
relation. There is no equation connecting them to that relation.

The exact source helpers do not supply this missing argument:
`AspisPoolHandlerExactCalls.lean:19` extracts the reached marker-creation
helper; `:70` extracts the signed settlement boundary with the literal seeds,
indices and returned copies. `AspisPoolSeedCreationTrace.lean:54` extracts
the three possible successful creation call sequences, preserving order and
intermediate runtime values. `AspisPoolSettlementPath.lean:10` extracts the
preparation/verification/settlement/write sequence. These are source call
equations. None takes a validator child tree. In the pinned Pool Funs.lean
29522–29628, the concrete runtime implementations return the same `self`
after the external. That runtime value contains no occurrence cursor.

This is a statement/dependency audit, not a new impossibility theorem about
validator behaviour. Holding all the specified result and frame interpretations
fixed while replacing the unrelated child tree leaves those contracts
unchanged. `realised_without_cpi24` still applies to the old relation whenever
its successful `SourceCall21` premise holds. No concrete successful payment
or actual validator instance is constructed here.

## Exact additional boundary clause submitted to the owner

Proposed name: **RuntimeCpi-Occurrence25**. This would extend the formal
interface of RuntimeCpi; it is not adopted by this lane. Its subject is ONE
external operation, never a whole Pool handler or a settlement predicate.

Use an operational boundary observation `Step` whose inputs are the current
validator frame identity `parent`, the next immediate-call cursor `k`, the
operation, its actual arguments, and the physical entry state. Its outputs
are the operation result, physical continuation state, immediate child-call
segment, and updated cursor. `Step` must be supplied by the validator/emission
execution correspondence, not defined to mean the equations below. A frame
identity is its occurrence path from the transaction root, not an instruction
value; equal instructions at different positions remain distinct.

The required one-step contract is:

1. A reached `invoke(ix, infos)` or `invoke_signed(ix, infos, seeds)` operation
   observes exactly one **attempt** at path `parent ++ [k]`, at that point in
   the caller's execution, and advances that parent's cursor from `k` to
   `k+1`. Its immediate-call segment is the singleton consisting of that
   attempt. It observes no other immediate child. The attempt retains the
   exact instruction, ordered account infos, unsigned/signed tag, and exact
   seed slices for a signed call. All recursive calls made by the callee
   belong below that child path, not in the parent's immediate segment.
2. On successful invocation, that attempt has a successful entered frame.
   Its entry physical state is the state immediately before the operation;
   its exit state is the callee post-state used by the existing RuntimeCpi
   refresh, writable-set and successive-call contracts. The primitive result
   is the result of that same frame. Runtime-derived signer privileges use
   these seeds and the calling program id; no signer-list/seed equality or
   CPI entry reconstruction is postulated here.
3. On invocation rejection, retain the failed attempt, result and rollback
   at the same path. Distinguish rejection before callee entry from an entered
   callee failure. A failed pre-entry attempt must not be represented as a
   successful entered callee. The validator observation supplied by the owner
   must expose attempts if the desired equality includes *all* reached
   invokes; a trace of entered frames alone is insufficient on rejection
   paths. This distinction disappears for calls in a committed successful
   terminal run because the source propagates invocation errors.
4. Each opaque copy boundary contributes precisely the singleton invocation
   attempt of its underlying invoke, followed by the specified reads and no
   further invocation attempt. The indexes and copied values are the actual
   boundary arguments and outputs. A borrow failure after a successful invoke
   retains that successful child attempt even though the wrapper returns an
   error. Form 6 contributes its single unsigned invoke attempt, with the
   existing clear/invoke/get ordering; clear/get add no child. These clauses
   apply to all seven runtime methods and form 6, rather than just settlement.
5. Sequential operational steps concatenate immediate-call segments in
   execution order and thread their cursor and physical continuation state.
   Steps with no invocation operation contribute the empty segment and do
   not advance the cursor. A source exception stops evaluation at its reached
   prefix. For a root at transaction position `ri`, `parent = [ri]` and its
   cursor starts at zero. Root position is supplied by actual transaction
   evaluation, not inferred from equality with `PaymentRun19`.

This clause contains no handler call list, terminal inputs, plan, payout,
extraction property, or probability bound. Those are to be derived by source
evaluation after this boundary exists. In particular it does not assume
`directCalls22 body = emittedHandlerCalls`, nor unique settlement attribution.
Successful attempt records can project to `Execution21.call`; rejection
projection needs the explicit attempt/entry distinction above. No proposal
to falsify actual validator traces by inserting an entered frame is made.

## Relation to already adopted RUNTIME-CUSTODY21

RUNTIME-CUSTODY21 was adopted by the owner, including the prose assertion that
the validator trace is complete and faithful. This round does **not** report
that row as unadopted or request a second assumption for the same assertion.
It can supply the validator half of the proposed interface. The extra formal
interface needed here connects a *reached pinned-emission external operation*
to a particular position in that trace, including opaque wrapper multiplicity
and rejected attempts. The existing formal frame/result contracts have no
such connection. The owner may route this as an instantiation of the adopted
row plus emission fidelity, rather than approve additional trust. This lane
does not decide that ownership by installing a new Prop containing the desired
handler conclusion. A strengthened source operational relation can be defined
without extra trust; proving it describes the supplied validator tree is the
missing step.

## Consequences and validation

No strengthened realisation is claimed, no exclusion of
`realised_without_cpi24` is claimed, and no unique indices have been derived.
There is consequently no premise-removal claim. In
`produced_settlement_without_extraction_bound23`, attribution remains inside
`settlementPayout22` (root lookup, source-root equation, child lookup, and
`SourceSettlement22`), rather than a separately named top-level hypothesis.
The before/after full `#check` and axiom audit are identical and are reproduced
with their original X20 receipt citation in P1-ACC-ROUND25-STATEMENTS.md.

P1-ACC-ROUND25-INPUTS.json freshly checks unchanged source hashes and identifies
the reused accepted receipts. No Lean source changed, no compile launched,
and no unchanged regression was rerun. The four emission hashes and X20 path
file hash were freshly checked on the host and match the brief. No new theorem
means no new theorem statement, hypotheses or axiom audit to report.

Out of scope: **native history (CAMPAIGN lane)**,
**POOL-VAULT-CONFIG21 (owner-deferred)**, and **CPI entry reconstruction**.

Next deliverable after owner resolution: instantiate the per-operation
boundary, prove the ordered source evaluator/validator correspondence using
the exact helper call sequences, then use occurrence paths to transport each
committed settlement into the indexed event. Equal source values alone must
not select a unique root among repeated calls.

Status: target not yet established.
