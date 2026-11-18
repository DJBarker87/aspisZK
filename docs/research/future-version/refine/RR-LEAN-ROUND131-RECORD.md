# Round131 — STOP on the requested HiddenLabelQuery counting kernel

Merged origin/future-version FIRST: fast-forward cd0ea4a631f to d000e913643,
exit 0. Read /Users/dominic/ZK/AGENTS.md in full, its security sections 1–8,
Round55's original thirteen obligations and the full Round130 lead ruling at
RR-LEAN-ROUND21.md:7863. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e. X20 environment, lane p0/rr.
New files only except the expressly authorized Round131 master-record append.
No Rust, emission, existing event or model definition was edited.

## Finding and scope

The requested statement “per non-honest read ... input contains a given hidden
label ... <= 1/2^256” is false for byte-window containment. Even an independent,
uniform 256-bit label has probability at least 2/2^256 of appearing in the
single fixed 64-byte query `bytes a ++ bytes b`, for distinct a,b. Here Q_H=1,
Q_S=0 and B=1. There is no earlier query, publication or parent-cache event.
Stopping at the first such read retains its bad-event marker and does not
remove either candidate window. Two aligned windows alone suffice; allowing
other offsets can only increase the event.

The compiled theorem `two_window_bound_false` negates precisely the requested
one-read RHS for this inventory and event. Its only explicit precondition is
a != b, a freely chosen pair of distinct guesses, not a cryptographic
assumption. The argument uses the exact State cardinality 2^256, derived from
the model definition. No independence hypothesis is installed: the probability
space is explicitly `mean` over State, and the query is a constant.

A second symbolic example concatenates every State encoding. It is a finite
list and is never concretely generated or normalized. Its one-read event mass
is 1. `stopped_prefix_transport` instantiates Round128.HiddenHistoryTransport
on the constant pre-read transcript and proves its full test identity. Both
control and coverage are constructed with `.done`, not assumed. Transport
therefore does not imply the proposed counting kernel even where it holds.
This is a model per-read counterexample, not an accepted-forgery construction,
not a full pinned-client execution counterexample, and not a proof that every
possible corrected epsilon12 theorem is false.

The requested bound is not silently changed. A valid counting argument would
need a proved bound on the number of distinct eligible 32-byte windows per
read, or different query accounting/event semantics. With R candidate windows,
the elementary uniform-label union bound charges R/2^256; neither a concrete
campaign attachment nor a corrected epsilon12 is claimed here. The two-window
example needs only 64 bytes, so an unspecified finite input-size limit does
not rescue the coefficient one.

## Before/after and deliverable accounting

BEFORE (unchanged): `Round64.MissingLabelSHA2 D z` is the label-window arm union
`Round56.Semantic D z (fun p _ kind v id t => Round64.PreimageAt D z p kind v id t)`.
The latter uses `UnseenPreimage calls reads address l`, namely
`l.address = address ∧ (address,l.label) ∈ reads ∧ ¬ KnownLabel calls l.instanceId l.label`.

PROPOSED AFTER (new definition only): `Round131.HiddenLabelQuery reads honest shown`
means an adversary/sampler read at index k contains a literal 32-byte window
of a label in the honest inventory at k and absent from the shown inventory
at k. The inventories are data arguments, not an assumed entropy law or a
structure containing a target conclusion. No existing event is replaced.

Item (1): definition written; old-arm inclusion NOT proved, so no generalisation
claim is made. Its attachment would also need to specify honest/shown inventories
and terminal read origins. In particular the old material test concerns a
salted input whose ANSWER is l.label, whereas the new event concerns an INPUT
window. These are different tests; no automatic identification is asserted.
Item (2): STOP on the named per-read probability obligation, with the compiled
counterexample above. Only the constant stopped-prefix transport example is
proved; the complete chronological stopped game and its source coverage are
NOT constructed. The contrary probability bound is not assumed or advertised.
Item (3): honest-build descent remains UNPROVED in this round; Round80's
chronology result is retained, not promoted to a build-association theorem.
Item (4): not attempted after the item (2) STOP; epsilon12 remains open.
This round is a diagnostic partial landing, not the requested (1)–(3) closure.

## Exact claims and hypotheses

All full statements and file:line references are in
RR-LEAN-ROUND131-STATEMENTS.md (same source SHA below).

- exhaustive_contains: every State encoding is an in-bounds window of the
  symbolic exhaustive input; no hypothesis.
- first_read_hits: the one-read chronological event holds for every label in
  the singleton hidden inventory and empty shown inventory; no hypothesis.
- first_read_mass: its explicitly uniform one-label mass is 1; no hypothesis.
- requested_bound_false: the one-read coefficient-one bound is false for that
  fixed finite input; no hypothesis.
- two_window_contains: each chosen encoding occurs at offset 0 or 32 of the
  64-byte input; no hypothesis.
- two_window_lower: event mass >= 2/2^256 for distinct chosen a,b; sole
  hypothesis a != b, justified as the two distinct guesses of the example.
- two_window_bound_false: same hypothesis; negates coefficient-one bound for
  the same one-read event and uniform law.
- stopped_prefix_transport: full Round128 joint-test identity on the constant
  output prefix; arbitrary rational test f, no hypothesis. Does not attach
  an honest tree builder or chronological client history.

All eight final #print axioms outputs are exactly
[propext, Classical.choice, Quot.sound]. No external axiom, sorryAx or new axiom
occurs in the successful source. The two failed elaborations are preserved
and do not provide proof evidence.

## Validation and receipts

RR-LEAN-ROUND131-RECEIPTS.json contains the complete raw receipt for every
compile, including commands, LEAN_PATH, source revisions/hashes, exit status,
wall, RSS, swap, cgroup limits/events, admission and axiom output.
Each launch checked p0/HOLD immediately before fv_slot.sh; the compile wrapper
checks it again. One capped scope at a time, MemoryMax=8GiB,
MemoryHigh=6GiB, MemorySwapMax=0. Dependencies reused by reference from the
X20 rebuild roots and p0/rr/objs-x20. No retired objects or copied object tree.

Target for all attempts: AspisRR131HiddenQueryCounting.lean. Command form:
`FV_CAP_G=8 bash $W/fv_slot.sh <attempt> 120 bash $W/p0/rr/rr50-compile.sh AspisRR131HiddenQueryCounting <revision>`.
The wrapper invokes Lean 4.36.0-rc2 with `-j1 -M7000 -DElab.async=false`.

- rr-r131-counting-1, revision bb1af7a4336: exit1, wall2.37s,
  peak4434120KiB, swap0; reserved identifier elaboration failure.
- rr-r131-counting-2, revision 0e8abac53e2: exit1, wall2.73s,
  peak4438364KiB, swap0; equality orientation and local name elaboration errors.
- rr-r131-counting-3, revision 68bda8e73d5: exit0, wall2.49s,
  peak4445708KiB, swap0; final source SHA256
  4d3c1408153155ee155a0c57dfab2e5d4c611ee93e235ed222109322e0c307ec.

No resource failure, cap increase, unchanged successful replay or package-wide
build. No concrete enumeration of 2^256 values. The numerical normalization
is only rational comparison of powers of 2, not a recurrence or list reduction.
Unused-simp/deprecated-tactic warnings remain; they do not affect the proof.
No compiled source changed after the final successful compile.

Out of scope: obligations11–13 beyond the expressly requested epsilon12 work,
joins, endpoint, Rust conformance. Obligation4 remains DONE at its accepted
Round90 conditional authored operational-model scope. No mass obligation closes.
Next deliverable needs the lead's corrected counting/event interface, then
old-arm inclusion, honest-build descent and the actual stopped-game attachment.
Status: target not yet established.
