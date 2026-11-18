# RR-LEAN Round 132 record

Partial result. The ONE requested stopped-game deliverable is **not complete**.
No claimed complete-game counterexample and no false-obligation STOP.
Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e, unchanged.
Read /Users/dominic/ZK/AGENTS.md completely, including security sections1–8,
the Round55 thirteen obligations, and Round131's lead review at
RR-LEAN-ROUND21.md. Initial fetch exit0; merge origin/future-version FIRST
exit0, already up to date at 0f37e171f97cc63b19e97603b036312696f7d86e.
New files only, except the expressly authorized Round132 master-record append.
No existing event, oracle, model, emission, Rust or client source was changed.

## Requested claims versus proved claims

1. **OPEN for the actual stopped game.** `stopped_coupling` extends Round128's
   fresh coupling to one-sided surviving mass, permitting a left branch to
   absorb as `none`. Its `covered` constructor uses Round128 `fresh_coupling`
   unchanged. Retained/fresh constructors check both FULL memo tables and
   preserve cached answers. `stopped_window_kernel` proves the W*B/2^256
   bound for a label-dependent stopped program related by that syntactic
   certificate to a label-blind reference program with at most W windows.
   Fixed-window counting retains overlapping/duplicate windows, via
   `fixed_windows` and Round123's per-window union kernel. This is a GENERIC
   CONDITIONAL MODEL KERNEL, not a constructed certificate for the actual
   stopped honest history. It does not assume a probability bound or
   conditional-entropy law, but its coverage premise remains uninstantiated.
   No concrete stop-at-first-HiddenLabelQuery-or-cached-parent transformer,
   first-hit preservation, full-history label sampler/inventory attachment,
   or per-window certificate for that transformer is established. In
   particular, stopping one run is not asserted to imply equality of the two
   stopped public-prefix distributions. This is a genuine remaining proof
   obligation, not a counterexample to the corrected window coefficient.
2. **DONE (exact trace accounting).** `W_H_le_64_C_H` proves W_H<=64*C_H for
   every origin/input list. C_H is NAMED, separate from read count, and uses
   compressionCalls n=(n+72)/64=ceil((n+9)/64). Nat subtraction is the specified
   max(0,n-31). Overlaps, repeated inputs and cached reads remain charged.
   `queryWindows_length` identifies the enumerated window count exactly.
   `read_le_compressions` gives at least one compression per query.
   Non-honest means the unchanged Round80 predicate (adversary OR sampler).
   No assumption on input length or parsed-proof format is introduced.
3. **OPEN as requested.** `preimage_terminal_window` derives, from the actual
   old PreimageAt and Candidate, a terminal-parent INPUT containing the same
   historical leaf label, absent from the exact same-instance KnownLabel
   union. The path is extracted by existing `accepted_paths`; nonempty
   height18 is derived, not hypothesized. This replaces the failed attempt
   to call that a HiddenLabelQuery. `verifier_only_no_hidden` proves that a
   terminal-only list tagged verifier NEVER satisfies the EXISTING Round131
   event, for ANY inventories. Round80.NonHonest excludes verifier. An earlier
   adversary/sampler window still needs a separate argument; the terminal
   window alone does not supply it. This origin diagnostic does not prove
   absence of every earlier window on a full accepted game. Same-instance
   KnownLabel also must be related to the campaign's chosen shown inventory;
   global and same-instance visibility are not silently identified. No event
   widening, retagging, or old-arm inclusion is claimed.
4. **Proved for attached, coordinate-distinct honest subbuilds; remaining
   history association explicit.** `honest_build_descent` descends two valid
   same-height subbuilds with equal root answers in the SAME consistent,
   budgeted log. It returns actual saved leaves with distinct coordinates
   and equal salted input, or the EXISTING unrestricted Coll. Induction takes
   a left route; no concrete height18 term is normalized. The attached
   `honest_cached_parent_routing` packages the leaves into the SAME
   observation's DuplicateHonestLeaf, using only membership of the two
   completed invocations and equality of their parent input addresses.
   No fresh-answer, independence, absence-of-cached-reads, or origin-inheritance
   premise. The two build coordinates must differ in instance, tree or
   subtree index. Different invocations alone do not imply this, and repeated
   reads of the same coordinate are not DuplicateHonestLeaf. Association of
   every cached honest read to these subbuilds, including repeated-coordinate
   handling and ordinary honest reads, remains open. Thus the unrestricted
   full-history version of requested item4 is not marked complete.
5. Epsilon12 not attempted: items1/3 and the remaining item4 association are
   unresolved. No mass obligation closes.

Exact full statements, definitions, implicit variable declarations, source
hashes and file:line references for EVERY new theorem are in
RR-LEAN-ROUND132-STATEMENTS.md. None is an emitted-code theorem or full
source-to-model refinement. No source/helper result is promoted to a complete
cryptographic game or endpoint result.

## Every hypothesis and its justification

- Window-accounting theorems and fixed_windows: only data B, n and the read
  list, plus the explicitly product-uniform mean in the statement. No
  independence hypothesis for adaptive transcripts; fixed_windows makes no
  such adaptive claim.
- parent_contains: only literal children/slot data. mem_shownFor: only
  calls/id/label data, with the exact imported KnownLabel definition.
- path_parent_window: nonempty path, H a=label and recorded inputs. These are
  local deterministic path premises; preimage_terminal_window DISCHARGES
  them from PreimageAt/Candidate via accepted_paths and eval consistency.
- preimage_terminal_window: only the EXISTING Candidate and PreimageAt.
  Their full statements/hidden fields are in AspisRR56SemanticEvents.lean
  and AspisRR64MissingLabelSHA2.lean; they retain parsed proof, accepted
  terminal, position<22, owning LeafRead, instance/root/address, terminal
  preimage read and same-instance KnownLabel absence. No new source premise.
- verifier_only_no_hidden: arbitrary log and inventories, no hypotheses.
- stopped_coupling: finite/nonempty answer type, decidable addresses, the
  displayed StoppedCoverage certificate, and nonnegative test. The certificate
  is a syntactic generic coupling interface, not a discharged source fact.
  Nonnegativity justifies discarding mass. No result for the actual game is
  claimed under an assumed certificate. Its constructors are fully recorded.
- stopped_window_kernel: B/W, programs/tables, generic certificate for each
  product-uniform label vector, and reference-program worst-case W_H budget.
  The reference is syntactically label blind. The budget is a work
  precondition named in the brief; deriving the certificate and attaching
  actual hidden inventory, actual stopped program and budget remain OPEN.
- honest_build_descent: H/log consistency, TOTAL first-read budget Q,
  inclusion of both honest shared logs, exact valid subbuilds of equal
  height, distinct (instance,tree,subtree-index), and equal root answers.
  These are local execution/attachment premises of the requested honest
  descent, not assumptions of DuplicateHonestLeaf or Coll. No collision
  exclusion is hypothesized: the conclusion includes Coll. The budget is
  the existing Coll budget, not C_H. Source height alignment is reusable
  Round89 infrastructure, not a new assumption about a concrete client run.
- honest_cached_parent_routing: the same execution premises, two invocation
  memberships in the SAME observation, positive same-height subbuilds,
  distinct coordinates and equal parent addresses. Equal root answers are
  DISCHARGED by full-log consistency. Source/provider association and
  coordinate distinction for an arbitrary historical cache hit are NOT
  discharged or hidden in the result.

There are no external contract hypotheses, PlatformWord64 assumptions,
new axioms, structures/classes containing a requested conclusion, or emitted
external dependencies in the final axiom audits. StoppedCoverage is explicitly
an uninstantiated inductive relation; it is not counted as source closure.

## Validation and receipts

All nine attempts (including every failure), exact commands, source revision,
SHA256, LEAN_PATH, exit, wall, peak RSS, swap, limits, admission and full axiom
output: RR-LEAN-ROUND132-RECEIPTS.json. Four final successful sources:

| Target | Attempt | Revision | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---|---|---:|---:|---:|
| AspisRR132WindowBudget | rr-r132-window-2 | d5a08eae6bc | 0 | 2.44s | 4440924 | 0 |
| AspisRR132HonestDescent | rr-r132-descent-2 | a694c399162 | 0 | 2.50s | 4422868 | 0 |
| AspisRR132PreimageWindow | rr-r132-preimage-3 | ea3c424f4a9 | 0 | 2.55s | 4442052 | 0 |
| AspisRR132StoppedTransport | rr-r132-stopped-2 | ea3c424f4a9 | 0 | 2.56s | 4448256 | 0 |

Smallest changed target first, then the dependent local proofs/kernel. Every
launch checked HOLD, the compile wrapper checked again; no HOLD encountered.
Each ran sequentially via FV_CAP_G=8 fv_slot.sh, MemoryHigh6GiB,
MemoryMax8GiB, MemorySwapMax0; lean -j1 -M7000 -DElab.async=false. X20 path:
W/p0/rr/objs-x20 FIRST, then the exact contents of
W/p0/rebuild-x20/final/lean_path_verifier_bind.txt. No retired overlay.
Dependencies reused BY REFERENCE, no object-tree copy; files under W/p0/rr
only. No package/frozen manifest, Aeneas, SBF, Rust or arithmetic gate. No
unchanged successful-source replay. No pinned emission module was used as a
new source-refinement target, so no claim of source/hash-pin validation or
X21/Pool credit. The client pin is unchanged; source conformance remains open.

Four final sources have fourteen #print axioms results, all subsets of
[propext, Classical.choice, Quot.sound]. Failed attempts remain in receipts;
all final exact hashes have exit0 evidence without sorryAx. Failures were
Boolean-filter syntax, dependent induction syntax, namespace/identifier,
explicit test elaboration, and the substantive verifier-origin mismatch.
The latter was corrected by narrowing the CLAIM to its proved terminal
window, explicitly leaving the original requested inclusion OPEN. No theorem
statement/event in an existing source was weakened. No resource failure,
raised limit or cap increase.

Out of scope: obligations11–13 beyond the expressly requested window/epsilon12
work; joins; the endpoint; Rust conformance. Round55 obligation4 remains
DONE at the accepted Round90 conditional authored-operational-model scope.
Next deliverable: CONSTRUCT the first-event stopped-history certificate with
exact full-cache simulation and hidden-inventory attachment; separately route
the old preimage arm to an adversary/sampler window under unchanged event
semantics (or identify a full-game counterexample); finish actual cache-hit
subbuild/coordinate association. No fresh-coverage or probability premise is
silently declared discharged.
Status: target not yet established.

Final integration fetch and merge exit0 at e71c7be92dd (origin/future-version
State/owner changes only). No new Round132 source or dependency changed;
final successful compile evidence is reused, not rerun unchanged.

Inherited lead commit8a8e72d1116 records the compression work unit in
RR-LEAN-ROUND21.md. Round132 did not edit that file. Campaign query budgets
are not silently reinterpreted: this round proves direct W_H/C_H accounting
and a per-query at-least-one-compression lemma; no campaign Q replacement
or endpoint claim is made. Landing review exit0: RR-LEAN-ROUND132-LANDING.json,
4/4 final exact hashes clean in X20; all flagged non-additive paths explained
in the master append. Review is tool evidence, not semantic closure.
