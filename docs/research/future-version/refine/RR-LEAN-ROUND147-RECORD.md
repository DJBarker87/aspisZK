# Round 147 — moded Hit and the actual-game hidden-address bound

This round establishes MODEL theorems for abstract programs in the final
round146 memoised game. The actual hidden-address probability is at most
W*B/(|A|-W) plus ONE fresh Alias-or-PreAny union mass. The two-alphabet
version replaces the first term by the sum of the answer and seed carrier
terms. No constants are attached. Obligation 12 remains OPEN: that union
mass is unbounded and nothing is attached to the concrete client or Bytes.
Status: target not yet established.

The original-publication fixture does not satisfy the natural round141
carrier placement's requested AddressOnly condition. A compiled counterexample
and exact mass are retained, and a corrected whole-premise witness uses the
same sequence of operations and modes with an explicitly richer publication.
This correction concerns the EVIDENCE FIXTURE, not the final definitions or
the general bound. The before/after and every retained premise appear below.

## Resume and provenance

Resumed at 5047b65e859, branch aspis/rr-lean-20261116. Read the repository
AGENTS rules including security sections 1–8, the complete round141 and146
lead reviews, their Lean sources and records, and the privacy lead's external
fresh-tape notes read-only. No external notes were edited or committed.
Fetched and merged origin/future-version before new compiles; the resume
merge is f1c4bbc020b260762f3014e438b6208060f1660e. The preceding df check showed
163 GiB available. Every subsequent commit has its preceding df check,
all above 5 GiB. No wallet, account, key, authority or fund operation occurred.

The earlier checkpoint's missing-object stop is superseded by the binding
resume clarification. It was the unfinished OWN module
W/p0/rr/objs-x20/AspisRR147Hit.olean, not a missing dependency in a read-only
root. Hit was corrected and compiled before Actual. No read-only dependency
object was rebuilt or removed. No missing read-only object occurred in the
resume. AspisRR147Programmed is byte-for-byte unchanged from its successful
rr-r147-programmed-2 compile. Every correction to uncompiled sources has a
new git revision and attempt name. The receipts retain all original failures.

No round139–146 Lean source or record was edited, except the specifically
requested master-record append. No Rust, client, emission, Aeneas, library,
contract, model definition or release pin was changed. New code is under
lean/refine; round147 evidence is under refine. No Pool/X21 credit is sought.

## Statement inventory and scope

RR-LEAN-ROUND147-STATEMENTS.md contains the FULL numbered source of every
new definition, theorem, binder and proof, with SHA256 and exact file:line.
That is the per-theorem statement inventory; no hypotheses are hidden by a
record summary. All results are mathematical MODEL results. None is a local
emitted-source helper, source-to-model refinement, concrete attachment,
composed release security result, or endpoint. There are no new trust facts,
contracts, axioms or structures carrying a requested conclusion.

### Programmed first touch (unchanged successful source)

AspisRR147Programmed.lean defines Coverage on final round146.Code/fresh:
every det(publication,i)=some a is witnessed by a successful non-shared
logged (i,a); the isSome iff witnessed-domain clause is retained. It quantifies
all tapes. Core.preserve/read_cache prove an arbitrary prior cache invariant
and actual-read reconstruction off final Core.Alias. They permit repeated
CACHE log entries rather than imposing nodup on the full log.

mismatch_alias: Coverage implies every determined mismatch, including a
missing reconstructed entry, raises final round146 Alias. first_touch_hit_alias
applies the round141 arbitrary-view first_touch and touched_log theorems:
completed-fresh-cache suffix eval equals programmed(det,publication,H) eval,
OR the PROGRAMMED eval touches Hidden, OR final Alias. The equality includes
both suffix log and result. Its only substantive external Prop premise is
Coverage; arbitrary program/tape/suffix data and DecidableEq addresses are
explicit. No Valid, Bounded, AddressOnly or probability premise is used.

CACHE and MEMO hits return the previous OWN answer, append another log entry
at an existing address, and add no address to the honest domain. They do not
make a new Hidden address: Hidden is non-shared, present in reconstructed
honest cache, absent from det's domain. Off Alias, a hit cannot introduce a
determined mismatch. After an Alias renewal, a hit can return the overwritten
answer; this is exactly why the original fixture correction is necessary.
A first CACHE miss aborts and logs no address; merely attempting it cannot
justify a determination under Coverage. MEMO first touches are renewals,
including when the address is in the prefix cache but absent from own.

### Moded structure and Hit bounds

AspisRR147Hit.lean defines trace using the independent direct three-mode
semantics (whose expansion equivalence is round146.run_lower). It retains
ORIGINAL modes and flags whether each successful ask actually uses u[j].
The tape index advances even at CACHE/MEMO hits and shared asks; their flag
is false. An invalid CACHE miss ends the trace without a successful ask.

AddressOnly is structural, quantified over c,d,u,v with SameRest: equal
publication, ask count, shared-classification sequence, non-carrier logged
answers, AND original-mode sequence. Its second clause requires every
designated tape carrier's trace flag to be true on EVERY run. Thus discarded
hit/shared slots can never be counted as independent carriers. It refers to
no suffix, event or probability. Coins/answers can have different types.

programmed_blind derives equality of the entire programmed suffix run from
that condition and SameRest, holding baseline and suffix retained state in
rest. As in round141, the proof uses publication invariance; the stronger
mode/log clauses certify the requested honest-run structure. They are
sufficient, not asserted necessary for every numerical bound.

fresh_hit_bound applies round141.hidden_window_bound and its adaptive-guessing
corollary: weighted Hit-against-programmed mass <= W*B/(|A|-W). EVERY premise:
finite rest V; nonnegative normalized rational rest weight; finite nonempty
answer alphabet A and its equality; explicit coinInput/tapeInput maps of a
single product-uniform block Fin B -> A; SameRest for every two blocks at
fixed rest; AddressOnly per rest/baseline; whole-Hidden address-to-carrier
window map; whole programmed suffix flatMap-window length <= W; W<|A|.
The baseline and suffix may depend on rest, not the independent block.
Coverage is not needed for this numerical lemma. Repeated suffix windows
consume budget. B counts independent carrier coordinates, not honest asks.

The two_kind_window_bound applies round141.two_kind_window_bound to two
independent blocks Fin B1 -> A and Fin B2 -> K. SameRest, structure and the
map have the corresponding two-block quantifiers. Every Hidden address maps
to one kind or the other. Separate budgets/ranges give
W1*B1/(|A|-W1)+W2*B2/(|K|-W2). No encoding or equal-cardinality assumption.

### Actual complete-view event and the single union charge

AspisRR147Actual.lean defines HiddenEvent on final round146.CompleteView:
there exists a suffix log entry (i,a) with non-shared i, an honest read at i,
and det(honestPublication,i)=none. It retains all three logs and states.
Hit is touched against programmed using that honest fresh view.

cache_domain proves actual log membership iff cache-domain membership.
prefix_oracle proves that for a GENUINE prefix evaluated under H, the fresh
suffix oracle (D on dom D, completed fresh cache elsewhere) equals the
completed fresh cache GLOBALLY off PreAny. Proof: eager_complete gives D=H
on dom D; prefix_untouched excludes non-shared honest reads from dom D;
shared cache entries already complete to H. fresh_D proves fresh is
independent of the unused prefix argument. No extra prefix-hit mass appears.

cached_hidden_le sharpens the safe branch of round146.event_transfer:
score HiddenEvent(cachedGame) <= score Hit + score Bad. On Bad, 1 dominates
the event. Off Bad, use round146.Core.off_bad (which applies suffix_oracle
and the genuine prefix agreement), prefix_oracle, and first_touch_hit_alias.
Its Alias branch is IMPOSSIBLE off Bad, since Bad=Alias OR PreAny. It adds
NO Alias indicator. Therefore Alias is charged exactly once, in Bad.

actual_hidden_transfer averages that pointwise replacement after the SAME
retained_sampling law used by event_transfer. This is a strengthened use of
that theorem's pointwise proof, rather than adding two coarse bounds (which
would double-charge Alias). Premises: DecidableEq/Fintype addresses, finite
nonempty A, default A, finite tape length n, Bounded n p, Valid p emptySeen,
and Coverage for every H. Prefix and post are arbitrary adaptive programs;
post takes Option publication AND retained prefix state. No prefix budget,
no-Alias sampling restriction, or event-probability hypothesis is added.

### Final one- and two-alphabet actual bounds

AspisRR147Bounds.lean supplies placement_law for ALL tests from a literal
finite equivalence e. This is the structural independence interface, not an
assumed sampling law for the event. actual_hidden_bound and
actual_hidden_two_kind_bound compose actual_hidden_transfer with the Hit
bounds. The displayed actual law averages independent uniform coins c and
baseline H; Bad is measured on those coins/H and the independent finite
honest tape, with one union indicator.

Every premise of these final theorems: finite addresses with equality;
finite nonempty A and K with equality; finite coin-index C; finite nonempty
rest V; arbitrary prefix/pre, coin-indexed final Code p, adaptive post, det;
Valid and Bounded n on every c; Coverage on every c,H; an explicit bijection
(V × carrierBlock) ≃ ((C→K) × ((I→A) × (Fin n→A))); its baseline projection
independent of block; SameRest for its coin/tape projections at fixed rest;
AddressOnly at every rest; the whole-Hidden window map; whole programmed
suffix budget(s); W<|A| (and W2<|K|). The bijection is structural and checkable,
not a hypothesis carrying Hit or a bound. It retains discarded slots in
rest. Only normalized product uniformity is used; no posterior uniformity
is postulated. The single-alphabet block can span coin and answer inputs;
the two-alphabet block separates seed K from answer A. Both remain abstract.

## Required evidence and explicit fixture correction

AspisRR147FixtureObstruction.lean (namespace Original) preserves the seeded
round146 operation/publication shape with natural carrier slots {2,4}.
run_formula computes the CACHE at position5 as
`if u1=u2 then u4 else u3`, not always u3. not_address_only exhibits equal-rest
tapes with u1=u3=0, u4=1, u2=0 versus1. The non-carrier slot5 changes from1
to0. It is discarded and cannot itself be made a carrier. cache_leak_mass
computes that mismatching-cache-answer indicator as1/8 when u2 is uniform
and the other named values are fixed. This is a finite fresh-tape slice,
not an actual-game mass or a claim that the general bound is false. Valid,
Bounded, Coverage, the original window map and budget also compile there.

Before: original publication (l0,a,root), hidden carriers seed,u2,u4, with
CACHE leaf(l0) after RENEW leaf(l1). This fails the requested AddressOnly
noncarrier-log condition on collision. After: same shared/source/leaf/cache/
parent/MEMO/hit operations and answer-dependent modes; publication explicitly
extended to ((l0,a,root),(l1,b,memoAnswer)); det witnesses both leaves and the
parent. All nine tape coordinates are in rest; only seed is a carrier.
No extra event/no-collision/probability premise is assumed. This is a new
nearby witness, not a claim about the old publication or the concrete client.
The final definitions and general theorems have NOT been weakened or changed.

AspisRR147Fixture.lean and AspisRR147Joint.lean instantiate the WHOLE premise
conjunction on that corrected ONE witness. Addresses have disjoint tags;
all source/MEMO addresses carry a seed coin as in round141. Both prefix and
honest code ask shared(inl0). MEMO source2(seed) first touches at slot7; the
slot8 read is CACHE if the earlier l0=0, MEMO otherwise, returning u7 in
both cases. Both mode branches are inhabited. fixture_shape, run_formula,
trace_formula, valid, bounded, coverage, address_only, rest_product,
window_map and budget prove these facts, not assumptions spread across
unrelated fixtures. No discarded tape slot is a carrier (slots is empty).

packing is an explicit all-tests equivalence: Rest=(baseline,Fin9 tape),
block=one seed coordinate. bound_instance applies the FINAL actual_hidden_bound
with every premise proved, B=W=1, |A|=8, first term exactly1/7. actual_score
shows the suffix guessing source0(0) asks Hidden iff seed=0, for EVERY H.
actual_mass is therefore1/8>0 on the actual game with uniform seed and H.
bad_formula reduces the fresh union to u1=u2 OR u1=prefixAnswer OR
u2=prefixAnswer; bad_mass is exactly11/32. Unused coordinates are summed
out before a small8×8 scalar check. joint_satisfier includes all structural
premises, final theorem application, both exact masses, range and arithmetic:
1/8 <= 1/7+11/32 =109/224. This is a fixture measurement and model-bound
instance, not a release constant. The original proposed3/7 witness does not
receive whole-premise credit; its counterexample is retained above.

### Violators and historical re-checks

AspisRR147Violators.lean transports old renew-only runs through
round146.fixed_run and round142.renew_only, retaining Option success.
- unread_coverage/unread_mass: det names an unread address, Coverage fails,
  and the suffix oracle-answer difference has mass1.
- cache_only: a first invalid CACHE touches no successful log address;
  det naming it violates Coverage; difference mass1. A det value witnessed
  by a successful CACHE hit is already witnessed by an earlier own read.
- publishing_ao/publishing_mass: the literal round141/140 publishing program
  embedded into final modes fails AddressOnly, Hit mass1>1/3.
- public_map/public_mass: the literal round141 public constant source fails
  the carrier-window map; Hit mass1>1/7.
- mode_ao/mode_sequence/mode_mass/mode_other_premises: a carrier coin chooses
  CACHE versus MEMO after an actual earlier own read and is also published.
  Original modes and publication both vary; Hit mass1>1/7. Valid, Bounded,
  the window map and budget are checked. This does NOT assert that a mode
  difference ALONE defeats a bound when publication remains blind: the
  programmed_blind proof shows why that stronger claim would be false.
- collision applies round146.Diagnostics.round140_collision: the literal
  round140 colliding tape remains final Alias. shared_bad_zero applies the
  round144 shared-prefix witness on final modes: revised Bad mass0. The
  historical PreAny1 result is retained in round146.Diagnostics.shared_witness.

## Validation, receipts and limits

RR-LEAN-ROUND147-RECEIPTS.json retains ALL original/resume attempts: exact
commands, source hashes, git source/command revisions, LEAN_PATH, exits,
time logs, peak RSS, swaps, cgroup admission/reservation and limits, memory
events, and every axiom stdout. Revision fields are git revisions, never
labels. Public records substitute W for the host root and BUILD_USER for
its home directory; these are reversible connection placeholders only.
COLLECT.py takes the connection/root from environment variables and reads
existing receipts; it never launches a compiler. METRICS.md tabulates them.
STATEMENTS.md contains final source bytes and every statement reference.

Successful modules are compiled once per final source hash, with smallest
changed module first; a failed attempt is followed by a source change except
the expressly authorized Actual retry after its new Hit dependency became
available. The original Programmed success is reused without recompilation.
No source changed after its successful compile. All successful audits use
only propext, Classical.choice and Quot.sound or subsets. Failed-attempt
sorryAx output remains visible and receives no proof credit. No admission,
new axiom, native reduction bypass or raised resource limit was introduced.

All jobs use FV_CAP_G=8 fv_slot.sh, one capped scope at a time, lean -j1
-M7000 -DElab.async=false, MemoryHigh6GiB/MemoryMax8GiB/MemorySwapMax0.
HOLD is checked before every launch and inside rr50-compile.sh. All final
compiles use the rr objs-x20 overlay followed by the exact X20 rebuild roots.
No object tree copy, retired overlay, package-wide rebuild, Rust/Aeneas/SBF
job, read-only dependency write, memory failure or uncapped job occurred.
Host task writes stay under W/p0/rr; fv_slot creates its required receipts
under W/receipts. Replacements use .new and rename. No object was deleted.

Local proof failures include dependent rewriting under Decidable instances,
cache-fold simplification, the scalar-addition lemma's orientation, the
original fixture's FALSE proposed cache formula, and finite-product instance
conversion. The original fixture was corrected only after preserving its
counterexample. Finite means remain abstract during large-type checking;
only reduced scalar finite sums are evaluated. No unchanged regression was
rerun. No missing read-only object occurred.

Out of scope: bounds on Alias and PreAny; attachment to the concrete client,
Bytes domain, windows/B/W and constants; obligations11 and13; joins; endpoint.
No use of the unsupported16*S_h budget or full-width uniform seed claim.
The two-alphabet theorem leaves K abstract, suitable for a separately proved
non-zero-seed law without attaching it here. No operational release target
or security contract is lowered. Remaining blocker: bound the fresh union
on the same space and attach the abstract programs/events/carriers/budgets
to the concrete client. Obligation12 stays OPEN.
Status: target not yet established.

## Final focused compiles and frozen audit

All nine final exact-source modules are clean in X20. Programmed reuses
its original success; the other eight have new successful resume receipts.
The frozen AspisRR147Audit manifest was compiled once after all focused
targets were green; it imports the complete round147 closure and prints
the final top-theorem axioms. Its thirteen audits contain only the accepted
three axioms or subsets. No unchanged module compile was repeated.

| Target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | ---: | --- | ---: | ---: |
| AspisRR147Actual.lean | rr-r147-actual-5 | 0 | 0:03.73 | 1944188 | 0 |
| AspisRR147Audit.lean | rr-r147-audit-1 | 0 | 0:02.73 | 1921504 | 0 |
| AspisRR147Bounds.lean | rr-r147-bounds-6 | 0 | 0:04.00 | 1936040 | 0 |
| AspisRR147Fixture.lean | rr-r147-fixture-3 | 0 | 0:06.29 | 1954924 | 0 |
| AspisRR147Hit.lean | rr-r147-hit-2 | 0 | 0:03.10 | 1940516 | 0 |
| AspisRR147Joint.lean | rr-r147-joint-4 | 0 | 0:28.84 | 1985504 | 0 |
| AspisRR147FixtureObstruction.lean | rr-r147-obstruction-2 | 0 | 0:32.94 | 2454236 | 0 |
| AspisRR147Programmed.lean | rr-r147-programmed-2 | 0 | 0:03.11 | 1936176 | 0 |
| AspisRR147Violators.lean | rr-r147-violators-3 | 0 | 0:04.98 | 1946568 | 0 |

All 28 attempts are retained, including 19 failures. All swaps are zero.
Full commands, git revisions, source hashes, cgroup peaks and axiom output
remain in RECEIPTS.json; the complete attempt table is METRICS.md.
Status: target not yet established.

## Landing review

Ran `review_landing.py HEAD origin/future-version` on
7ca6a9cca0956e7b000a9c400531807298a3ae87 against
eecb4ce168f5c02aa2e3ec16c19a338a5f5b1ce2: exit 0, wall 1.981702s.
Exact command/stdout/stderr: RR-LEAN-ROUND147-LANDING.json. It reports nine
of nine exact-source clean X20 compiles, all hashes present, no unsound
constructs, raised limits, successful-source sorryAx, co-author lines,
personal identifiers or outside paths. The only non-additive path is the
authorized master-record append. Trial merge is conflict-free. No Pool/X21
credit is claimed. Failed-attempt axioms remain visible and uncredited.
The imported round139–146 dependencies and X20 record have no source changes
between the initial resume merge and the reviewed target. The tracking ref
advanced during the run; both target revisions are recorded. Final review
receipt commit changes no Lean bytes and triggers no unchanged compile.
All public receipt connection paths use W/BUILD_USER placeholders; host
originals retain the exact machine paths.
Status: target not yet established.
