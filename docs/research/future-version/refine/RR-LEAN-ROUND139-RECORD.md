# Round 139 — fresh-tape hop architecture (DESIGN)

Adopted the fresh-tape architecture for the obligation12 design. This is a
port onto AspisV8R19.MemoizedProgramLaw.Program, not an import of the privacy
lead's indexed Tree. It does not close obligation12 or establish epsilon12.
The precise remaining work is below; no missing hop is made a hypothesis of a
claimed chain theorem. Status: target not yet established.

Read /Users/dominic/ZK/AGENTS.md completely, including security1–8, the full
Round138 lead review in RR-LEAN-ROUND21.md:7987ff, and Round55's original
thirteen obligations at RR-LEAN-20261116.md:3921ff. Fetched and merged
origin/future-version first: exit0, already current; target dc85553c353,
initial lane HEAD6a0884c7596. Client scope stays aee17fea8c4c1a015fe04de70cef1a283be2519e
(client-side prover change, owner-approved). Pin record read; no Pool/X21
credit or emitted-source claim. Only new files and the requested master append.

## Reference actually read

Used git show b7fd97c3a04:lean/PrivacyGame5.lean, from the requested
codex/pv-game-20261118 revision: fresh, cached_expectation, prefix_expectation,
G0–G4, Alias/PreAny/Hidden/Hit, hop01, hop12_point, hop23_point, hop34,
privacy_chain (line663), pre_any_bound and fresh_tape_hit_bound. Also read
git show b7fd97c3a04:lean/PrivacyGame3.lean, including
ChainObstruction.exact_hop_34_false. No file from that branch is imported.

The reference's hop01 retains the complete D1 cache and final oracle.
hop12_point excludes Alias OR PreAny on a common space. hop23_point excludes
Hit. hop34 requires both exact cache/publication coverage B1 and a public
sampling law T1 CONDITIONAL ON shared answers. Its S3 product decomposition
and S4 full-public-pair factorization are substantive requirements of
fresh_tape_hit_bound, not consequences of naming an answer fresh.
pre_any_bound similarly requires an injective carrier encoding and product
law with the whole baseline H in Rest.

## RR experiment and probability law

Use I=Bytes, A=State for RR; p_c : Program Bytes State Pi is the honest
publication program, including failures/retries in Pi. The observer has a
prefix pre : Program Bytes State R and suffix post : Pi → R → Program Bytes
State Z. Independent coins are in c and the observer's retained state. These
are design operands, not a new claimed concrete client interpreter.

Shared is an observer-free, fixed set of publicly shared input byte strings.
H is the single baseline oracle. All other honest ask occurrences use their
own independent uniform State tape coordinate u[j]. The position advances on
EVERY ask, including shared asks, so adaptive address choice never causes
coordinate reuse. All non-shared honest asks are renewal-labelled. Intentional
rereads therefore also get fresh coordinates in this initial port and are
included in Alias; a future intentional-cache mode must be distinguished
explicitly, as in the reference. No ordinary repeated input is silently
excluded or claimed to be a collision.

Lean fresh (line15) gives the deterministic execution including the entire
honest log. freshMean (line27) gives its finite causal probability law:
shared asks use H, every other ask averages a new uniform answer. This works
on unindexed Program without an infinite-table measure or an assumed height.
The outer experiment averages independent coins and H; for finite I use the
existing mean on H. The actual Bytes-domain oracle law requires the existing
finite-support reduction, not a fictitious Fintype Bytes instance.

tapeProgram (line47) embeds this execution into the existing Program with
addresses Sum I Nat: shared addresses are inl i, non-shared asks are inr j.
tape_execution proves its output equals fresh including all original read
addresses and answers. The lifted interpreter's own address log is distinct
from the retained original log. Sum I Nat is not finite: this execution
identity does NOT apply empty_oracle_law to an infinite address alphabet.
freshMean is the explicit causal law; its finite-tape representation and
uniform-product identification remain to be proved for a concrete bounded RR
program. cached (line85) is the consistent honest tape interpreter: it starts
with D1's cache, reuses hits, and uses u[j] on misses. All suffix queries use
the corresponding completed baseline oracle.

## Four hops, in one-to-one correspondence

Let r0=eval H pre, d0=cache r0.log. Let rf=fresh Shared H u (p_c) 0,
cf=freshCache Shared rf.log, and pi=rf.output. freshCache stores non-shared
last answers only; shared answers already equal H. Keep r0 in every visible
view. det : Pi → Bytes → Option State is public determination, not an
arbitrary witness-dependent cache projection. Below equality means the joint
law of the retained observer prefix/state, publication and suffix, including
failure/retry decisions. This is a statement of intended hops, not four
proved RR laws.

| RR hop | Reference | Games / exact charge | Port status |
| --- | --- | --- | --- |
| H0→H1 | hop01 | H0 runs prefix, honest program and suffix against H. H1 defers sampling through the honest consistent cache starting at d0; suffix sees that cache completed with H. Exact, no bad-event charge. | Existing whole-program empty_oracle_law is proved as hop01:78. It covers the composed causal program and arbitrary complete-view tests. The stronger independently sampled honest-tape/completed-oracle representation with the retained prefix still needs its prefix/cached law, as in their prefix_expectation. |
| H1→H2 | hop12_point | H2 replaces honest consistent-cache answers by rf, suffix sees complete cf H. Pointwise equality outside Alias ∪ PreAny. | Interpreter and both event predicates defined; full coupling proof remains. |
| H2→H3 | hop23_point | H3 suffix sees removed det pi cf H: keep determined coordinates, restore the SAME H everywhere else. Pointwise equality outside Hit. | hop23_point:137 proves this for arbitrary rf and suffix, with the full suffix log retained. |
| H3→H4 | hop34 | H4 samples pi from a witness-independent public kernel pub(Shared-context H), suffix sees programmed det pi H. Exact, conditional on shared context. | hop34_empty:158 proves the pointwise empty-det baseline repair only. General B1/T1 and kernel equality are OPEN. |

The port's Alias (line97) is duplicate non-shared honest INPUT addresses,
not merely equal output values. Its intended RR charge is
DuplicateHonestLeaf OR existing Coll. Distinct semantic honest-leaf identity
and input injectivity are required for the first alternative. Repeated
ordinary/node reads and intentional rereads need separate treatment; equality
of addresses is not itself a collision. Round124.duplicateHonestLeaf_bound
requires SaveInventory; it is prior evidence, not an Alias inclusion here.

PreAny (line100) is an intersection of non-shared fresh honest addresses with
D1's actual pre-publication read log. Its intended RR charge is the prediction
branch/Coll of Round79.prediction_into_collision. That theorem requires a
consistent containing log, TOTAL-first-read budget, the actual later fresh
root definition and the encoded-target relation. A previously cached honest
input is not automatically a prediction of a fresh output. The chronological
routing and scope of this inclusion remain OPEN, with the original event
and every precondition retained.

Hit is touched (Hidden Shared det pi cf) (complete cf H) (post pi r0.output).
Hidden (line110) means non-shared, cached by the honest fresh run, and not
determined by pi. Its intended RR charge is Round133.HiddenLabelQuery,
including adversary/sampler/verifier origins and submitted-proof windows.
Hidden-address queries must be shown to contain an unrevealed honest label
in an actual 32-byte window; honest cache membership alone does not show
this. The existing Round133 terminal inclusion goes in its recorded direction
and is not inverted here. The address-to-window and inventory map is OPEN.

No probability on a real memoised run is identified with a fresh-run event
without these hops. No independent fresh oracle replaces H in H3: the
reference's exact_hop_34_false gives masses1/4 versus0 for that proposed
replacement, even with empty det. Our hop34_empty retains the same H.

## Direct use of Round137

fresh_block_guessing:166 applies adaptive_guessing_view directly to the
independent Fin B→A block in the FRESH product experiment and an arbitrary
normalized finite blind-view law. It has no FreshCoverage, transport, cache
or actual-game premise. The guesser receives the blind view, its independent
coins and the complete list of previous misses; it can repeat or stop. The
vector is sampled ONCE. For W<|A| its hit mass is at most W*B/(|A|−W).
Use A=State, B=16*S_h*3*2^18, W=64*(C_H+k*2276439)+k*55815 as in Round138;
card State=2^256 and the concrete specialization are already compiled there.
No extra numerical restriction is suppressed: W<2^256 remains necessary.

This is a direct fresh-block application, not an actual-game transport.
Independent tape coordinates alone do NOT make an arbitrary publication
independent of that block (a program can publish its answer). To turn the
actual fresh RR view into this blind view requires erasure/factorization,
or a bounded leakage argument of the reference's S4 form. Thus the generic
lemma applies directly to the explicitly independent experiment, while its
actual RR Hit/inventory instantiation is still OPEN. No independence field
or desired event-inclusion hypothesis was added to claim that instantiation.

## Proved statements, hypotheses and limits

The complete line-numbered source and every statement/binder are in
RR-LEAN-ROUND139-STATEMENTS.md. All results are MODEL theorems; none is a
source-helper refinement, emitted-code theorem, composed security theorem or
client attachment. Typeclass finiteness/decidable equality/nonemptiness is
explicit; Program, tables, functions, tests and budgets are data.

- fresh_read:37: the recursive uniform-answer law, even for repeated inputs.
  Sole Prop premise: nonshared, the named experiment's address classification.
- tape_execution:66: exact deterministic embedding, no Prop premise.
- hop01:78: existing whole-program lazy-sampling equality, no Prop premise.
  Does not assert the stronger prefix/final-oracle honest-tape representation.
- off_run:119: general identical-until-bad engine. Premises agree and off are
  the local coupling criterion and no-hit branch, not RR-security assumptions.
  agree is explicitly discharged by hop23_point.
- hop23_point:137: full suffix evaluation equality. Sole Prop premise off is
  precisely the intended hop's no-Hit branch; arbitrary publication/log,
  no cache-coverage or statistical-law premise.
- hop34_empty:158: no Prop premise; empty public determination only.
- fresh_block_guessing:166: nonnegative/normalized weight are the specified
  independent-view probability law; range is the required positive budget
  range. No publication independence is claimed to have been derived.

## Precise STOP list / next work

1. Construct the bounded chronological RR honest/prefix/suffix Program family,
   public Shared classification and position-to-leaf/node inventory at the
   client pin. Prove the finite tape/product law for that bounded family.
2. Port the prefix/cached complete-oracle sampling theorem, retaining all D1
   answers. The existing whole-program exact law is not that stronger result.
3. Prove H1=H2 outside Alias∨PreAny for those programs, including repeated
   reads; classify intentional cache operations before seeking a small Alias
   charge. Prove Alias⊆DuplicateHonestLeaf∨Coll on the same coupled space,
   with actual SaveInventory and collision budget.
4. Prove PreAny's prediction/Coll routing with Round79's exact target and
   later-first-definition hypotheses, or retain and bound any additional
   pre-query case explicitly. No blanket address-intersection inclusion yet.
5. Prove that the non-shared-only freshCache gives the same completed oracle
   as replaying the full fresh log, including shared reads and all repeats.
6. Prove public det correctness/coverage B1 and a witness-independent kernel
   law T1 conditional on Shared H; then the GENERAL exact H3→H4 law. An
   empirical witness-dependent marginal is not an acceptable public kernel.
7. Construct the B honest label coordinates and blind FULL publication/view
   factorization (or a proved bounded-leakage replacement). Identify Hit with
   the Round133 verifier-inclusive HiddenLabelQuery/window guesses and add
   submitted-proof windows, with the existing total-window count and range.
8. Attach the three charged masses and SeedGuess/Coll to one fresh/real hop
   chain; no actual epsilon12 bound or cache-loss routing is established here.

Out of scope: closure of obligations11–13 (this is only the requested
obligation12 DESIGN subtask); joins; the endpoint; Rust/client conformance.
Obligation4 stays DONE at the unchanged Round90 lead-accepted conditional
operational-model scope. No new obligation is marked DONE.

## Validation

RR-LEAN-ROUND139-RECEIPTS.json contains all three capped attempts and exact
expanded X20 LEAN_PATH, commands, source hashes/revisions, stdout/axioms,
wall/RSS/swaps, HOLD/admission, cgroup limits/events. The collector only reads
receipts. Final rr-r139-design-3: revision4adaf0eab7a, exit0, wall1.41s,
peak1896508KiB, swaps0. Seven public axiom audits: only propext,
Classical.choice, Quot.sound (several use none). Full final hash is in the
receipts and statement packet. Attempt1 failed on reserved identifier prefix
and Alias parentheses; attempt2 compiled; attempt3 compiled the added causal
sampling-law definition. No memory failure or larger-cap retry.

Every launch checked HOLD, used one FV_CAP_G=8 fv_slot.sh scope, no swap,
lean -j1 -M7000 -DElab.async=false via rr50-compile.sh, committed source
staged by write-new/rename. Existing objs-x20 dependencies reused by reference;
no retired overlay, package replay, dependency build, Rust/Aeneas/SBF or
emission use. Only source inspection and focused jobs; no keys touched.
Landing review is recorded separately. Status: target not yet established.


Round 139 landing review (written by the lead after a machine reboot at about 12:49 UTC on 18 November 2026 killed the
worker during this final step; the worker's proofs, receipts and records above were already committed).
review_landing.py HEAD origin/future-version: exit 0, wall 3.907 s; reviewed f369d60e432 against 437e1577170.
Receipt: RR-LEAN-ROUND139-LANDING.json. It reports 5 of 5 committed Lean files with a clean exact-source X20 compile
(four prior unchanged modules reused, plus AspisRR139FreshTape.lean), no unsound constructs, no raised limits, no
missing source hashes, and no exit-0 entry on a committed source showing sorryAx. Non-additive paths: the authorised
master append in RR-LEAN-20261116.md and the lead-review appends in RR-LEAN-ROUND21.md. The origin/future-version merge
brought owner-decision and borrow-audit records only; no imported source changed and no proof was replayed. No X21,
Pool or endpoint credit. Obligation 4 remains DONE in its accepted scope; obligation 12 is OPEN.
Status: target not yet established.
