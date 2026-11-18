# RR-LEAN round 153 — transport B, corrected partial delivery

Status: target not yet established. MODEL theorems only. The authorized partial
scope is delivered: (1), with a compiled counterexample and explicit structural
correction; (2), conditional on the stated ownership/visibility attachments;
and fixture (a). General budget accounting (3) is also proved. Whole-conjunction
fixtures (b) and (c) remain owed. This round does not close transport B completely.

## 1. Event-generic bound and the necessary correction

The lead's proposed reading is false. There is a further address-specific use:
AspisRR147Actual.cached_hidden_le uses first_touch_hit_alias to compare the
suffix evaluated against the completed fresh honest cache with the suffix
against the programmed oracle. Coverage removes determined mismatches off
Alias. A first Hidden-address touch can still change the suffix's answers,
future query inputs, and result. Round151.fresh_hit_bound counts windows in the
PROGRAMMED suffix log; that log is blind within a safe class. The full fresh
suffix log need not be blind. Equality of cached/fresh complete views off Bad
does not make either equal to the programmed suffix view.

Before, as requested: replace the Hidden-address window cover in PathCertificate
by coverage of E on the full fresh view; keep every other clause. This exact
replacement is EventOnlyCertificate (AspisRR153Obstruction.lean:20). Its eleven
other clauses are copied from Round151, without a probability premise.

Compiled obstruction: Obstruction.requested_certificate satisfies this complete
replacement conjunction. A single honest RENEW at address none has one selected
answer, empty publication, one consumed slot, constant class, stable selection,
no prefix, no Alias and no PreAny. The suffix reads none, then asks some(answer).
The windows of none are empty; those of some(a) are [a]. On every fresh run the
second input covers the selected label. On every programmed run the window
budget is exactly one. P=1, B=1, W=1, alphabet size8; all ranges hold.
Obstruction.numerical_failure proves actual label-event mass1, Bad mass0,
proposed bound1/7, and 1>1/7. uncovered_first_touch proves that the first suffix
read is a Hidden address with no candidate window. This is not an uncovered-E
example: E has precisely the cover requested in the brief.

After, explicit correction: retain Round151.PathCertificate, including its
Hidden-address first-touch cover, AND require the requested E-cover on the full
fresh-cache view. The correction is structural: every potentially revealing
first-touch address must carry a selected coordinate in its input windows. It
is not a mass bound or an assumption of the conclusion. AspisRR153Event proves:

- actual_event_bound: actual mass(E) <= P*d + mass(Alias or PreAny), where d
  bounds the sum of coordinate costs over the ACTUAL selection.
- actual_event_two_kind_bound: actual mass(E) <=
  P*(W1*B1/(card(A)-W1) + W2*B2/(card(K)-W2)) + mass(Alias or PreAny).
- composed_event_two_kind_bound: replace that ONE union by
  (card(PA)+card(QA))/card(A) + (card(PK)+card(QK))/card(K), under the unchanged
  Round149.Addressing on the same original product experiment.

There is one P, applied only to the selected-window charge. A first touch or
the E witness enters the SAME selected-window union. No extra Alias indicator
or extra P is paid. The complete view includes prefix, honest log/publication,
suffix log and suffix result, including failure.

AspisRR153Recovery.hidden_recovered has the identical statement of
Round151.actual_hidden_bound: instantiate E=HiddenEvent, derive its E-cover from
the retained address cover, and apply the new generic theorem. The old theorem
is recovered without a stronger premise. The old two-alphabet and composed
forms follow by the unchanged inventory and Addressing arithmetic.

## 2. Producer label windows and the consumer direction

LabelWindow (AspisRR153Labels.lean:16) tests an actual suffix read index k,
input i, returned answer and label. The label must be in the cut's honest
inventory, absent from its shown inventory, and in candidates(i). No suffix
origin is excluded. HonestLabelWindow (AspisRR153Consumer.lean:13) specializes
the honest inventory to answers literally in the complete view's honest log;
shown is a function of the publication and cut. It is an event on the full
producer view, not an event on hidden addresses.

byteCandidates enumerates all overlapping 32-byte windows, then symbolically
decodes candidates. byteCandidates_iff proves exactly:
label in byteCandidates(input) iff Round56.SuppliedLabel input label.
No enumeration of State is evaluated.

consumer_included proves Round133.HiddenLabelQuery => LabelWindow, retaining the
exact honest/shown cut lists, given equality of the issued input sequences.
consumer_honest_included proves the direction to HonestLabelWindow when the
historical honest inventory is attached to this producer's honest log and the
publication gives exactly the consumer's shown list. These are pointwise
transports; they do not identify finite-full-oracle and lazy-oracle laws.

composed_label_window_bound (AspisRR153LabelBound.lean:20) bounds this actual-game
HonestLabelWindow event by the same composed two-kind expression. Its explicit
extra premises are: left-coordinate windows equal candidates; EVERY unshown
eligible honest answer equals an ACTUALLY selected left coordinate. The right
coordinates can still cover salt-bearing first-touch addresses. Selecting only
salts is insufficient for the bare-label event.

What "not shown" must mean for the cover: for each cut, each eligible honest
answer excluded by the publication's shown list has a selected answer-coordinate
representative with that value. This may exclude more answers from selection
only if the honest inventory is correspondingly narrowed by a proved
consumer-to-inventory implication. It cannot discard unshown leaf labels just
because their source addresses depend on selected salts.

consumer_visibility proves that the consumer's shownFor is exactly KnownLabel
for the same instance and full historical cut. This visibility equivalence does
NOT prove the required coordinate representation, consumed slot, product
placement, within-class invariance or first-touch coverage. Those are the
precise remaining selection/producer attachments. No such fact is inferred
from non-membership in shown. Equal label values at different coordinates do
not change the by-value visibility test.

Both MissingLabelSHA2 arms are retained. AspisRR153Arms.terminal_arm composes
Round133.semantic_preimage_included with the new event inclusion: the terminal
verifier's parent input contains the owning hidden label. It retains that
instance's honestFor and shownFor, requiring the named input, historical
inventory and publication attachments. stored_arm retains MissingAt and proves
the same event when the supplied stored bytes are actually an issued suffix
input. That issued-input routing is an explicit conditional premise, NOT a
proved consequence of MissingAt; MissingAt itself states supplied proof bytes.
A more precise routing through actually queried subinputs could replace it,
but must be proved. No synthetic query is inserted into the experiment.
Thus this round does not claim an unconditional mass bound for the full
MissingLabelSHA2 union on its chronological campaign.

## 3. Budget accounting

For a suffix log, suffixW = sum over ALL issued inputs of (input.length-31).
The natural subtraction is zero for inputs shorter than32. suffixW_offsets
proves equality with the number of all overlapping raw windows, including
repeated/cached reads. suffix_budget proves that this bounds the candidate-list
length. No per-read factor1 is substituted for this offset count.

W1(logs) is DEFINED, not freely chosen: the finite supremum of suffixW(logs t)
over all producer samples t. W1_budget proves every sample's candidate budget.
W1_read_lengths additionally proves W1 <= Q*(L-31) if each suffix has at most Q
reads and each input length is at most L. The exact sum/supremum is available
without imposing a uniform L. The alphabet range W1<card(A) remains a premise;
these counting identities do not assert it automatically.

suffixW_consumer proves agreement with Round133.W for an eligible-origin suffix.
All origins may be retained; verifier reads are eligible. consumer_budget reuses
Round133.window_budget and C_V_value to prove
W(reads) <= 64*(C_H+k*2276439), under the original paid-compression and verifier
ledger inequalities. These are counting statements, not a new oracle sampling
law. The existing verifier cost and its receipts are reused, not recompiled.

## 4. Acceptance and violators

Fixture(a) is the finite producer counterpart of Round152's bare-label witness:
A=K=Fin8, source(salt)=(false,salt), bare(label)=(true,label). The honest code
renews source(coin), keeps its answer hidden, publishes unit; the suffix asks
bare(0), and never asks an honest source address. One selected answer coordinate
holds the hidden label; one selected coin coordinate holds the source salt.
Each input has one candidate in each coordinate's windows.

Bare.joint_satisfier (AspisRR153Acceptance.lean:15) proves the WHOLE corrected
conjunction, including PathCertificate, E-cover, both actual-inventory caps,
both ranges and Addressing. Bare.bound_instance uses the new generic composed
theorem. Bare.all_masses and Bare.evaluated give every term in numbers:

| Quantity | Exact value |
| --- | --- |
| actual label-window mass | 1/8 |
| actual hidden-address mass | 0 |
| fresh Alias-or-PreAny union mass | 0 |
| P, B1, B2, W1, W2 | 1, 1, 1, 1, 1 |
| card(A), card(K) | 8, 8 |
| answer-window charge | 1/7 |
| coin-window charge | 1/7 |
| PA, QA, PK, QK | 0, 0, 0, 0 |
| Addressing answer charge, coin charge | 0, 0 |
| actual/composed bound | 2/7 |

The event has positive mass and 1/8<=2/7, although the hidden-address mass is0.
The bare/source distinction is a finite input encoding; this is not a mass
claim on the literal byte-oracle campaign. Round152's literal salted-leaf/byte
witness is reused for that pointwise distinction.

Bare.uncovered_event refutes a True event-cover with empty selection even with
this run's structural data. shown_excluded proves that an answer shown at its
cut cannot be charged. The stronger event-only obstruction in section1 has the
requested E-cover and violates the numerical bound because first-touch coverage
was removed.

Stopped before whole-conjunction fixture(b), a verifier-origin read with the
label at a non-zero offset, and fixture(c), the two-leaf tree with a published
tape-answer root stable off Alias while an unopened salt is selected. Neither
is claimed by an origin-free finite-word fixture or by a pointwise window lemma.
A dedicated publication-shows-label numeric fixture is also not delivered;
only the general exclusion theorem is proved. These are the exact remaining
acceptance fixtures for B.

## 5. Statements, hypotheses and limits

RR-LEAN-ROUND153-STATEMENTS.md gives every new theorem's FULL statement,
namespace/context and source file:line, including helper statements. Its
source links are repository-relative. Every theorem is MODEL only: no local
emission helper, source refinement, attached security theorem or release figure.

All logical hypotheses, with justification:

- Finite address, answer, coin, rest and coordinate carriers; nonempty alphabets
  and rest; equality instances: the unchanged finite producer experiment.
- Bounded, Valid, Coverage: unchanged Round151 premises for actual retained
  sampling and determined programming, required by the brief.
- A product equivalence and fixed-rest baseline: unchanged placement law, not
  an assumed distributional conclusion.
- Class count P, stable extensions agreeing on-class, selected-coordinate
  SameRest, within-class off-Alias observations and consumed carriers:
  unchanged Round151 structural premises.
- Hidden-address window cover: RETAINED as the explicit structural correction;
  EventOnlyCertificate and numerical_failure show why removing it is false.
- Full-fresh-view E-cover: the requested new structural premise. It contains
  only an event implication to an actually selected coordinate in an issued
  suffix window, no probability inequality.
- Per-coordinate suffix budget and alphabet ranges; caps on ACTUAL inventories;
  optional nonnegative d and its arithmetic inventory cost bound: unchanged
  Round151 premises. No cap on an extension outside its class.
- Round149.Addressing: unchanged erased-equation cover, used only for its
  existing Alias-or-PreAny bound, not for obligation10's old logical alias.
- Label specialization: literal candidate-window equality and representation
  of all eligible unshown honest answers by selected answer coordinates; these
  are the brief's named ownership/selection attachment, explicitly left open
  for the consumer/program beyond fixture(a).
- Consumer inclusions: equality of actual input sequences, historical owning
  inventory in this honest log, same-instance publication visibility; stored
  arm's issued-input routing as stated above. Structural transport facts, not
  mass or independence assumptions. Not proved for a campaign here.
- Budget corollaries: finite family of logs, optional read/length caps, the
  named compression and verifier ledger bounds already used by Round133.
- Fixtures and obstruction: no security hypotheses. All displayed structural
  premises and numerical claims are proved for their explicit data.

No new trust/target fact is introduced. The final axiom audit prints only
propext, Classical.choice, Quot.sound. Imported historical contracts and their
original premise scopes are not promoted to implementation facts.

## 6. Validation and receipts

Fresh evidence: RR-LEAN-ROUND153-RECEIPTS.json and
RR-LEAN-ROUND153-LEAN-PATH.txt. Ten exact final source hashes have clean X20
compiles. Each compile entry retains module/source_sha256, git revision,
attempt, exit, wall time, peak RSS, swap, cgroup cap, axiom output, path-list
sha256 and ordered relative LEAN_PATH. The path-list sha256 is
42bbb249e1a89688914bf9005ad111edc47372fbec5079cfe820fb48b7160614.
The final import/audit target is AspisRR153Audit.lean, attempt rr-r153-audit-1,
source be0d07ecd8b660900bd7c0cc00c6c5f4c1e66b48bc85d0311939461aa9e0941c,
revision076c1067f8473c8a857a12c725b3b0b4c3baf5f1, exit0, wall0:01.62,
peakRSS4422932KiB, swap0. It audits all50 new theorem declarations.

There are21 attempts:10 successful final sources and11 changed-source
elaboration failures. The failures were proof/type/namespace elaboration,
not resource failures or mathematical evidence. Every retry changed source.
Maximum observed RSS4454460KiB; swap0 throughout. Every launch checked HOLD,
used one capped scope with MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0 and
the lane's fresh X20 overlay first. The lane footprint is147MiB. No cap raised;
no unchanged compile, dependency rebuild, package replay or complete frozen
manifest rerun. No missing dependency object occurred. The final audit imports
the final focused dependency closure; it does not claim a whole-package replay.

Reused, not rerun: RR-LEAN-ROUND151-RECEIPTS rr-r151-bounds-4, exact source
977f8e1b6f9bfed06f71edd9a24bfc9ec77fe024d5ac283ee27d7f89e7cd783b;
RR-LEAN-ROUND149-RECEIPTS rr-r149-addressing-9, exact source
a367f913c73d7e79d9ba0e6572371782d9e03e73e1bef6d384d796bd59723b0d;
Round133 HiddenLabelQuery, window_budget and C_V_value under their existing
receipts; Round152's accepted literal witness under rr-r152-interfaces-3.
All round139–152 sources and records remain unchanged. Only the continuing
lane index is appended. Integration was merged before the first compile and
again when unrelated integration additions arrived; neither changed a used
Round153 dependency. Mac free space was checked before every commit, including
merges, and exceeded5GiB.

landing check exits 0

## 7. Scope and next deliverable

Established: a compiled refutation of the requested event-only replacement;
the corrected arbitrary-event bound and its Addressing composition; recovery
of the old address theorem; the honest-label-window instance and conditional
consumer inclusions with exact visibility; all-offset budget accounting;
whole-conjunction finite bare-label satisfier with exact masses.

Next: finish B's verifier-offset and two-leaf-root acceptance fixtures, the
publication-shows-label numeric fixture, and the concrete owning-inventory,
selection and first-touch-window attachments. Preserve both consumer arms and
prove their issued-query routing on the intended common experiment.

Out of scope: transports A (mass composition), C (lazy byte oracle), D
(sessions); obligation10's same-experiment census join; chronological Outside2
law; the real program and all source attachment; any bit figure. Obligations
10,11,12,13 remain OPEN. Status: target not yet established.
