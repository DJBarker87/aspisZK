# P2-SEM round 10

Merged origin/future-version first at cb74e31d1644a0aca56581cb196d5cd40268d6fc.
Read /Users/dominic/ZK/AGENTS.md completely. Before compilation,
`bash W/p0/env/check_env.sh` passed all four pinned emission hashes.
The corrected bind objects precede env and x6 in every compilation receipt.
The DIG/ABS/CODEC/PARSE/ACC/WTS object overlays are reused by reference after
bind, as in round nine. No object tree is copied. The exact paths, commands,
launch revision and source hashes are in P2-SEM-ROUND10-COMPILES.json.

No Rust, pinned emission, Aeneas/library source, existing proof module,
AspisSemB-prefixed file, or wallet key is changed. The public-digest and copy
implementation facts remain precisely the two named SemB premises from round
nine. Mathematical field transport of the existing model is distinct from
proving those native kernels.

## Symbolic source sumcheck arithmetic

AspisSemanticSumcheckValue proves descending mul_add evaluation without
expanding a concrete polynomial or the field implementation. Each subtraction
is nonwrapping. On rounds 0..9, canonical coefficients and the selected
canonical alpha coordinate give source success, canonical output and the
symbolic Horner value. On every round >=10, the source aborts with
arrayOutOfBounds at its first alpha read; no coefficient or challenge
canonicality is needed for this complementary branch. Caller obligation:
every model-covered evaluation uses round <10. The source semantic-rounds
function explicitly invokes 0 through 9.

AspisSemanticSumcheckBoundary proves the four-channel loop invariant. Each
channel contains at most 29 full-width U32 words, including the extra copy
of coefficient zero. Every U64 addition is bounded by 29*4294967295, hence
cannot wrap. The boundary theorem holds for all source coefficient words;
coefficient canonicality is unnecessary for this additive helper. It proves
source success, canonical output, and c0 + sum(all 28 coefficients).

AspisSemanticSumcheckPolynomial proves the general monomial-sum/Horner
identity. It identifies source boundary with p(0)+p(1), source evaluation
with p(alpha), and maps the coefficient polynomial to the unchanged
SemanticCoefficientCodec.polynomial in WideExact. These are source-helper
refinements and mathematical identities; neither a boundary equation nor an
evaluation result is assumed.

AspisSemanticSumcheckRound extracts the actual reached validated record,
decode_k 28 result, checked boundary=running, canonical returned sample,
array update and successful evaluation from a successful semantic_round.
No canonicality of the supplied running value is assumed. The equality is
obtained from the actual emitted comparison, not from its name.

AspisSemanticSumcheckDecode extends the existing strict low-word decode
consumer to 28 coefficients, retaining the frame length and strict codec
parse. AspisSemanticSumcheckWide combines it with the actual source-round
cut: both running values and the updated challenge are canonical, and both
wide coefficient-polynomial equations hold. Its full explicit domain is:
round <10; the reached validated_record equation; frame length 901;
SelectedFieldSequenceCodec.decodeLow 28 on bytes [5,901); and the successful
native round call. These frame/codec joins must still be discharged by the
actual strict transcript readers when assembling EquationEndpoint. They are
not cryptographic assumptions or a completed endpoint.

AspisSemanticSumcheckRounds extracts all ten actual round calls and their
eleven intermediate running values, alpha arrays and transcript states,
together with the reached row-14 decode and initial read. Its only premise
is the actual successful native semantic_rounds call. This is a native
control-flow theorem, not yet the ten equations on the reader's polynomials.

## Model transport and terminal work

The new generic transport modules preserve the model's operations under a
field homomorphism. Finite sums and generated registries stay symbolic.
No field, family, basis, lane order or source parameter is redefined to fit
a lemma. The concrete wide basis identities are to be proved from coordinates,
not supplied by the caller. Validation of the terminal/lane consumers is
pending at the time of this entry.

The round-nine native composition result returns all three opening arrays
and their canonicality, but states claim-address identities only for row
zero. New CompositionRows and TerminalRows modules strengthen those results
with the actual successor and xor row addresses (28+j and 56+j). They retain
the existing canonicality domains, source success premise, Map/Clone contracts
and exact SemB hypotheses. These draft additions require focused validation;
they are not evidence until a matching clean compile is recorded.

Packing to the existing laneAt, composition_parts/terminal_parts in QM31,
and the seven carried native fields are reused from round nine. Their exact
limits remain as recorded there; reuse does not establish the missing wide
matching-data terminal or EquationEndpoint.

## Hypotheses and trust boundary

No new library contract is introduced by the sumcheck and model transport
results. Arithmetic canonicality and source/read/codec success are explicit
local source domains. The generic field results quantify Field K, Field L
and a ring homomorphism; basis-preservation equalities in their generic
statements are mathematical inputs, and must be discharged at the concrete
wide specialization.

Native composition/terminal consumers retain exactly
SemBFact_public_digest_packed and SemBFact_evaluate_with_selectors, in the
same shapes as round nine. They do not assume composition, terminal,
EquationEndpoint, Guard, RelationInputs or hsem. Full statements are recorded
separately, including both SemB shapes. The pending endpoint must derive its
readers and complete Guard from DigFact_readers and its RelationInputs from
DigFact_relationInputs at the actual Context and Messages.transcript(msgsOf).
No free transcript is substituted.

TrustedStd.rangeClone remains the addition beyond the five OCA contracts.
Trust row: TrustedStd / Range<usize>::clone, verifier trust map d634ff96a62.
Pinned std: rustc 1.100.0-nightly (923c95cdf 2026-09-16),
library/core/src/ops/range.rs:83-93, derives Clone for start/end; usize clone
is identity. Source SHA256:
5d791bd2ee8997e93ac72c35db831815d9acbb7aed05cd1539799b7677a13d20.
See lean/refine/contracts/TrustedStd_rangeClone.lean. The final hsem and its
complete #check hypothesis list are not yet available.

## Validation and host coordination

Every compile checks HOLD before launch and uses the lane's only capped
scope: FV_CAP_G=8 fv_slot.sh, MemoryHigh=6 GiB, MemoryMax=8 GiB,
MemorySwapMax=0, lean -j1 -M7000 -DElab.async=false. No resource, recursion or
heartbeat limit is raised. Failed diagnostics, including simp recursion,
are retained with their exact source hashes; proofs are restructured before
retry. No memory kill occurs in the recorded attempts.

The first ten-round compile waited approximately eleven minutes for the
shared load-admission threshold. Review at ten minutes found admission-only
waiting, no compiler process or Lean RSS growth; no cap was increased. The
job then reported a binder syntax error, which was corrected before the
next attempt. No unchanged full regression is repeated.

At 22:18:14 UTC the lead placed HOLD for the X20 discriminant switchover.
The next compile was refused by the pre-launch HOLD check and did not
start. At 22:21:27 UTC HOLD remained in place. During HOLD work is compile-free;
recheck every three minutes. Further validations must use the lead's completed
corrected object environment. Earlier receipts identify the precise environment
actually used and are not represented as post-switchover validation.

EquationEndpoint, the source-to-wide matching-data terminal consumer and
exact transcript-linked hsem remain open. No model-domain counterexample is
claimed. Status: target not yet established.

## Checked handoff at the lead HOLD

The merged tree's message was amended to the required footer; its final merge
revision is 6ffa2c2f451. The earlier cb74e31d164 launch revision in the receipts
is the exact revision used at those launches; the amendment changes no source.

Ten new modules have a clean exit-zero compile at their exact committed
content hashes. FINAL.json selects those attempts; VALIDATION.md gives wall,
RSS and swap per target. COMPILES.json retains all attempts and full stdout.
STATEMENTS.md gives every complete statement and file:line in these modules.
AXIOMS.json records the 61 printed results and their exact accepted axiom sets.
No pinned external axiom occurs in these new printed results: only subsets of
propext, Classical.choice and Quot.sound. The generic field lemmas used by the
printed composed transport results are included transitively in those audits.
There is no successful final-source compile containing sorryAx.

The three checked model transport endpoints are map_scalarLaneAt,
map_copyEvaluateWithSelectors and map_poseidonScalarResidual. They preserve
the existing model's exact expressions under a field homomorphism. They do
not prove native public_digest_packed or native copy windows, and introduce
no SemB replacement, trust contract or implementation-result hypothesis.
The Poseidon constant transport only selects bounded table cells and maps
numeral casts; it does not evaluate a permutation or a large recurrence.

DEPENDENCIES.json resolves the checked refinement import closure by reference:
460 source/object-source pairs match, with no mismatches. It includes the
previous round-nine focused audit as reused evidence, not a new compile.
These are the objects resolved on the recorded pre-X20 path. This inventory
is not a post-X20 coherent replay. No final frozen manifest, package build,
Rust/SBF gate or unrelated runtime suite ran.

The lead HOLD remains present at 22:38:54 UTC, explicitly permitting only the
lead's rebuild-x20 job to compile. The lane has no queued or running scope.
Its footprint, including retained draft source, is 94,948,329 bytes, below
3 GB. A final read-only SHA256 check again matches all four pinned emission
hashes. No compile has been launched since HOLD was observed.

Ten uncompiled continuation drafts are retained outside this head, with
names, exact hashes and locations in DRAFTS.json. Local directory:
`/tmp/p2-sem-round10-drafts-20261116`; host directory:
`W/p0/sem/quarantine/round10-source-drafts`. They include the concrete wide
terminal/basis transport, composition lane sum, strengthened row consumers,
wrapper selection, strict polynomial/initial-claim joins, ten final-alpha
equations, and their proposed audit. They are explicitly **not** committed
proof claims. Restore and compile the smallest dependency first only after
the lead clears HOLD and confirms the post-X20 LEAN_PATH; reconcile/merge
any new lead source environment before doing so.

This round is partial. The symbolic boundary/evaluation source helpers,
one-round wide codec equations, all ten native call extractions, and the
three general model transports are checked. The concrete source-to-wide
matching-data terminal, EquationEndpoint, and Context-guarded exact
Messages.transcript(msgsOf) hsem with its complete #check hypothesis list
are not established. No conclusion is assumed in their place. The next
concrete deliverable is the post-X20 concrete terminal/lane transport, then
the strict ten-equation and masked matching-data joins and the DIG assembly.

Status: target not yet established.

## Unchanged SemB consumer shapes

For the pending source terminal consumer, p : SemanticPublic and lambda,
chi : native QM31 are fixed actual caller parameters. The two premises are
exactly the following (copied from the unchanged round-nine consumer).
There is no composition or EquationEndpoint conclusion in either premise.

```lean
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed p o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 lambda chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 lambda) (absQM31 chi)
          p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
```

compositionCopySource remains the unchanged adapter:

```lean
do
  let v ← copy_variant p.variant
  aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
    a h1 s lambda chi p.transition.live_snapshot.next_pair_index v
```

They are split implementation obligations, not trust axioms. Source/public
and canonical challenge domains required by their producer remain caller
obligations when these facts are instantiated. No SemB implementation proof
is claimed in this lane.

Status: target not yet established.

## Landing review

Read-only review from `/Users/dominic/ZK/.worktrees/future-version`:
`python3 -I /Users/dominic/aspis-lead-infra/review_landing.py 8c54363f2ec`.
Exit 0. The reviewed head adds 10 Lean files and 9 records. All 10 sources
have a matching clean exit-zero compile entry and bind-first evidence.
Both “without” lists are empty. No final-source exit-zero entry contains
sorryAx. No forbidden source construct, raised limit, out-of-scope change,
co-author line, or trial-merge conflict is reported. Largest blob: 616,291
bytes. The failed-attempt axiom diagnostics remain in the complete receipts;
they are not accepted proof evidence.

The review is an evidence/landing check of the pre-X20 results. It does not
remove the documented HOLD, certify a post-switchover replay, or establish
EquationEndpoint/hsem. This follow-up changes records only and does not
justify repeating an unchanged proof regression.

Status: target not yet established.

## Lead review of round 10 (zk-11, 16 November 2026)

Accepted as partial progress (pre-X20 evidence). Proved: the symbolic boundary and evaluation refinements, one-round wide polynomial equations, extraction of all ten native round calls, and model field transports. Three standard axioms only. review_landing.py at 849a9d73ce0: 10/10 clean and bind-first. Canonical-input domains are retained on evaluation, and accepted-round results retain actual source/codec successes. Under the binding hsem rule, those successes must be DERIVED from the hsem guard at assembly, not surviving as parameters. Landing waits for recompilation on the switched (X20) environment.
Open: concrete wide-terminal matching, EquationEndpoint and the exact hsem.
Status: target not yet established.
