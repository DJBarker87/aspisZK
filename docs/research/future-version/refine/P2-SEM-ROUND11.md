# P2-SEM round 11

Merged origin/future-version first; compile launch revision `59df1752ef96135657c258ae39d139112a10c76c`.
Read /Users/dominic/ZK/AGENTS.md completely and host p0/sem/LEAD-NOTES.md.
The X20 gate failed; the unchanged bind-first verifier path is the environment
of record. Host HOLD was absent before the first launch and is checked before
every launch. check_env.sh passed all four pinned emission hashes.

All new modules are under lean/refine; no existing Lean source, AspisSemB*
module, Rust, emission, Aeneas/library source or wallet key is changed. The
native public-digest and copy implementation obligations remain the exact
SemBFact_public_digest_packed and SemBFact_evaluate_with_selectors premises
from rounds 9–10. No implementation bridge assigned to P2-SEM-B is proved here.

Every attempt uses the lane's only FV_CAP_G=8 scope, no swap, lean -j1 -M7000
-DElab.async=false, the corrected bind objects before env and x6, and the
DIG/ABS/CODEC/PARSE/ACC/WTS object references already used in round 10. The
complete path is in each ROUND11-COMPILES.json receipt. Dependency object trees
are not copied. Sources on the host are replaced through .new plus rename.

## Focused draft validation

The concrete wide transport proves both i/u basis identities from coordinates
and maps the unchanged model terminal. The composition identity retains the
29 lane order and symbolic finite sums. Its proof explicitly splits List.ofFn
into 4, 24 and 1 cells; no concrete field arithmetic is normalized.

The strengthened composition/terminal consumers identify all three opening
rows at offsets 0, 28 and 56, plus mask columns 16..25, g=27 and h1=26.
Point-selector success is derived inside both consumers from canonical input.
Their actual source composition/terminal success remains an explicit local
source domain, to be derived from the accepted semantic continuation at hsem.

The terminal wrapper selection theorem proves columns 0..27 are selected from
each of three physical 29-column claim rows. Constant division/remainder by
28 are proved safe. terminal_qm31_model_refines joins these actual rows to the
existing QM31 terminal. It is conditional on its stated canonical native
domain, actual public adapter and native terminal success, and the two SemB
facts; it is a local source-helper refinement, not EquationEndpoint or hsem.

Failed draft attempts are retained, including uncompiled/failed axiom output;
none is accepted evidence. No resource or heartbeat limit was raised. The
terminal wrapper's final definitional comparison initially unfolded field
powers (diagnostic Nat.rec/npowRec); it was replaced by explicit row/h1
identities and reducible-transparency comparison. The replacement compiles
under default limits. There was no memory kill. Review of the repeated local
failure isolated this comparison; no cap was increased and no unchanged
regression was rerun.

EquationEndpoint and exact hsem are still under construction. No weaker
endpoint or success/canonicality package is assumed in their place.

Status: target not yet established.

## Additional checked source and reader joins

The strict row-14 claim and ten polynomial rows now discharge the framing,
codec and coefficient domains of semantic_rounds_model_equations. No separate
native boundary or evaluation success is assumed: these are extracted from
the accepted round calls. The final alpha array is related to every one of
its ten writes symbolically. The reader-payload theorem strengthens the
existing list representation by retaining the exact per-row codec decodes;
it does not change the reader, payload, model polynomial or callback.
semantic_rounds_reader_equations then proves the three equation clauses for
the reader's own universally quantified claim and polynomials. Its terminal
is still the returned native running value, and its alpha is still the native
array. It is not EquationEndpoint.

verify_finish_arithmetic_source extracts the reached native terminal, both
mask-selection arrays, mask call, eta multiplication, both additions and the
checked equality running=masked from successful verify_finish_unobserved.
The comparison is native word equality; no canonicality is required for that
control-flow extraction. verified_begin_source likewise derives the actual
begin call and finish continuation from verify_unobserved success.
begin_challenge_values proves canonicality and sampled values for all fifteen
actual challenge outputs, including all ten mutable zc cells. A new symbolic
mutable-array continuation lemma avoids expanding setters in the large
continuation. Constant 0..9 bound proofs are isolated from the source context;
no recursion or heartbeat limit was raised.

verify_finish_masked_model joins the actual source selections, original
terminal, selected mask, eta multiplication, extra[28], and final comparison
to the existing wide terminalZ(maskClaimsR0), using the actual carried
sem.claims, sem.extra and sem.alpha. The local source domain still explicitly
requires canonical claims/extra and initial arithmetic challenges, canonical
asset/amount, actual public adapter success, and the two SemB facts. Native
terminal/mask/arithmetic successes are derived from finish success. The final
Context theorem must derive those canonical domains from the accepted begin,
strict readers and public serializer; they are not permitted hsem premises.

public_fields_loop_canonical proves precisely the remaining iterator suffix
is canonical after a successful native field scan. It makes no claim about
an already consumed prefix. public_fields_canonical starts the iterator at
zero and therefore proves the whole slice canonical. Its symbolic one-step
body theorem preserves the untouched recursive loop rather than rewriting
its comparison throughout the recurrence. Failed drafts and their exact
hashes remain in COMPILES.json; only final-source exit-zero entries without
sorryAx are accepted.

## Assembly interface finding (not a model counterexample)

The merged AspisAcceptanceJoin.lean:63 hsem family takes hpub and parseSummed,
then SemEndpoint's buffered parser/verify_unobserved/Prepared.new antecedents.
AspisJoinInterface.lean:34 Context additionally requires the actual
prepare_packed success. AspisDigRelationInputs.lean:14 currently requires
that Context, as does DigFact_preparedAlignment. The buffered parser cut
explicitly excludes the preceding heap.filled allocation
(AspisParserBufferedPath.lean:8). The allocator contract
AllocatorABICompilerSourceToELF_tryReserveExact.lean explicitly preserves
returned initialized contents on Ok/Err and does not promise allocation
success. Consequently no prepare_packed allocation-success premise is added
or silently derived from this contract.

This is an interface gap in the requested composition, not a counterexample
to SemEndpoint and not a cryptographic assumption. A sufficient DIG interface
is the same RelationInputs/rho conclusion on the existing native source guard:
hpub, parseSummed, packedBufferedParsePath, abstractPackedParsed equality,
verify_unobserved success, Prepared.new success, and the exact q/input reader
equations. Those successes already are SemEndpoint's antecedents; this
strengthens the reusable DIG producer without weakening the model or adding
an allocation guarantee. A question requesting the applicable newer interface
was sent while EquationEndpoint work continues. The current Context-only
producer is reused where Context is available. Exact hsem remains open.

The initial merge message was amended to the required footer at c5f8953aa8f.
Earlier receipts accurately name launch revision 59df1752ef9; the amendment
changes no source content.

Status: target not yet established.

## Checked EquationEndpoint and Context composition

`Messages.context_equation_endpoint` now proves the unchanged
`R3SemanticRemainingJoins.EquationEndpoint i.decoded
((typedRows parsed q (Messages.transcript D X mpub (codecModelBytes proof)
parsed H 40)).take 33) i.data` from the actual `Join.Context`.
`Messages.context_semantic_endpoint` composes it with the landed
`DigFact_readers` and `DigFact_relationInputs`: full Guard (tag, Schedule,
Fields), matching read, query decode, RelationInputs, canonical rho and rho
alignment are outputs on the same q/i and actual prepared object. Neither
arithmetic is re-proved in the DIG-owned relation-input join nor is an
AspisSemB* file changed. This Context composition is **not** claimed to be the
separate acceptance_join hsem family printed in CHECKS.log.

Full statements with file:line and limits are in ROUND11-STATEMENTS.md.
The complete `#check @` list is in ROUND11-CHECKS.log, including packing,
composition, terminal, carried-field declarations, both Context endpoints,
the landed DIG interfaces, acceptance_join and the printed SemEndpoint body.
Only Context, named SEM-B facts and named library contracts remain hypotheses
of the two Context endpoint theorems. The local helper theorems retain their
explicit local domains as recorded; no helper's success premise is promoted
to an endpoint premise.

### Hypotheses and how the native domains are discharged

The endpoint contracts are CoreArraySliceOps.sliceArrayNe,
CoreArraySliceOps.arrayMap, CoreOptionResultCombinators.unwrapOrElse and
TrustedStd.rangeClone. The first three are among the existing five OCA
contracts. rangeClone is the explicit ADDITION: TrustedStd /
Range<usize>::clone in verifier trust map d634ff96a62, pinned rustc
1.100.0-nightly (923c95cdf 2026-09-16),
library/core/src/ops/range.rs:83-93. Derived Clone copies start/end usize;
usize clone is identity. Pinned source SHA256:
5d791bd2ee8997e93ac72c35db831815d9acbb7aed05cd1539799b7677a13d20.
No allocation-success or PlatformWord64 hypothesis is introduced.

The exact two SEM-B producer shapes are the parameters named
SemBFact_public_digest_packed and SemBFact_evaluate_with_selectors in
context_finish_model, context_terminal_values, context_equation_endpoint and
context_semantic_endpoint; all are fully printed in CHECKS.log and repeated
verbatim in STATEMENTS.md. The digest shape is scoped to the actual successful
native public adapter and takes the seven native public-array canonicality
domains, opening z/succ_z/xor12_z and selector high/low domains, returning the
native two-cell packed result, its canonicality and semanticDigestGroup values.
The copy shape takes the actual public adapter, canonical lambda/chi,
canonical a/h1 and high/low selectors, returning compositionCopySource success,
canonical residual/active and the unchanged copyEvaluateWithSelectors and
copyActiveLiteral identities. These are implementation obligations delegated
to P2-SEM-B, not additional cryptographic axioms. This is the complete shape
needed by this lane; the larger-domain canonical-opening antecedents are
retained for compatibility with the existing local consumers.

The ten DIG/SEM-B canonical groups are discharged internally:

- high and low selectors: point_selectors_model in composition_parts_rows_refines;
- openings z (and succ_z/xor12_z): canonical source claims plus the three
  checked row-selection identities;
- anchor, nullifier, present recipient, change, snapshot frontier, next_root
  and next_frontier: public_semantic_input_canonical, from the actual successful
  public serializer's field scans and twenty frontier scans.

Asset and optional amount canonicality and native/model public equality:
public_semantic_projection, using the same serializer and Context's actual
input reader. All fifteen initial challenge values and canonicality:
packed_begin_record_values / packed_begin_view_values and
begin_challenge_canonical, from actual verify_unobserved success. sem.claims,
sem.extra and sem.before_z1 domains: context_semantic_claims via the landed
strict row decodes and semantic_claims_values. sem.alpha and sem.z sampling
and prepared alignment: the landed DigFact_preparedAlignment and actual
Prepared.new field identities. The roots, claims, extra, before_z1, alpha and
z retention remains the checked verify_finish_carried_fields and
verified_carried_fields declarations; their full checks are included.

The accepted finish yields every native terminal, selector/composition,
mask-selection, mask-evaluation, eta multiplication, addition and comparison
success through verify_finish_arithmetic_source and verify_finish_masked_model.
The last comparison supplies running=masked; the terminal is then identified
with the existing reader's four Y rows, public and challenges by
masked_terminal_reader. semantic_rounds_reader_equations supplies the initial
boundary sum, nine successive boundary/evaluation equations and final
polynomial evaluation for the reader's own claim and coefficient polynomials.
No boundary/evaluation or model acceptance fact is assumed.

### Focused proof failures and replacements

The initial monolithic endpoint elaborated but its kernel check reported deep
recursion. Separating the representation-only terminal join isolated the
remaining problem to extracting the public statement through take33 and
transcript erasure: a `change` caused reduction through the forty-step
protocol. The replacement context_decoded_public rewrites
`take33_transcript40` and `transcript_statement` before any such conversion.
The focused helper, native finish, terminal bridge, EquationEndpoint and
Context composition then pass with unchanged recursion/heartbeat/resource
limits. No failing declaration or its automatically reported self/sorry
placeholder is accepted evidence. COMPILES.json retains these failures.

One scp returned 255 before contextpublic-1 could start; no host compile was
launched and no receipt exists for that name. After more than sixty seconds,
contextpublic-2 passed. The first audit had an unsupported pp.width display
option; removing that option is the sole source change for its second attempt.

### Exact hsem handoff remains open

The interface finding above remains unresolved in the merged source. The
complete Context composition is now available, but adding Context (or
prepare_packed allocation success) as a new premise to the acceptance_join
hsem family would change the requested target. No such theorem is labelled
hsem here. The next deliverable is a DIG source-guarded producer with the same
RelationInputs/rho and prepared-alignment outputs on SemEndpoint's actual
buffered-parser/verify_unobserved/Prepared.new guard, followed by final hsem
assembly. Public parsed existence also must be obtained from that accepted
source guard when Context's input reader is unavailable. No model definition
or trust contract has been strengthened to bypass either obligation.

Status: target not yet established.

## Closing validation and landing review

Proof/source commit: `1923debe514`. Every ROUND11-FINAL.json source hash maps
to the identical Lean file in this commit; earlier launch-parent revisions in
COMPILES.json are preserved rather than rewritten. The 38 new modules have
clean final-source focused compiles. The final focused manifest/check audit is
P2-SEM-r11-round11audit-2: exit 0, wall 0:05.87, peak RSS 4,505,180 KiB, swap 0.
The maximum accepted focused peak is 4,716,184 KiB (beginvalues-7). Every job
used FV_CAP_G=8 / MemorySwapMax=0 and the recorded bind-first verifier path.
Only propext, Classical.choice, Quot.sound and the explicitly mapped pinned
emission externals occur in accepted axiom output. The external declaration
registry hashes and each external's trust row are in ROUND11-AXIOMS.json.
The 506 imported local source/object pairs in ROUND11-DEPENDENCIES.json all
hash-match; their already-checked objects are reused by reference.

From `/Users/dominic/ZK/.worktrees/future-version`, read-only review command:
`python3 -I /Users/dominic/aspis-lead-infra/review_landing.py 1923debe514`.
Exit 0. Trial merged tree `703b21499257`; additions only, none outside the
permitted directories. All 48 Lean files brought by the complete lane landing
(including the ten prior round-10 files) have recorded hashes and clean exit-0
compiles, all bind-first. Every "without" list is empty. No exit-zero entry on
a committed source shows sorryAx; no unsound constructs, raised limits,
co-author lines or merge conflict. Largest blob 2,370,445 bytes. The review's
aggregate axiom histogram includes retained failed-attempt diagnostics; those
are not final evidence. The separate accepted AXIOMS/FINAL manifests select
only clean final-source attempts.

This record-only closing commit changes no Lean source or environment, so no
unchanged compile or regression is repeated. Exact hsem remains open for the
source-guarded DIG/public interfaces described above. The checked Context
EquationEndpoint and complete Context composition are ready for lead review.

Status: target not yet established.

## Lead review of round 11 (zk-11, 17 November 2026)

Accepted: a major step. EquationEndpoint is PROVED, and so is the complete Context semantic composition, with native successes and canonicality DERIVED internally (the binding hsem rule). Remaining explicit assumptions: the named SEM-B facts (SemBFact_public_digest_packed, now landed and proved; SemBFact_evaluate_with_selectors, in progress) and library contracts. review_landing.py at 660d47ebfc1: 48/48 clean and bind-first; 506 reused dependencies hash-match.
The assembly interface finding is accepted and correctly handled. The acceptance-join hsem family's guard is SemEndpoint's BUFFERED parser path (hpub, parseSummed, verify_unobserved, Prepared.new). The landed DIG producers (DigFact_relationInputs, DigFact_preparedAlignment) are stated on Context, which additionally requires prepare_packed's allocation success. The allocator contract (tryReserveExact) deliberately promises no success, so Context cannot be derived from hsem's guard, and adding it would change the target. The lane added nothing. Right.
Disposition: a NEW source-guarded DIG producer (new modules; the landed Context producers stay untouched) with the same RelationInputs/rho and prepared-alignment conclusions on SemEndpoint's buffered guard, plus the public-parsed existence from that guard. Then the final exact hsem, waiting only on SemBFact_evaluate_with_selectors.
Status: target not yet established.
