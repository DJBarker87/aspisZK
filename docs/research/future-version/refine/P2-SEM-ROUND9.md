# P2-SEM round 9

Merged origin/future-version first, producing 7dff22496cdf00d0543589fa87e1d9ffbb53ff44. Read
/Users/dominic/ZK/AGENTS.md completely and the round-eight lead review.
The current pin record includes later client-side prover change, owner-approved;
it explicitly retains the on-chain emission and hashes. This work uses only
that unchanged verifier emission. check_env.sh passed all four pinned hashes.
The locally inspected verifier Funs.lean also hashes to
7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3.
No Rust, emitted Lean, Aeneas library, existing proof module, model source,
AspisSemB-prefixed file, or wallet key was changed.

This is partial progress. The complete packing identity and accepted-run
composition/terminal consumers below are proved; carried native fields are
proved. EquationEndpoint and the exact transcript-linked hsem are **not**
proved or assembled. Neither is hidden in a new hypothesis.

## Packing identity and the existing model interfaces

AspisSemanticWindowAlgebra and AspisSemanticScalarWindows prove symbolic
zero-extension, append and weighting, and the decomposition of the existing
R0P.SemSource.scalarLaneAt into schedule, path, value, occupancy, digest and
asset windows. Occupancy overlaps exactly slots 0..11. Slots 94 and 95 are
zero. Family values and field recurrences remain symbolic; only list lengths
and bounded indices are evaluated. AspisSemanticWindowPacking isolates the
eight digest coordinates at groups 21 and 22.

semanticPackedValue_model (AspisSemanticPackedModel.lean:17) identifies the
complete round-eight native tensor expression with the existing scalarLaneAt
packing at the actual point selectors. It requires only canonical point
coordinates and their actual successful boxed_at_point equation. It derives
the marginal/path selector and schedule identities rather than assuming them.
semantic_packed_model_refines composes this identity with the actual native
semantic_packed refinement, proving success and canonicality of all 24 words.

AspisSemanticExactPacking constructs an instance of the existing PackBasis
in QM31Exact over the range of the composed M31→CM31→QM31 embedding. Its
independence is proved by the four coordinates, without an independence
hypothesis. semanticPackedLane_scalar is an equality to the exact existing
R0P.semanticPackedLane. That model function has a Boolean-row/trace interface;
for arbitrary points the relevant existing interface is SemSource.laneAt.
semantic_laneAt_scalar proves the equality for that interface, and
semantic_packed_laneAt_refines gives the actual source result at its semantic
branch (indices 4..27). No model definition was replaced or weakened. These
results use the retained QM31 exact carrier; they do not yet establish transport
to R3SemanticRemainingJoins.terminal in WideExact.

## Composition and terminal consumers

selected_claim_address proves both wrapping operations exact for every address
in the selected 3-by-28 domain, on either supported Usize width.
selected_claim_refines and composition_openings0/1/2_read and
composition_mask_read prove the four actual from_fn arrays in source order.
The generic composition_array_cells lemma has a per-cell source equation;
every such equation is discharged at these four concrete callers. It is not
an open endpoint premise.

composition_horner_refines proves the actual prepared multiplier and both
Horner loops: Poseidon groups 0..3, then semantic groups 0..23, then the copy
residual at degree 28. poseidon_selectors_refines proves the actual high-range
sum and low-array adapter. No selector, Horner result, or source success is
assumed by those helper refinements beyond their stated arithmetic domains.

composition_parts_model_refines is an **accepted-run source-to-local-model
consumer**. From an actual successful composition_parts call it proves the
complete Horner value, canonicality, the c1 and mask arrays, g=claims[27],
h1=claims[26], and the model copy-active value. It keeps invalid-amount and
transition checks in the source call; its proof eliminates their error branches
using actual success. It does not prove success for arbitrary malformed public
inputs, nor equate the local QM31 expression with the wide matching-data
terminal. terminal_parts_model_refines consumes the same actual composition
and proves the emitted equality weight plus both h1 mask terms, including
all arithmetic calls and canonicality. Its domain is the actual successful
terminal_parts call, with canonical claims, point, theta, zerocheck point,
mu and public asset/defaulted amount. These are accepted-call refinements,
not an unconditional full-emitted-domain acceptance equivalence.

## SEM-B interfaces (open named implementation facts)

No SEM-B kernel is proved here. The round-eight instantiated digest shape is
unchanged in semantic_packed_model_refines and semantic_packed_laneAt_refines:

```lean
(SemBFact_public_digest_packed :
  ∃ digests : Array aspis_core.field.QM31 2#usize,
    public_digest_packed p o s = .ok digests ∧
    (∀ j, CanonQM31 (arrayAt digests j)) ∧
    (∀ j : Fin 2,
      absQM31 (arrayAt digests j) = semanticDigestGroup p o s j))
```

The composition/terminal consumers quantify that same fact over canonical
opening arrays and canonical high/low selectors, keeping p fixed. This does
not discharge any public-input producer domain. The exact quantifiers are in
the full statements file and the two consumer modules.

The copy fact requested at the consumer boundary has the exact name and shape:

```lean
(SemBFact_evaluate_with_selectors :
  ∀ (a : Array aspis_core.field.QM31 16#usize)
    (h1 : aspis_core.field.QM31) (s : Selectors),
    (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
    (∀ j, CanonQM31 (arrayAt s.high j)) →
    (∀ j, CanonQM31 (arrayAt s.low j)) →
    ∃ copy, compositionCopySource p a h1 lambda chi s = .ok copy ∧
      CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
      absQM31 copy.residual =
        (R0P.copyEvaluateWithSelectors
          (fun j => absQM31 (arrayAt a j)) (absQM31 h1)
          (absSelectors s) (absQM31 lambda) (absQM31 chi)
          p.transition.live_snapshot.next_pair_index.val
          (absVariant p.variant)).1 ∧
      absQM31 copy.active = R0P.copyActiveLiteral (absSelectors s))
```

compositionCopySource is only the two literal calls:

```lean
do
  let v ← copy_variant p.variant
  aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
    a h1 s lambda chi p.transition.live_snapshot.next_pair_index v
```

Here p, lambda and chi are fixed actual caller parameters. Supplying this fact
requires SEM-B's kernel proofs and their caller domains at those same parameters
(in particular any public/index and challenge canonicality domains needed by
the producer). This record does not assert the fact for arbitrary malformed
p/lambda/chi. It is the requested copy evaluator interface, not a new trust
axiom. Its producer must compose the separately owned optimized copy kernels;
no P2-SEM composition, terminal or EquationEndpoint conclusion is included.

## Carried fields and remaining endpoint work

verify_finish_carried_fields (AspisSemanticCarriedFields.lean:11) projects the
actual native constructor: sem.claims, sem.extra, sem.before_z1, sem.roots,
sem.alpha, sem.z, and sem.challenges. Both roots are exact: prefix.c1_root and
the actual successful record-two payload conversion. The statement retains
the Prefix.payload, try_from and unwrap equations rather than assuming their
bytes. verified_carried_fields lifts this through verify_unobserved and retains
the successful actual Prefix.parse call. No contract or canonicality premise
is needed for these control-flow projections.

The landed semantic_claims_values and packed_semantic_values already provide
the claims/extra/before_z1 reader and alpha/circle model identities; they are
reused dependencies, not new results. The native carried-root result is not
yet a complete matching-data root alignment theorem.

Still required for task 3: the ten source sumcheck arithmetic equations and
the wide terminal/matching-data transport, then EquationEndpoint at the exact
strict row expression. Inspection locates the next arithmetic source helpers
at r1_semantic.semantic_boundary (pinned Funs.lean:23261) and semantic_value
(pinned Funs.lean:23196). semantic_boundary starts with coefficient
zero and adds all 28 coefficients, so its required symbolic result is
2*c0+sum(c1..c27), i.e. p(0)+p(1). Its four U64 channel sums need explicit
no-wrap bounds, not concrete coefficient normalization. semantic_value is
the 28-coefficient descending mul_add Horner loop. Neither helper has a
landed refinement in this import closure. Next deliverable: those symbolic
boundary/evaluation refinements, followed by the ten-round equation consumer.

Task 4 remains open. The focused audit checks the landed DigFact_readers
(including full Guard) and DigFact_relationInputs at their exact types.
They are available on the same corrected closure. No DigFact_guard,
relation-input hypothesis, EquationEndpoint hypothesis or assumed hsem was
introduced. The intended final transcript remains exactly Messages.transcript
D X mpub (codecModelBytes proof) parsed H 40, whose messages are msgsOf; no
free transcript replaces it. No model-domain counterexample was found.

## Hypotheses and validation

Every full theorem statement and file:line is in P2-SEM-ROUND9-STATEMENTS.md.
Model window and basis lemmas are mathematical/model theorems. Cell, array,
selector and Horner lemmas are bounded local source-helper refinements.
Packing is a conditional complete native source-to-model result; composition
and terminal are conditional accepted-call consumers in the retained carrier;
carried-field theorems are native control-flow projections. None establishes
EquationEndpoint, hsem, a composed security theorem, or the release target.

Remaining top consumer hypotheses: CoreArraySliceOps.arrayMap (HM-D),
TrustedStd.rangeClone, the arithmetic canonicality domains listed above,
actual point-selector success where explicitly stated, the actual successful
composition/terminal call for accepted-call refinements, and exactly the two
named SEM-B facts. These are source domains, authorized library contracts or
the explicitly split implementation kernels. Generic helper premises are
fully discharged by their actual callers. No PlatformWord64, Booleanity,
assumed selector identity, assumed source polynomial equation, or assumed
composition/terminal model value is a premise.

P2-SEM-ROUND9-COMPILES.json records every attempt's exact target/argv,
source SHA256, launch revision, full LEAN_PATH, exit, wall, RSS, swap,
limits/admission and full stdout including #print axioms. FINAL selects a
clean exit-zero compile for every final new source. VALIDATION gives the
readable per-file table. The source hash identifies the checked working
content at its recorded launch parent; it is not a claim that uncommitted
content was already at that parent revision.

Every compile checked HOLD immediately before launch, ran as the lane's only
scope through FV_CAP_G=8 fv_slot.sh, with MemoryHigh=6 GiB, MemoryMax=8 GiB,
MemorySwapMax=0 and lean -j1 -M7000 -DElab.async=false. No cap, heartbeat or
recursion limit was raised. Failed diagnostics were corrected by source
changes, including symbolic congruence/normalization instead of expanding
tower expressions. No memory kill occurred. All successful jobs used zero
swaps. The focused final audit passed P2-SEM-r9-audit-1 (exit 0, 1.93s,
4,488,668 KiB RSS, zero swaps). It was not an unchanged full regression.
The final environment check again passed all four hashes; lane footprint
was 84,731,144 bytes, below 3 GB. No package, frozen-manifest, Rust gate or unrelated runtime suite ran.

AXIOMS maps every printed external to its pinned declaration and trust row,
reusing the registry mapping audited by P0-DIG round 17. Only the standard
three and pinned external declarations occur in final successful results.
No successful final source uses sorryAx, ofReduceBool or a non-emission axiom.
DEPENDENCIES inventories hash-matching reused source/object pairs by reference;
no object tree was copied and no cache evidence is represented as a new build.

Status: target not yet established.

## Landing review

New sources and their exact checked hashes are committed at d3fa1d7030b.
Read-only review from /Users/dominic/ZK/.worktrees/future-version:
`python3 -I /Users/dominic/aspis-lead-infra/review_landing.py d3fa1d7030b`.
Exit 0: 16/16 new Lean files have a clean exit-zero entry and 16/16 have
bind-first evidence. Both “without” lists are empty; every source hash is
recorded. No successful final-source entry contains sorryAx. No unsound
source constructs, raised limits, outside-scope change, co-author line, or
trial-merge conflict is reported. Largest new blob is 436,108 bytes.
The dependency inventory covers 445 matching cached refinement/model source
pairs by reference, with zero mismatches. This evidence commit changes records
only and requires no repeated proof compilation.

The review is a landing/evidence check. EquationEndpoint, wide terminal
transport and the exact hsem remain open as described above.

Status: target not yet established.

## Lead review of round 9 (zk-11, 16 November 2026)

Accepted as partial progress. Packing is now proved equal to the existing model's laneAt and its semanticPackedLane row specialisation, so the round-8 local-tensor gap is closed. The composition and terminal consumers and the native carried fields are proved. Named SEM-B facts: SemBFact_public_digest_packed and the new SemBFact_evaluate_with_selectors (exact shape at lines 97-122, passed to P2-SEM-B). Library contracts are explicit, with TrustedStd.rangeClone listed as an addition beyond the five. review_landing.py at f256c454a86: 16/16 clean and bind-first; no unsound constructs; no raised limits.
Open: EquationEndpoint (symbolic sumcheck boundary/evaluation refinements, wide-terminal transport) and the exact transcript-linked hsem.
Status: target not yet established.
