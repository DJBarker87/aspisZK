# Round 5 — PublicEndpoint

16 November 2026; lane `aspis/r-bind-20261116`.
The first git operation was `git merge origin/future-version`: fast-forward
`93bec5a0b55` to `52c2bb652e4e59aa051fdd48d687a6a3b710ec3a`.
That revision contains the shared join interface and acceptance join. No existing
Rust, emitted Lean, model, library, or shared join source was changed.

## Exact result and composition

`BindPublicEndpoint.lean:12`, `AspisRefine.Join.public_endpoint`, proves:

```lean
theorem public_endpoint (pub : Public) : PublicEndpoint pub
```

The unchanged definition expands to:

```lean
PublicPre pub → ∃ mpub : Semantic.ModelPublic,
  Semantic.absPublic pub = .ok (some mpub) ∧
  (∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) ∧
  mpub.tag = 2
```

`PublicPre` is exactly existence of an emitted terminal statement `s` with
`validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ())` and
`semantic_public s = .ok pub`. Before this round, `acceptance_join` required
`hpublic : PublicEndpoint pub`; now `AspisRefine.Join.public_endpoint pub`
supplies that same hypothesis. Its quantifiers, carrier and conclusion are
unchanged. Other hypotheses of `acceptance_join` remain separate obligations.

The actual terminal validator invokes the payment encoder and transition
encoder. Successful payment encoding supplies successful payment validation.
The payment checks prove canonical anchor, nullifier and asset coordinates;
the transfer checks add recipient and change; the withdrawal checks add change
and `0 < amount < 2^30 < 2147483647`. Canonical injectivity then gives
`absM31 amount ≠ 0`. The transition encoder invokes snapshot and afterstate
validators, whose digest/frontier checks supply `CanonTransitionBytes`.
The bounded loop proofs are symbolic; their wrapping increments are proved
not to wrap on either supported platform width. No width hypothesis is used.

Destination shape is unconditional from the actual variant constructors:
`BindPublicEmission.transfer_destination_shape` and
`withdrawal_destination_shape` are reused unchanged. Arrays supply their
32-byte binding lengths. The corrected `public_transfer_model_bytes` /
`public_withdrawal_model_bytes` joins and parser round-trip theorem then give
the full public parse. Corrected wire lengths 1520/1524 discharge the frame
bound. The checked abstraction preserves the complete emitted byte list and
sets tag 2. No serializer-equality, parser-success, canonicality, transition,
amount, destination-shape, platform-width, or external-contract hypothesis
remains beyond `PublicPre` in the endpoint.

No missing Rust validation precondition was found. These are accepted-run
source-helper refinements and their composed public endpoint, not a proof of
other semantic, fold, weight, final-sumcheck, Merkle, or probability endpoints.
The intermediate encoder lemmas extract reached validation calls; they do
not assert complete encoder value semantics or require evaluating their
fixed output buffers.

## Checked abstraction and corrected objects

`AspisSemanticPublic.lean` needs no correction. Its source hash is
`e51440be25a602f3b3c609e88101c8ce52a71c9704fdd874362c5b4afcdac12d`;
its corrected-object round-4 compile is
`R-BIND4-AspisSemanticPublic-1794843843964728596`, exit 0, wall 1.70 s,
peak RSS 4,191,888 KiB, swaps 0. That compile already placed `p0/bind/objs`
before the old environment/model sets. It is reused, not rerun unchanged.
`BindPublicEmission` also hash-matches its corrected round-4 successful
compile. Their full commands, LEAN_PATH, hashes, metrics and audits are in
[corrected-predecessors.json](r-bind/round5/corrected-predecessors.json).
The new byte-map identity in `abstract_serialized` connects the exact map
written in `absPublic` to the serializer helper's byte map.

The read-only environment check passed for both programs. Verifier source
hashes were checked before use: Funs
`7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3`,
Types `83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40`.
Only the verifier emission was on the compile path.

## Theorem statements, premises and scope

[statements.json](r-bind/round5/statements.json) gives every full source
statement, file:line and source hash. The table states what each proves and
its complete premise justification. Array membership, CanonM31 and
CanonTransitionBytes have their unchanged landed meanings. Actual successful
emitted-call equations below are local source-call inputs, extracted from
`PublicPre` by the composed endpoint; they are not independent endpoint
assumptions. In particular no helper assumes decoded public success.

| Theorem (source link) | Establishes / limitation | Premises and justification |
|---|---|---|
| [validated_transfer_preconditions](../lean/refine/bind/BindValidatedPublic.lean#L12) | Actual terminal validator success discharges both transfer serializer preconditions. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [validated_withdrawal_preconditions](../lean/refine/bind/BindValidatedPublic.lean#L34) | Actual terminal validator success discharges withdrawal coordinate, transition, and nonzero-amount preconditions. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [abstract_serialized](../lean/refine/bind/BindValidatedPublic.lean#L57) | Actual successful serializer output within the frame bound has a checked abstraction preserving every byte and tag 2; no decode premise or conclusion. | Actual serializer success and 75 + output-byte-length ≤ L; discharged by the emitted byte equations and corrected wire lengths 1520/1524. |
| [validated_transfer](../lean/refine/bind/BindValidatedPublic.lean#L75) | Public abstraction, full corrected public parse, and tag 2 from terminal transfer validation alone. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [validated_withdrawal](../lean/refine/bind/BindValidatedPublic.lean#L94) | Public abstraction, full corrected public parse, and tag 2 from terminal withdrawal validation alone. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [payment_digest_canonical](../lean/refine/bind/BindValidationDigest.lean#L8) | Successful unrolled payment digest check implies all eight limbs canonical; does not claim completeness. | Actual emitted digest check = ok true; named canonical-coordinate validation domain. |
| [small_increment](../lean/refine/bind/BindValidationDigest.lean#L29) | Width-generic no-wrap value of the increment for i < 20; used at actual loop guards. | i.val < 20, supplied by the bounded digest/frontier guards (8/20). No PlatformWord64. |
| [tree_digest_suffix](../lean/refine/bind/BindValidationDigest.lean#L37) | Successful digest-loop suffix checks every remaining limb; no model semantic claim. | i.val + n = 8 and actual loop success. Actual caller is i = 0, n = 8. |
| [tree_digest_canonical](../lean/refine/bind/BindValidationDigest.lean#L73) | Successful tree-profile digest check implies all eight limbs canonical. | Actual emitted digest check = ok true. |
| [success_bind_iff](../lean/refine/bind/BindValidationPayment.lean#L10) | Pure monadic success inversion; no source or model assumption. | Arbitrary computation, continuation and value; no propositional premise. |
| [success_if_iff](../lean/refine/bind/BindValidationPayment.lean#L18) | Pure conditional success inversion keeping both branches opaque. | Arbitrary condition, its ordinary Decidable instance, branches and value; no propositional premise. |
| [transfer_encoder_validated](../lean/refine/bind/BindValidationPayment.lean#L48) | Successful payment encoding reaches successful transfer validation; no encoding-value claim. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [withdrawal_encoder_validated](../lean/refine/bind/BindValidationPayment.lean#L59) | Successful payment encoding reaches successful withdrawal validation; no encoding-value claim. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [common_canonical](../lean/refine/bind/BindValidationPayment.lean#L70) | Successful payment common validation gives anchor/nullifier/asset canonicality. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [transfer_canonical](../lean/refine/bind/BindValidationPayment.lean#L99) | Successful transfer validation supplies every public serializer coordinate precondition. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [withdrawal_canonical](../lean/refine/bind/BindValidationPayment.lean#L125) | Successful withdrawal validation supplies every public serializer coordinate precondition and nonzero model amount. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [frontier_suffix](../lean/refine/bind/BindValidationTransition.lean#L26) | Successful generic source-shaped frontier suffix checks all remaining nodes; source loops instantiate it literally. | i.val + n = 20 and actual source-shaped loop success. Actual callers are i = 0, n = 20; bad is the literal source error. |
| [snapshot_frontier](../lean/refine/bind/BindValidationTransition.lean#L58) | Successful snapshot validation supplies all 20 canonical frontier nodes. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [afterstate_canonical](../lean/refine/bind/BindValidationTransition.lean#L71) | Successful afterstate validation supplies canonical next-root and all 20 next-frontier nodes. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [snapshot_encoder_validated](../lean/refine/bind/BindValidationTransition.lean#L91) | Successful snapshot encoding reaches its validator, for every supplied slice; no output-value claim. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [afterstate_encoder_validated](../lean/refine/bind/BindValidationTransition.lean#L99) | Successful afterstate encoding reaches its validator; no output-value claim. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [transition_canonical](../lean/refine/bind/BindValidationTransition.lean#L107) | Successful transition encoding supplies exactly CanonTransitionBytes; no transition-relation refinement claimed. | Only the displayed actual emitted validation/encoding success equation; it is reached by the pinned terminal validation call chain. No external behavior contract. |
| [public_endpoint](../lean/refine/bind/BindPublicEndpoint.lean#L12) | Exact PublicEndpoint hypothesis required by acceptance_join; no other endpoint or security theorem is established. | Only PublicPre inside PublicEndpoint, exactly the brief's validated caller domain. |

## Validation actually run

Smallest changed helper first: digest, payment, transition, validated public,
then the exact interface endpoint. Seven newly landed interface dependencies
missing from this overlay were compiled in dependency order, unchanged:
AspisAcceptanceStages, AspisAcceptanceParserCut, AspisAcceptanceFinalStages,
AspisAcceptanceNativeCuts, AspisAcceptanceSemanticCut, AspisJoinParserBounds,
AspisJoinInterface. Their statements were not edited.

Every compile used a fresh attempt, checked HOLD, and ran through
`FV_CAP_G=8 bash W/fv_slot.sh <attempt> 300 lean -j1 -M7000 -DElab.async=false ...`.
Each receipt records the complete LEAN_PATH: `W/p0/bind/objs` first, followed
by the corrected `lean_path_verifier_bind.txt` sets. Scopes had 6 GiB
MemoryHigh, 8 GiB MemoryMax and zero swap. Only one lane scope ran at a time.
The source revision for this run is the merged revision above plus each
receipt's exact source SHA256.

[compiles.json](r-bind/round5/compiles.json) retains **all 39 attempts**,
including failures: exact target/command, source hash/revision, LEAN_PATH,
exit, wall, peak RSS, swap, cgroup limits, admission and stdout/axiom output.
There was no memory-killed job or raised cap. One error-producing transition
attempt was deliberately stopped (exit 143, 98.92 s, 4,729,136 KiB RSS) and
replaced after restructuring the tactic. Other failures were local elaboration,
constructor, syntax, or simplifier/heartbeat failures. The replacement
conditional lemma avoids broad simplification of the fixed output buffer;
no large concrete normalization was adopted. Successful dependent reruns
followed changes to the imported control-flow helper, not an unchanged full
regression.

Final changed-module results (all exit 0, swaps 0):

| Target | Wall | Peak RSS KiB |
|---|---:|---:|
| BindValidationDigest | 0:06.01 | 3,965,796 |
| BindValidationPayment | 0:05.56 | 4,207,496 |
| BindValidationTransition | 0:26.24 | 4,228,624 |
| BindValidatedPublic | 0:24.20 | 4,252,596 |
| BindPublicEndpoint | 0:03.78 | 4,434,172 |

[final-audit.json](r-bind/round5/final-audit.json) matches each final source
hash to its passing receipt and per-theorem axioms. The source/object audit
[reuse-audit.json](r-bind/round5/reuse-audit.json) checks all 172 local
refinement dependencies, including referenced ABS/CODEC/DIG/SEM objects,
against current branch sources and records exact object paths/hashes. The
corrected model objects and unchanged library/emission caches are reused by
reference. No object tree was copied. The lane footprint was 226,745,677 bytes
before the final small interface outputs, below 3 GiB.

No package-wide/frozen manifest, runtime, adversarial, Rust, SBF or
reproducible-build suite was run. This is focused proof validation, not a
coherent formal security release replay. No source covered by those runtime
suites changed.

## Axioms and trust rows

Every new theorem was audited. `public_endpoint` prints exactly:
`propext`, `Classical.choice`, `Quot.sound`,
`core.option.Option.Insts.CoreCmpPartialEqOption.eq`.
No new axiom, sorry/admit, native_decide or ofReduceBool occurs in a new source;
no external behavior contract is a premise. The option equality result is
followed as an arbitrary emitted result, not identified with mathematical
option equality. Its declaration occurs because the transition encoder is in
the source call chain. The new loops/byte joins themselves need only the
standard logical axioms except where that source declaration is retained.

The unchanged interface dependencies also print the following pinned
external declarations. [external-audit.json](r-bind/round5/external-audit.json)
verifies every one against the pinned native TypesExternal/FunsExternal
source, with declaration line and file hash. Trust rows below are those of
`research:docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv`.

| External axiom | Trust row |
|---|---|
| core.option.Option.Insts.CoreCmpPartialEqOption.eq | CoreOptionResultCombinators (HM-C) |
| core.result.Result.unwrap_or_else | CoreOptionResultCombinators (HM-C) |
| Slice.Insts.CoreCmpPartialEqArray.eq | CoreArraySliceOps (HM-D) |
| Slice.Insts.CoreCmpPartialEqArray.ne | CoreArraySliceOps (HM-D) |
| core.array.Array.map | CoreArraySliceOps (HM-D) |
| core.iter.traits.iterator.Iterator.any.default | CoreIteratorAny |
| core.ops.range.Range.Insts.CoreCloneClone.clone | TrustedStd |
| alloc.collections.TryReserveError | AllocatorABICompilerSourceToELF + TrustedStd |
| BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from | AllocatorABICompilerSourceToELF + TrustedStd |
| alloc.vec.Vec.into_boxed_slice | AllocatorABICompilerSourceToELF + TrustedStd |
| alloc.vec.Vec.try_reserve_exact | AllocatorABICompilerSourceToELF + TrustedStd |

## Handoff

Established: the exact PublicEndpoint hypothesis over the corrected carrier,
for every PublicPre public value. All requested emission preconditions are
discharged. No caller obligation beyond PublicPre was added. Reused corrected
P2-SEM abstraction and R-BIND byte/parser joins; ran focused compiles and all
new-theorem axiom audits. Remaining whole-acceptance blockers are the other
shared endpoints and the final coherent release replay. The next integration
is to supply `AspisRefine.Join.public_endpoint pub` at the `hpublic` argument
of `acceptance_join`.

Status: target not yet established.

## Lead review of round 5 (zk-11, 16 November 2026)

Accepted. This is the FIRST of the seven acceptance-join endpoints to be proved.
- public_endpoint (bind/BindPublicEndpoint.lean:12): `∀ pub, PublicEndpoint pub`, with no hypothesis. The PublicPre guard is inside the endpoint's own definition, and the stage-2 entry discharges it (rust_accepts_cut). The serializer and parser domains (canonical coordinates and transition, nonzero withdrawal, destination shape) are proved from validate_pool_v1_pair_forest_terminal_statement_v1, not assumed.
- Axioms: standard, plus core.option.Option.Insts.CoreCmpPartialEqOption.eq (CoreOptionResultCombinators, HM-C), whose declaration appears through the transition encoder. Its behaviour is not used, so no contract is needed.
- Note for review: BindPublicEndpoint.lean sets backward.isDefEq.respectTransparency false (and .types false). These are elaborator unfolding options, not kernel settings, so the kernel still checks the resulting proof term. They are recorded here so that they are visible.
Status: target not yet established.
