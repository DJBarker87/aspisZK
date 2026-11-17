# Round 84 — source widths and the classified first-read bridge

Status: target not yet established.

The requested conditional MODEL deliverable is installed. It is not a Rust
refinement, an instantiated-client security theorem, or a source-conformance
closure. Origin/future-version was merged FIRST (merge exit 0), incorporating
35afc7048347b8e01e9b6532c16415ccf07d1672. The complete root AGENTS.md, Round55's
thirteen obligations and the Round83 lead review were read. Client pin:
aee17fea8c4c1a015fe04de70cef1a283be2519e. All edited Lean files are NEW relative
to the landing target; only the explicitly requested master-record append
changes an existing file. No Rust, emitted Lean, Aeneas library, key or wallet
operation occurred.

## Source widths attached to the classification

Full pinned sources and SHA256s: RR-LEAN-ROUND84-INPUTS.json. These citations
and arithmetic are source inspection, not Lean proofs about emitted Rust.

| Source read | Exact source layout / width | Pinned source locations |
|---|---|---|
| C1 leaf | 0x10,0x71,value480,salt32; total514 | core/state_only_private_merkle.rs:10,40-46; core/r0/merkle.rs:15-16; host_commitment.rs:276-289,367-395. Four rows, each 26*4+16=120 bytes. |
| C2 leaf | 0x10,0xf1,value128,salt32; total162 | Same helpers: two sixteen-byte lanes per row, four rows. |
| Folded leaf | 0x10,0x72,value128,salt32; total162 | prover.rs:567-581; four 32-byte values, including the explicitly zero-filled suffix leaves. |
| Binary node | 0x12,left32,right32; total65 | multiproof.rs:19-21,49-50. The adopted binary builder, not the retired eight-way helper. |
| Semantic absorb | state32,0,row-label,tag,lengthLE32,payload; total39+n | r1_wire.rs:38-48,159-168,326-339. Rows0/1/3..13 n=0; row2 n=32; row14 n=32; rows15..24 n=896; row25 n=3712; row26 n=928. |
| Opening absorb | state32,0,row-label,lengthLE32,payload; total38+n | transcript.rs:19-26; prover.rs:446-465,521-565. Rows27..32 widths928,32,224,256,2048,0. Round has7 values; opening_batch has1024 entries; two four-way folds leave64 values for row31. |
| Initial/reseed, squeeze/advance | Exact existing Fixed/RawTranscriptFrameBytes constructors; initial minimum75, reseed62, squeeze/advance33 | r1_wire.rs:311-317,335-337; transcript.rs:7-12,24-25. |
| Public digest / outer binding | This x.pubBytes, respectively Fixed.precommitAddress for this x and variant/digest/nonce/context81 | prover.rs:255-258; statement/pool_v1/pair_forest_semantic_terminal.rs:2181-2247. Four one-byte discriminants; all other components, including optional ones, have lengths divisible by4. Byte0 is0/1. |
| Eight private domains | The eight literal tags and total lengths182,184,280,110,79,83,138,71 | state_only_hiding.rs:45-46,708-722,2962-2963; state_only_entropy.rs:45,61-69,636-641,791-808,868-877,1118-1128,1184-1213,2491-2492. Round83's detailed operand table is reused and its literal bytes are retained in this round's sources. |

`AspisRR84SourceWidths.Frame` preserves the constructors, source tree tags,
per-tree value widths, salt32, node prefix/children32, row_shape tag/length,
and the separate opening widths. Frame contents deliberately overapproximate
canonical field/public encodings and private operand provenance. This makes
separation stronger; it does not discharge those source obligations. Private
inputs retain literal domain and total width, rather than assume anything
about the hash outputs. Reservation SHA is included as an optional census
family; its shared-oracle boundary attachment remains open, as in Round83.

`SourcePayloads` constrains the FRAMED payloads used by ChainAt: semantic
records have tag+LE32+raw, opening records LE32+raw. `OwnTranscript` uses
indexed earlier RECEIVED states in this same evaluated log and requires a C1
completion in this same returned private run. H4 retains the validity of that
completion. Private derivation bodies remain an overapproximation; this
round does not assert their entropy law, seed provenance or actual Program
conformance. Rows33..39 are not silently given the row27..32 widths; the
source-width opening constructor enumerates only the source rows27..32.

## Exact claims and hypotheses

RR-LEAN-ROUND84-STATEMENTS.md contains the FULL numbered source, declarations,
proofs and #print axioms. Names below are in AspisRR.Round84. All results are
model theorems. There are no new emission contracts or external-axiom rows.

| Theorem | File:line | Establishes / every propositional hypothesis |
|---|---|---|
| semantic_multiple | AspisRR84SourceWidths.lean:107 | semanticShape row=some(tag,n) implies n%32=0. Hypothesis is exactly the named source row-shape condition. |
| opening_multiple | same:113 | openingWidth row=some n implies n%32=0; named source opening-width condition. |
| frame_signature | same:118 | Every exact Frame has its computed byte/length discriminant. Sole premise Frame x k a, the brief's source-kind/width grammar. Signature is DERIVED, never a classification premise. |
| signatures_separate | same:154 | Signature k a and Signature j a imply k=j. Both are local intermediate invariants discharged by frame_signature. |
| frames_separate | same:158 | Frame x k a, Frame x j b and k!=j imply a!=b. Covers all55 unordered distinct-family pairs. Premises are source frames and the compared kinds being distinct. |
| round83_inapplicable | same:165 | A leaf with five payload bytes cannot satisfy SourceLeaf for ANY production tree. Only hypothesis payload.length=5, Round83's diagnostic data. |
| tree_tags_separate | same:171 | SourceLeaf t l, SourceLeaf u q and t!=u imply l.address!=q.address; covers C2/folded despite equal width. |
| private_tags_separate | same:182 | Distinct domain indices t!=u imply privateTag t++a != privateTag u++b for ANY tails. Only the first37 literal bytes are compared. |
| leaf_source_layout | same:188 | SourceLeaf t l gives exact tag/value/salt layout and total34+valueWidth t. Sole premise the named source leaf condition. |
| source_leaf_exists | same:196 | For any base Leaf/tree, a SourceLeaf exists by setting its tag and fixed-width payload. No propositional premise; this guards the violator's width domain. |
| retained_h4 | AspisRR84HonestRunsClassified.lean:64 | HonestRunsClassified code implies H4 by conjunction projection; no implication from reads to read-free markers is claimed. Sole premise the brief-authorized conjunction. |
| read_kind_unique | same:70 | Two ReadOfKind witnesses at the same read have the same kind. Premises are the two local classification witnesses; byte separation proves uniqueness. |
| leaf_read_saved | same:78 | HonestReadsClassified code, SourceLeaf t target and a read at target.address imply an own source-shaped structured save in THIS returned call, with exact address/received label. These three named premises are the read classifier, source-width target domain and actual read. No firstness, collision, injectivity, freshness, acceptance or law premise. |
| first_leaf_own_tree | same:98 | HonestRunsClassified code, SourceLeaf t target, actual indexed read and no earlier read at that address imply an owning source-shaped save in this call's complete valid tree, with instance, x/h, root, event membership and completion marker. H4's saved_build proves completeness/validity; the classifier contains only structured-save membership, NOT this conclusion. Firstness is unnecessary because leaf_read_saved is stronger. |
| opening_violator | same:121 | At ANY SourceLeaf, Round81.openingCode has H4 and fails HonestRunsClassified. Only SourceLeaf is assumed; source_leaf_exists proves that domain is inhabited. This is the exact Round81 program, not a replacement violator. |
| nonempty_satisfier | same:137 | The explicit single mask-expansion read program satisfies HonestRunsClassified for EVERY x/history/oracle, including cache hits. No propositional premise. It has no fabricated tree marker; it is a model satisfiability guard, not a full source execution. |
| satisfier_nonempty | same:167 | Its evaluated log has length1 for every oracle/x/history. No propositional premise. |

No remaining pair of DISTINCT enumerated source frame families overlaps.
The eight private domain subkinds and three leaf tree subkinds also separate.
Repeated SAME-kind inputs are permitted; equal input bytes alone are not
charged to Coll. No new event, mass term, output restriction or causal-Coll
premise was introduced. Round83's generic five-byte leaf still exists in
the unrestricted model, but cannot be an honest source-width leaf. The
bridge's target is explicitly a SOURCE-WIDTH leaf. No assertion about every
unrestricted variable-length leaf address is made.

`HonestRunsClassified := HonestCodeWellFormed4 ∧ HonestReadsClassified` is the
lead-authorized conjunction. Source attachment of this premise remains open.
Classification is of the actual evaluated local log, including cache hits;
it does not identify the global first definer, establish cross-instance
identity, change Outside2, or prove the remaining root-descent/coverage joins.

## Validation receipts

All eight focused attempts, commands, exact committed source revision,
source SHA256, wrapper revision label, X20 LEAN_PATH, scope limits/admission,
exit, wall, peak RSS, swaps and complete #print axioms output are retained in
RR-LEAN-ROUND84-COMPILES.json. The collector resolves the human-readable
`local-committed-*` wrapper labels to their exact git revisions and verifies
the receipt's source SHA against that revision. Those labels are not git
revision assertions. The final revisions are07325981a31 (widths) and
e1ad5e8b065 (classifier).

| Final exact-source target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---:|---:|---:|
| AspisRR84SourceWidths.lean | rr-r84-widths-4 | 0 | 9.65s | 4537228 | 0 |
| AspisRR84HonestRunsClassified.lean | rr-r84-classified-4 | 0 | 1.86s | 4442184 | 0 |

Final hashes: widths
f8c7e138fae62eaabc69f2aa11124c35b07a921bb7137a7fcc462aa52bd7c899;
classifier fb594841c9d0c68ed83f9405005fb9aa433b68d9b07fc027fd2a8f1331cb8e99.
All17 top theorem axioms audits are subsets of propext, Classical.choice,
Quot.sound. Failed intermediate attempts retain their errors and temporary
sorryAx output in the receipts; neither final source nor final receipt has it.
No user-defined/emission axiom occurs in final results.

HOLD was absent immediately before every launch; the wrapper checked again.
Each compile used one fv_slot 8GiB/no-swap scope, lean -j1 -M7000
-DElab.async=false, fresh-environment rr/objs-x20 before the X20 reference
roots. No old overlay or copied object tree was used. Smallest widths module
first, then its classifier/bridge; after the source-width subkind additions,
the dependent classifier was rebuilt once. The last classifier change added
its own-C1 completion witness and justified its final focused recompile.
No package-wide/full/unchanged replay, heavy Rust job or Aeneas rebuild ran.
Existing imported X20 objects are reused, not claimed as new compiles.

Landing review: RR-LEAN-ROUND84-LANDING.json (review_landing.py, separately
recorded after committing the exact sources and records). Only the requested
master-record append is non-additive.

Obligation4 remains DONE at the accepted conditional model boundary; this
round additionally establishes the source-width classified first-read bridge.
Obligation8 remains OPEN for the operational root descent, selector and
accepted prior-cut coverage. Out of scope: obligations9-13, joins(2)/(3), the
endpoint. Next deliverable: use the new first-read bridge in the earlier
root-definition descent on the actual chronological run, retaining the
existing Outside2/Coll events and explicit source/provider/joint-law premises.
