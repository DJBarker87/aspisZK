# Round 83 — byte-frame separation STOP

Status: target not yet established.

The authorized design is `HonestRunsClassified := HonestCodeWellFormed4 ∧
HonestReadsClassified`. No implication from read classification to H4 is
required. This round does not install that predicate or claim the requested
violator, nonempty classified satisfier, or first-read bridge. It stops at the
brief's explicit **unproved separation / route to Coll or STOP** gate.
The Round82 census remains the source attachment, supplemented below.
No source counterexample, false release obligation, or changed security event
is claimed. In particular, the model counterexample uses a five-byte leaf
payload; it is not a production fixed-width leaf.

Read the complete root AGENTS.md, Round55's full thirteen-item list,
Round82's lead review in RR-LEAN-ROUND21.md, and zk-72's RR-R83-NOTES.txt and
MASK-RESULT-s1s3.md. FIRST merged origin/future-version: exit0, already up to
date at **3359a1331520bc4250ebfb3639d73dfbd946b624**. Client source pin
**aee17fea8c4c1a015fe04de70cef1a283be2519e**. All source citations below were
checked against `git show` of that pin, with complete bytes and SHA256 in
**RR-LEAN-ROUND83-INPUTS.json**. The paper trace is a worker's source trace,
not Lean evidence. Its remaining-consumer audit expressly stopped early.

## Reused model evidence, checked against the actual files

At `09c4d86b58c`, `evidence/pv-sim-20261116/conformance/round23/lean/`:
Instrumented.lean:20-25 enumerates prefix/save/query(OwnFrame)/opening;
35-41 defines their reads. Provenance.lean:38-51 enumerates
ordinary/commit/buildNode/treeBuilt; 57-60 erases them; 143-149 enumerates
origins. `origin_first` is at 361; `table_origin_first` at 370;
`node_classification` at 419; **`receipt_classification` is at 502**, not 419.
The local refine/ mirrors of both files are byte-identical (hash checks in
INPUTS). These theorems were read and reused, not reimplemented or recompiled.
Their classifications do not establish production read exhaustiveness.

## Source separation, re-derived from literal bytes

All positions here are zero-based. Each row below names the actual literal,
its length, byte32, and TOTAL input length. Tags were read at PH:45-46 and
PE:45,61-69. PH = crates/aspis-prover/src/state_only_hiding.rs;
PE = crates/aspis-prover/src/state_only_entropy.rs.

| Literal suffix after `aspis:state-only:` | Tag length | byte32 | Full input length | Invocation |
|---|---:|---:|---:|---|
| private-mask-seed:v1 | 37 | 101 | 182 | PH:708-722 |
| pool-v1:source-seed:v1 | 39 | 115 | 184 | PE:636-641 |
| pool-v1:private-attempt-binding:v1 | 51 | 45 | 280 | PE:1118-1128; descriptor PE:63-64 |
| pool-v1:zero-factor-d-seed:v1 | 46 | 99 | 110 | PE:868-877 |
| private-mask-expand:v1 | 39 | 112 | 79 | PH:2962-2963 |
| profile21:source-expand:v1 | 43 | 101 | 83 | PE:2491-2492 |
| private-leaf-salt:v1 | 37 | 108 | 138 | PE:791-808 |
| attempt-reservation:v1 | 39 | 116 | 71 | PE:1184-1213 |

**Every one** of these eight tag-prefixed inputs starts with ASCII `a` = 97,
so differs at byte0 from **every variable-length** salted leaf starting
0x10. No leaf-length argument is used. They likewise differ from node 0x12
and node 0x18. At byte32 they differ from every state32||0/1/2 input; the
entire literal already covers that position, so variable seed/context bytes
cannot change the separation. Their lengths exceed33, independently
separating squeeze/advance. Transcript initialization/reseed start with
ASCII `U` =85, separating them at byte0. These are source-byte arguments and
reproducible Python checks, not Lean source-refinement theorems.

Leaf frame: core/state_only_private_merkle.rs:10,40-46 is exactly
`0x10 || tree_tag || value || salt32`, with value an arbitrary slice at that
helper boundary. The notes' **0x18 parent** is true of the eight-way helper
core/r0/merkle.rs:28-39. **The adopted binary parent is 0x12**, cost-probe/
multiproof.rs:19-21,49-50, reached by host_commitment.rs:160 and
prover.rs:458. Both are separated above; 0x18 must not be silently called the
adopted binary grammar. These paths are under crates/aspis-core/src or
crates/aspis-r1-cost-probe/src as appropriate.

The short outer literal `UNPROVED:R1:P3:PRIVATE-ATTEMPT` has length **30**,
not >33 (prover.rs:255-258). Its WHOLE operand includes public_bytes, the
variant byte, and context81, so has length at least112. It starts85 and thus
separates from variable leaves and both node frames. Unlike the eight ASCII
`aspis` tags, its byte32 is from public_bytes and can be zero. No blanket
state32||0 absorb separation follows from the tag. The source public encoder
is statement/pool_v1/pair_forest_semantic_terminal.rs:2181-2247; byte0 is0 or1
(:2217-2221). Therefore the raw public-digest input in prover.rs:256 also
separates from leaf/node by byte0, but not from arbitrary state-prefixed
absorb frames by that test. The source encoder and the model's unrestricted
Public.pubBytes are different domains; source encoding/row-size attachment
must be retained before transferring these observations to model Programs.

The checked Python reproduction of the transfer encoder has length1620 and
canonical nullifier[0]=405152. Its bytes also form a GENERIC length-prefixed
absorb with zero state, row0, and payload length1582. This is a byte-grammar
intersection, not a permitted source transcript row or semantic transition.
The source row_shape at r1_wire.rs:38-48 constrains semantic payload lengths;
opening payloads are supplied at prover.rs:446-465. It remains necessary to
attach those particular lengths instead of treating payloads as arbitrary.
Do not promote this generic intersection to a client counterexample.

## Entropy, nonce and leaf-salt path

PE:81-85 obtains bytes from getrandom through OsEntropy, not Digest32.
PE:343-365 consumes96 bytes and splits nonce/field seed/salt seed, rejects
zero blocks; PE:377-405 consumes64 bytes for a supplied nonzero nonce. These
are entropy operations, not additional hash addresses. No independence law
is inferred from the trait. PE:610-618 checks context and reserves the nonce;
636-641 hashes the field entropy into the pool source seed. Context encoding
is core/state_only_hiding.rs:175-183 (version, digest32, nonce32, two LE64s).
PH:714-722 separately derives the mask seed; PE:868-877 derives D seed after
attempt binding. PE:791-808 derives the leaf salt from attempt binding,
nonce, tree tag, LE32 position and private salt seed. Each invocation counts,
including repeated attempt-binding calls. The tag separation above covers
all these complete operands regardless of their secret data.

PE:1184-1213 calls the translated fixed two-block reservation SHA on the
39-byte reservation domain plus nonce32. It does NOT call supplied Digest32;
Round82's description as durable-nonce SHA remains accurate, but neither a
third-party hasher nor an automatic shared-oracle invocation should be
inferred. Its inclusion in the common oracle history still needs the explicit
boundary attachment. No key, nonce-ledger, or wallet operation was performed.

## Exact model obstruction and limits of Coll routing

New `AspisRR83FrameOverlap.lean:23` proves:

```
rowZero absorbedState = saltedLeafAddress 0 [0,0,0,0,0] overlappingSalt
```

`absorbedState` has byte0=16 and all other bytes0. `overlappingSalt` has
byte26=160 and all other bytes0. This is exactly39 bytes, a 32-byte state,
0, row label160 and five zero bytes, and ALSO a legal unrestricted-model
salted leaf with five payload bytes. It reduces only this tiny literal frame.

`prefix_h4` (:36) proves all H4 clauses for an explicit initial-read / row-zero
program with an empty returned structured run. `first_transcript_leaf_without_tree`
(:64) proves that under the explicitly supplied constant oracle its SECOND
read is first at the overlapping salted address, has a received-state
ChainAt witness in that same log, and has no structured save. These are
model diagnostics, not a claim that a source-shaped R3 classifier must accept
the program: it has no attached production C1 tree, and that oracle also has
colliding answers. **This theorem does not refute an off-Coll bridge.**

`overlap_alone_not_coll` (:95) additionally proves that the one-read view
`[(rowZero absorbedState, const1)]`, with iv=const2 and Q=1, does NOT satisfy
the EXISTING BinCombinedMerkleCollision.Coll, including all FIVE parsed
prediction targets, previous outputs and IV. It has a valid first-read budget
of one; it is not a causal two-read transcript. Thus grammar equality alone
cannot be routed to Coll; the stronger producing-chain/source-tree routing
remains unproved here. No claim is made that such routing is impossible.
The first diagnostic and this singleton are deliberately separate claims.

**STOP names:** (1) generic state-prefixed absorb / variable-length salted
leaf address overlap; (2) raw-public/short-outer-binding versus unrestricted
absorb separation, lacking concrete source row/encoding attachment;
(3) causal routing of any surviving overlap to the existing Coll. A valid next
step is to retain and prove the source's production leaf-width and transcript
row-width restrictions in the classifier, or supply the causal Coll route.
Silently forbidding source transcript states beginning0x10 is not justified.
No conclusion-bearing field, altered Coll, hidden H4 implication, or
unannounced premise restricting oracle outputs is installed.

## Statements, hypotheses, receipts

Full numbered source and all statements: **RR-LEAN-ROUND83-STATEMENTS.md**.
Theorems have no propositional assumptions: parameters x/root and the
explicit diagnostic oracles/views are data. All are authored-model results,
not emitted-source helpers, source-to-model refinements, or security bounds.
No emission external axiom occurs. Final axioms: row_zero_is_salted_leaf
[propext]; the other three [propext, Classical.choice, Quot.sound].

Final exact-source X20 compile **rr-r83-overlap-3**, source revision
**396c21a81ce**, SHA256
**2eb7d5f55b3bfb043d6601a6a34c8026260e82de0263ebb32b155d3910ff9899**:
exit0, wall1.92s, peakRSS4442336KiB, swaps0. Command and complete receipts,
including earlier success and failed conjunction-destructuring attempt:
**RR-LEAN-ROUND83-COMPILES.json**. Each launch checked HOLD and used one
8GiB/no-swap fv_slot scope, -j1 -M7000 -DElab.async=false. The existing fresh
rr/objs-x20 overlay and X20 reference roots were reused; no retired overlay,
copied object tree, full replay, or unchanged regression. The final change
warranted its focused recompile. No emission/Aeneas/Rust/Pool/X21 claim.

The source-byte script ran exit0; **RR-LEAN-ROUND83-BYTE-AUDIT.json** retains
its output. It is not a compiled Rust fixture. Landing review is recorded in
**RR-LEAN-ROUND83-LANDING.json**. Obligation4 remains DONE at its accepted
Round64 conditional-model boundary; the new classification/first-read
source attachment and obligation8 remain OPEN. Out of scope:
**obligations9-13; joins(2) and(3); the endpoint**.
