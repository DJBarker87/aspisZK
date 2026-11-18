# POOL-HASH round 2 — closed deposit computations

Consumer: the **Closed hypotheses of BORROW-FIX's relative deposit witness**,
listed unchanged in `AspisDepositClosedGoals12.lean`. The current concrete
consumer is `load_relative13` in `AspisDepositLoadRelative13.lean:27`; its
`requestTarget`, `masterTarget`, `noteTarget`, `laneTarget`, `singleTarget13`,
`entryTarget` and `appendTarget` remain hypotheses. The Layer 2 consumer is
still reached only through BORROW-FIX's relative plug. This round is partial.

| Unchanged target | Status | Printed theorem axioms |
|---|---|---|
| `PermutationGoal12` | Proved in accepted round 1; reused | P, C, Q |
| `TreeParentGoal12` | Proved: `tree_parent_success` | P, C, Q |
| `EmptyRootsGoal12` | Proved: `empty_roots_success` | P, C, Q |
| `SingleOutputGoal12` | Proved: `single_output_success` | P, C, Q |
| `DepositLaneGoal12` | Proved: `deposit_lane_success` | P, C, Q |
| `DigestEncodingGoal12` | Proved: `digest_encoding_success` | P, C, Q |
| `RootLocationGoal12` | Proved: `root_location_success` | P, C, Q |
| `RootAppendBytesGoal12` | Proved: `root_append_bytes_success` | P, C, Q |
| `TreeAppendGoal12` | Not reached as a whole; both loop invariants proved | No target theorem; loop theorems P, C, Q |
| `PrepareAppendGoal12` | Not reached | No target theorem |
| `HashFieldsGoal12` | Proved conditionally on `poolChunksM31_12`; also under `poolChunks8_2`; **conditional on an unadopted proposition** (brief label; update below) | P, C, Q, Chunks |
| `NoteCommitmentGoal12` | Proved conditionally on `poolChunksM31_12`; also under `poolChunks8_2`; **conditional on an unadopted proposition** (brief label; update below) | P, C, Q, Chunks |
| `LaneEncodingGoal12` | Not reached | No target theorem |
| `MasterCodecGoal12` | Not reached | No target theorem |
| `EntryLaneCodecGoal12` | Not reached | No target theorem |
| `RequestCodecGoal12` | False under its exact comparison proposition; counterexample and largest corrected amount domain proved conditionally on `poolSliceArrayNe` | P, C, Q, Compare |

P = `propext`, C = `Classical.choice`, Q = `Quot.sound`.
Chunks is exactly the three `AspisX2` declarations
`core.slice.Slice.chunks`, `core.slice.iter.Chunks`, and
`core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next`.
Compare is exactly `AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne`.
Their trust rows are respectively CoreSliceIteratorModel (HM-B) and
CoreArraySliceOps (HM-D), in the Pool externals map at research `3dbb6b35d88`.
No other nonstandard axiom occurs in a final theorem.
[Literal final axiom audit](POOL-HASH-ROUND2-20261118-evidence/AXIOMS.md).

## Trust-status update after the brief

The brief's requested label **conditional on an unadopted proposition** is
retained for the two iterator results and their supporting proof modules.
The final merge brought a later ruling: [owner decision 11](../OWNER-DECISIONS-20261118.md)
adopts `poolChunksM31_12`, including positive-size constructor and iterator
step totality, at about 22:00 UTC on 18 November. Thus the current merged
record classifies the full proposition as adopted. The theorem statements
are still conditional on that exact proposition; they are not unconditional
arithmetic results. `poolChunks8_2` is the separately named weaker
proposition proved sufficient here and implied by the full proposition.
No adoption of another row's totality is inferred from that ruling.

## Statements, hypotheses and result type

[STATEMENTS.md](POOL-HASH-ROUND2-20261118-evidence/STATEMENTS.md) gives every
new theorem's full source statement, source line and module SHA256, and
reproduces all sixteen unchanged target propositions.
[COMPILES.json](POOL-HASH-ROUND2-20261118-evidence/COMPILES.json) gives the
short receipts, including failed attempts.

The seven newly closed targets retain exactly their specified canonicality
and scalar-domain premises. They add no platform-width hypothesis, SDK
observation, cryptographic premise, successful-call assumption, or empty-table
coherence assumption. `closed_targets2` packages precisely these seven
unchanged propositions. The existing round-1 permutation theorem is reused.
`digest_encoding_success` reuses the stronger existing X21 theorem
`AspisRefine.Pool.digest_encoder_returns`, which succeeds for every digest,
including noncanonical words. The new result claims only the requested
canonical-input domain. `RootAppendBytesGoal12` is its literal small target:
digest encoding and existence of the two-byte encoding of three; it is not
a complete root-page update theorem.

All these are emitted-function success/range facts or local source-helper
facts. They do not identify a computed digest with a model hash. The request
case split is an exact emitted decoder result on the stated wire image.
No complete source-to-model or composed security theorem is established.

## Bottom-up proof and the two tree loops

The focused targets compiled in the requested arithmetic order through
root-append bytes before the tree-loop work. Tree parent symbolically copies
the two canonical halves into the sixteen-word state, proves the tweak and
index bounds, and applies the accepted permutation theorem. Eight output
reads preserve canonicality. Single output proves the canonicality-check
loop by a decreasing index invariant, then checks the fixed zero-occupancy
tail and applies tree-parent success. Deposit routing uses the emitted digest
encoder and the bound `byte &&& 7 < 8`. Root location proves division and
remainder by 256 for every U64 sequence without assuming PlatformWord64.

The X21 empty-root constant differs from the construction described in the
brief: it is literal data. `empty_roots.POOL_V1_EMPTY_ROOTS` contains twenty-one
literal digests; `POOL_V1_PAIR_EMPTY_ROOTS` reads entries 1 through 20 and adds
one final literal digest. `empty_data_canonical` proves canonicality by the
list constructors and individual scalar bounds. `nodeListCanon_mem` is the
structural induction that transports this to all elements. The pair-table
proof composes twenty bounded array reads and its final literal. No table
computation or hash recurrence is evaluated. Rust at X21 pin `25693841f3e`,
`programs/aspis-pool/src/empty_roots.rs:219-250`, has the same representation.
Its tests compare those literals to recursive tree-parent computation; those
tests were read, not run, and that equality is not proved here.

`carry_loop` and `reconstruct_loop` in `AspisPoolHashTreeLoops2.lean:34,59`
prove success and canonicality with measures `20 - level` and
`20 - range.start`. Each parent call uses `tree_parent_success`; neither loop
is expanded into twenty iterations and no root is evaluated. The carry
invariant preserves canonical frontier/carry and the level bound. These
facts alone do not prove the unchanged `TreeAppendGoal12`.

The unresolved join is precise. Append reconstructs from `carry_level` with
initial node `empty[carry_level]`. Validation reconstructs from level zero
with initial node `empty[0]`. Below the carry level, the next index has zero
bits and the frontier has been reset. Identifying those reconstructions
requires an equality between the lower empty fold and the corresponding
table entry (or a weaker equality sufficient after subsequent compression).
The target only assumes canonical empty nodes. Canonicality does not imply
that recurrence: `canonical_table_does_not_imply_first_step2`
(`AspisPoolHashEmptyShapeFinding2.lean:29`) constructs a canonical table whose
second entry differs from the successful first parent of its first entry,
without computing that parent value.

That compiled finding refutes the recurrence inference, **not the full
append target**: unequal intermediate nodes might have equal later compressed
outputs. No full append counterexample, corrected largest append domain, or
proof of impossibility is claimed. The remaining frontier-shape/increment
join and validation equality are not completed. `PrepareAppendGoal12` also
needs the lane encoder on the resulting validated tree. No extra coherence
hypothesis is slipped into an unchanged target theorem.

## Iterator forms verbatim, side by side

| Adopted byte-slice form | Field-word round-12 form |
|---|---|
| `poolChunks10`: projection of successful calls | `poolChunksM31_12`: projection plus totality; **conditional on an unadopted proposition** was the brief label; subsequent adoption is recorded above |

Byte-slice form, verbatim:

```lean
def _root_.AspisContracts.CoreSliceIteratorModel.poolChunks10 : Prop :=
  ∃ view : core.slice.iter.Chunks U8 → List U8 × Nat,
    (∀ bytes size iter, 0 < size.val →
      core.slice.Slice.chunks bytes size = .ok iter → view iter = (bytes.val,size.val)) ∧
    (∀ iter answer next, 0 < (view iter).2 →
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next) →
      (view next).1 = (view iter).1.drop (view iter).2 ∧
      (view next).2 = (view iter).2 ∧
      match answer with
      | none => (view iter).1 = []
      | some part => (view iter).1 ≠ [] ∧ part.val = (view iter).1.take (view iter).2)

```

Field-word form, verbatim:

```lean
def _root_.AspisContracts.CoreSliceIteratorModel.poolChunksM31_12 : Prop :=
  ∃ view : core.slice.iter.Chunks aspis_core.field.M31 → List aspis_core.field.M31 × Nat,
    (∀ bytes size, 0 < size.val → ∃ iter,
      core.slice.Slice.chunks bytes size = .ok iter ∧ view iter = (bytes.val,size.val)) ∧
    (∀ iter, 0 < (view iter).2 → ∃ answer next,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next iter = .ok (answer,next) ∧
      (view next).1 = (view iter).1.drop (view iter).2 ∧
      (view next).2 = (view iter).2 ∧
      match answer with
      | none => (view iter).1 = []
      | some part => (view iter).1 ≠ [] ∧ part.val = (view iter).1.take (view iter).2)

```

Every difference: the element carrier changes from U8 to M31 in the slice,
iterator and logical view; the constructor clause replaces the quantified
successful iterator and implication by an existential successful iterator;
the step clause replaces quantified answer/next and a success implication by
existential successful answer/next. Positive chunk size and positive logical
size remain the domain guards. The view's remaining-list, drop/take,
chunk-size-preservation and None/Some projections are unchanged in content.
There is no new Aspis hash equation in either proposition.

In the proof **conditional on an unadopted proposition**, `FieldProjection2`
contains only the successful-call projections. `FieldTotal8_2` contains only
totality. `sponge_loop` uses totality to obtain a successful `next`; it uses
projection to bound and canonicalize the chunk, canonicalize the remaining
list and prove strict length decrease. `absorb_loop` itself uses neither
opaque iterator proposition: the ordinary slice/enumerate models have
bodies. `hash_fields_spec` uses constructor totality only in the nonempty
branch, and constructor projection only to initialize the sponge invariant.
The empty-input hash branch calls the permutation directly.

The weaker `poolChunks8_2` requires constructor totality only for nonempty
canonical M31 slices of length below 2147483647, with size exactly eight.
Next totality is required only on logical views of size eight whose remaining
words are canonical and whose length satisfies that bound. Projection is
kept separate. It is still broader than a minimal reachability-only clause;
no minimality claim is made. `full_implies_eight2` proves implication from
the full round-12 proposition. Both hash and commitment success are proved
under this weaker proposition as well, **conditional on an unadopted
proposition** in the brief's terminology. The general hash target quantifies
all these input lengths; restricting totality to length 18 would suffice for
the note-specific call but would not cover the general hash target.

Pinned Rust core inspection: nightly-2026-09-17, rustc revision `923c95cdf`.
`library/core/src/slice/mod.rs:1156-1159` asserts only nonzero chunk size and
constructs `Chunks`; `slice/iter.rs:1484-1487,1499-1513` stores slice and size,
uses `min(remaining length,size)`, takes a valid split, advances the slice and
returns None when empty. These operations allocate nothing. These readings
support the primitive totality clause, not an unconditional hash theorem.
SHA256: `slice/mod.rs`
`d97f830fde0310298bcfc8f93d6e82bdb6e59b7ff48323152015b48091d86083`;
`slice/iter.rs`
`6cb6156e617daf67ec15c5510ac58ee85b12cd0edbe4bceb9a4ad9d10f1e4021`.

## Request finding, corrected domain, and comparison totality

The exact comparison proposition supplied by the unchanged codec targets is:

```lean
def _root_.AspisContracts.CoreArraySliceOps.poolSliceArrayNe : Prop :=
  ∀ {n : Usize} (s : Slice U8) (a : Array U8 n),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      .ok (decide (s.val ≠ a.val))

```

It contains both value projection and totality: every call equals `.ok` of
ordinary byte inequality. It is stronger than a successful-call implication.
The trust map names CoreArraySliceOps (HM-D); the owner-decision update above
only adopts iterator totality and explicitly does not settle other rows'
totality. These results are conditional on the exact inherited
`poolSliceArrayNe` proposition; no additional adoption is credited.
The two request comparison calls are magic against the same four magic bytes
and four reserved zero bytes against a four-zero array. The proof uses the
projection to obtain false and the totality to continue. By proof inspection,
totality only for these two byte comparisons would suffice for this wire
family; no universal comparison totality is proved from a projection-only
row. `Fixed10` already lists the totality-bearing proposition as a conjunct,
which is a statement about that predicate's content, not an adoption ruling.

`request_counterexample2` (`AspisPoolHashRequestFinding2.lean:41`) compiles
this input: zero canonical owner, zero canonical salt, amount 1073741824,
zero declared payload, the exact 80-byte `RequestBytes12` wire. The emitted
decoder returns `.ok (.Err InvalidAmount)`, not `.fail` and not success.
`request_goal_false2` at line 50 proves `poolSliceArrayNe → ¬RequestCodecGoal12`.
The amount is positive and below 2147483647, so it lies inside the unchanged
target's own domain. The pinned Rust has the same `amount == 0 || amount >=
VALUE_LIMIT` guard (`programs/aspis-pool/src/deposit_transport.rs:157-159`),
with `VALUE_LIMIT = 1 << 30` (`crates/aspis-statement/src/spend.rs:9`). Thus
Rust would also return InvalidAmount; no Rust runtime test was run.

The largest amount domain is proved, not guessed:
`request_exact_amount_domain2` at line 24 establishes, for every U32 amount
and canonical owner/salt, that this emitted wire has a successful decode iff
`0 < amount.val ∧ amount.val < 1073741824`.
`request_decode_cases2` also gives the exact InvalidAmount result on the
complement. `request_corrected_success2` at line 11 proves all of the original
request target's conclusions on that corrected domain, using the unchanged
`RequestBytes12`. The original target file is not edited. Primitive slice
layout lemmas precede the decoder proof; the decoder is composed from those
results and the existing digest inverses, without whole-codec evaluation.

Consumer consequence: `load_relative13` takes both `RequestCodecGoal12` and
`poolSliceArrayNe`. Those two premises cannot hold together by the compiled
refutation. This does not refute a one-unit deposit: amount one belongs to the
corrected domain. BORROW-FIX must change that consumer prerequisite to the
corrected domain or the particular one-unit equation before treating its
relative antecedent as satisfiable. This round leaves that lane's files
untouched and continues past the false target.

## Remaining optional codec work and exact handoff

`LaneEncodingGoal12` and `EntryLaneCodecGoal12` are not reached. Their append
premise cannot yet be supplied by the unchanged tree target; in addition,
the full tree/lane encoder-decoder roundtrip and the entry wire's split at
byte 88 have no new proof here. `MasterCodecGoal12` is not reached: the
identity/policy validation and master encoder-decoder roundtrip for arbitrary
nonzero bindings remain unproved. Its stated preconditions are available;
no counterexample or missing SDK hypothesis is asserted. Each remains a
named computation obligation, not a new assumption disguised as a proof.
The request codec was pursued independently and its false obligation did not
stop the other work.

Next deliverable: resolve the exact append reconstruction/validation join
under the unchanged quantification, then prove the lane encoder and prepare
helper, while BORROW-FIX replaces the false universal request prerequisite
with the proved corrected-domain form. The source and model targets are not
silently changed here.

Out of scope: the deposit witness's environment part (BORROW-FIX); the three
SDK-bearing parser targets; identification of the emitted hash with a
mathematical Poseidon2; collision resistance; the known-answer comparison.
No wallet or key operation occurred. No Layer 1 conclusion or complete
joint deposit witness is established.

## Validation and repository state

X21 pin `25693841f3e`; installed Pool Funs/Types SHA256:
`610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc` and
`1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8`.
The lane owns `p0/phash/objs-x21`; the read-only BORROW-FIX overlay follows
it, then the existing reference roots. The accepted round-1 lane runner,
X21 path list and reference objects are reused; no object tree is copied.
Adding this round's contracts directory required read-only reference links
to the BORROW-FIX contract objects so that the directory did not shadow
those imports. The first iterator attempt recorded that missing reference;
the next attempt followed that environment-artifact change.

The ordered path list is
[LEAN-PATH.txt](POOL-HASH-ROUND2-20261118-evidence/LEAN-PATH.txt), SHA256
`879dbbb09edf93b022701af5636d5da09834f5e615116731f9b7267efd9c40c0`.
All 18 final modules have exact-source exit-0 receipts. There are 58 total
attempts, 18 successful final-source compiles. Failed attempts are retained
as failed, including any temporary error-recovery axiom output. The maximum
RSS is 4660540 KiB; swap is zero. Every compile checked HOLD absent and used
the capped slot: MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0,
single-threaded Lean with the specified per-process limit and asynchronous
elaboration disabled. No jobs from this lane overlapped. Raw logs remain
under the lane's receipt references on the build host.

`PHASH2-audit-02` is the one final dependent audit, exit 0, 1.50 seconds,
4598168 KiB RSS, swap zero. It imports the final proof closure and prints
axioms for every new theorem, including auxiliary theorems. No memory kill,
reboot loss, large root evaluation, unchanged full replay or unrelated Rust,
SBF/Aeneas/runtime suite occurred. Local depth 2048 is used only to traverse
the fixed single-leaf validation bind spine; no heartbeat limit is raised.
The accepted round-1 and unchanged codec-library evidence is reused.

Read the full repository AGENTS.md, both requested lead reviews, the complete
closed-goal inventory and GOAL-DEPENDENCIES. The initial required merges were
conflict-free: future-version fast-forwarded to `073b1d958f3`, and the requested
BORROW-FIX branch was already included. A later conflict-free merge brought
the current future-version and the owner-decision update. None of the new
imported modules changes this proof closure, so no unchanged compile was
repeated. The other Mac worktree was not accessed. New Lean files and new
round evidence are the lane changes, plus the requested Round 2 index append.
Mac space was checked before every commit and merge, remaining above 161 GiB.

Status: target not yet established.

landing check exits 0.
