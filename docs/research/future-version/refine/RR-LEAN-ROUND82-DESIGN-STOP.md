# Round 82 — exhaustive-read compatibility design STOP

Status: target not yet established.

The requested replacement `HonestReadsClassified` is NOT installed, and the
round-81 ordinary-opening bridge is NOT closed. Item (c), interpreted as the
lead's displayed universal classification of evaluated reads ALONE, has a
counterexample: read-free structured completion markers are unconstrained by
that quantifier. No protocol finding is claimed. In particular, the client
source audit below did not identify a production read of another call's tree.
No security event, probability law or release target is changed.

This is a design STOP on the compatibility requirement, not a claim that a
classification of a COMPLETE typed execution cannot imply H4. Such a design
would also have to specify how ALL returned structured events are generated,
including events with zero reads. Adding H4 itself, or its clauses in a new
certificate, would not discharge that requirement. This round does not do so.
The requested deliverable is incomplete: (a) has a source census, (b) has no
installed replacement, (c) stops at the counterexample, and (d) is unproved.

## Binding input and source census

Merged `origin/future-version` FIRST, fast-forward exit 0, from 8e20badea05 to
**ae74f7f7417**. Client **aee17fea8c4c1a015fe04de70cef1a283be2519e**.
Read /Users/dominic/ZK/AGENTS.md in full, Round55's thirteen obligations,
Round81's record and diagnostic, and the COMPLETE Round81 lead review/change
of approach at RR-LEAN-ROUND21.md:7176–7198.

Every source location below is at that CLIENT pin, not current branch Rust.
Full source bytes and SHA256s for the nine audited files are retained in
**RR-LEAN-ROUND82-INPUTS.json**. “Read” here means invocation of the SHA/Digest32
oracle, including repeats/cache hits, rather than a Vec/slice memory read.
This is a source census/conformance work item, not a Lean source-refinement
proof or proof of disjointness of all byte grammars.

| Kind | Actual source at the pin | Attachment needed in a complete design |
|---|---|---|
| Salted C1/C2 leaves | `crates/aspis-r1-cost-probe/src/prover.rs:18–27` passes this backend's salts/messages to `Commitment::new_salted`; `host_commitment.rs:107–160` selects C1/C2 lanes, encodes this call's words and builds their tree; `:390–395` hashes each value with its salt; `crates/aspis-core/src/state_only_private_merkle.rs:40–46` gives `0x10 || tag || value || salt32`. | THIS call's C1/C2 instance, statement, leaf position, encoded payload, salt and received digest; structured save and tree data. A tag or address alone is not an instance identifier. |
| Salted folded leaves | `prover.rs:454–459` derives the folded word and salts and builds the folded tree; `:571–581` hashes all folded leaves in increasing order with tag 0x72. | THIS call's folded instance and statement, its word derived from its received folding challenge, its salt and position. |
| Binary internal nodes | `multiproof.rs:465–475` builds all levels from the supplied leaf vector; `:955–961` visits consecutive pairs; `:49–50` hashes `0x12 || left || right`. C1/C2 enter via `host_commitment.rs:160`; folded enters via `prover.rs:458`. | The same call's particular structured tree, ordered child event pointers and received child values; root completion must describe this build. |
| Semantic transcript initialization | `r1_wire.rs:311–317` hashes DOMAIN, tag 0, length, public bytes and C1 root; `host_semantic.rs:323–325` supplies this call's public statement and its C1 root. | THIS statement and C1 tree; the first state of this call's semantic chain. This is a read even though it is not a challenge. |
| Semantic absorb, squeeze, advance | `r1_wire.rs:326–339` checks row order then performs exactly those three reads, both squeeze/advance from the absorbed state. `host_semantic.rs:325–377` supplies rows/challenges/messages. | THIS chain, row, framed payload and received predecessor state; squeeze output is not the advance predecessor. |
| Opening-transcript reseed | `prover.rs:445` seeds from `sem.transcript.state()`; `transcript.rs:7–12` hashes the private-salted domain, variant and semantic state. | THIS call's semantic-chain terminus and statement/variant. Not a free initial state. |
| Opening absorb, squeeze, advance; Q22 pairs | `transcript.rs:19–26` implements the three reads; `:40–60` absorbs and eagerly computes EIGHT squeeze/advance pairs before selecting the returned state. `prover.rs:446–465` uses rows 27–32 and final rho. | THIS opening chain and payloads; all eight eager pairs belong to the evaluated log, including unused suffix pairs. `resume` at `transcript.rs:18` itself makes no read. |
| Public digest and outer private-attempt binding | `prover.rs:255–258` hashes the public serialization, then PRIVATE-ATTEMPT/public/variant/context. | THIS statement, nonce/context and attempt. These are R4, not tree reads or challenge squeezes. |
| Field-mask seed and expansion | `prover.rs:293` invokes reservation/material construction; `crates/aspis-prover/src/state_only_entropy.rs:602–641` reserves this context and derives source-mask seed; `state_only_hiding.rs:708–722` hashes MASK_SEED/domain/binding/context/private entropy; `:761–780` uses the seed expander; `:2963` hashes MASK_EXPAND/seed/counter. | THIS attempt's statement binding, context, private entropy, received seed and counter; retries retain separate attempt identity. |
| Pool attempt binding, D seed and expansion | `prover.rs:299`; `state_only_entropy.rs:937–949` dispatches to `:856–883`, which hashes the attempt binding and D seed and expands it; `:1118–1128` gives the attempt-binding input; `:2492` gives PROFILE21_SOURCE_EXPAND/seed/counter. | THIS reserved attempt, statement/context and D lane, received seed and expansion counter. |
| Leaf-salt derivation | `prover.rs:411–421,1057–1059`; `state_only_entropy.rs:791–808` first hashes the pool attempt binding and then LEAF_SALT/domain/attempt-binding/nonce/tree-tag/index/private seed. | THIS attempt and its tree tag/position, before leaf construction. All repeated attempt-binding hash invocations count; one must not deduplicate the source trace silently. |
| Durable nonce-reservation SHA | `state_only_entropy.rs:618` calls the nonce store; `:1178–1194` derives the reservation filename from SHA(domain || nonce). | THIS call's reserved attempt/nonce in the durable ledger. This direct SHA is not the supplied `Digest32` parameter. Whether it is included in the shared-oracle accounting requires an explicit source/oracle boundary decision, not omission from the census. |

Fixture-only `tail_samples` (`prover.rs:110–117`), `fixture_secret`
(`:136–137`), fixture entries (`:179–194`), test secret-observation hashes
(`:1031–1034`) and unsalted compatibility helper `plain_leaves`
(`host_commitment.rs:398–403`) are not additional read kinds on the adopted
production salted entry. If those entries/features are included in a broader
code domain, they need separate fixture/unsalted constructors and source
attachment; no theorem here silently covers them. Callback/nonce-store
behavior likewise requires the actual client implementations, not arbitrary
Rust implementations of their traits.

Opening serialization (`prover.rs:502–514,587–600` and
`host_commitment.rs:167–185`) copies values, salts and stored multiproof nodes;
it does not freshly hash arbitrary ordinary-opening leaf addresses. This
supports excluding the Round81 synthetic ordinary-opening program, but does
not prove conformance of the actual Program or permit a byte-address-only
ownership inference. The repeated transcript/leaf/node reads of a client-side
check, if present in a selected entry, must also remain attached to the SAME
statement and proof, with its rejected suffix retained.

## Exact design counterexample

The lead's displayed read predicate has the following logical form:

```
∀ seed x h H i address answer,
  evaluatedLog[i]? = some (address, answer) →
  ∃! kind, ReadOfKind x h returnedCall evaluatedLog i address answer kind
```

`EveryReadExactlyOne` (new Lean source line 21) states precisely this schema,
allowing the relation to inspect the ENTIRE returned call as well as its
statement, history, log and read position. Thus the result does not depend on
choosing a weak address-only relation or forgetting the call's instance.
It may express all of the lead's own-tree and own-chain witnesses. It is NOT
advertised as `HonestReadsClassified` or as client conformance.

`ghostCode` returns a single `.treeBuilt id .C1 1 0 root` marker and does no
oracle reads. `ghost_classified` proves the schema for EVERY Kind type and
EVERY per-read relation. `ghost_not_h4` proves H4 is false: its
WellFormedTree completion clause needs a height-one node at event zero;
event zero is a completion marker. These have different constructors.
There is no cryptographic assumption or collision argument.
`classification_alone_insufficient` quantifies over the entire arbitrary
per-read relation and refutes the requested implication at this boundary.

The obstruction also survives the presence of a real owned read.
`nonempty_owned_read` exhibits a returned call whose log is EXACTLY one
salted-leaf read with the received answer. The call has a structured commit,
a valid indexed depth-zero tree of its own instance and a correct completion
at event one. It ALSO has an invalid height-one completion at event two.
The existing own-leaf/tree witnesses remain true. WellFormedTree is false.
`marker_erasure` proves its erasure is IDENTICAL to the ordinary completed
singleton's erasure. Hence shared replay, its cache behavior and all read
addresses/answers are unchanged. Replay/log conformance alone cannot remove
the extra ghost. No claim is made that an arbitrary per-read predicate must
accept this nonempty example if it additionally inspects and rejects ghosts;
that extra whole-event integrity check is precisely the missing design step.

This is a limitation of read-only exhaustiveness as a proposed replacement,
NOT a proof that no stronger full-event classification can work, and NOT a
production counterexample. The source prover builds real trees; this record
does not attribute the synthetic marker to it. Ordinary openings are not
reintroduced or reclassified as saves. No new assumption carrying H4, root
publication, the requested partition or its bound is added.

## Claims, hypotheses and validation

Exact statements with complete numbered source: **RR-LEAN-ROUND82-STATEMENTS.md**.
All are authored-model audits, not emitted-code helper refinements or a
composed security result. New file: `lean/refine/AspisRR82ReadClassificationAudit.lean`.

- `ghost_classified`: arbitrary l and arbitrary per-read relation R; proves
  vacuous universal read classification for the explicit zero-read program.
- `ghost_not_h4`: arbitrary public x and leaf l; proves the explicit program
  violates H4's structured completion integrity.
- `nonempty_owned_read`: arbitrary x, base leaf and received State v; proves
  the exact singleton replay, structured save, indexed valid owning leaf tree,
  correct depth-zero marker and failure of WellFormedTree in the same run.
- `marker_erasure`: arbitrary l; exact equality of the erased private runs.
- `classification_alone_insufficient`: arbitrary x, l, Kind and relation R;
  negates the universal implication from the pure read schema to H4.

No proposition-valued hypotheses are retained or introduced. R is an arbitrary
relation parameter, not an assumption that a desired classification or H4
holds. The implication being negated is the TARGET of the last theorem, not a
trusted field. No changed randomness, candidate family, event or denominator.
All five final #print axioms outputs are exactly
`[propext, Classical.choice, Quot.sound]`; no emitted external appears.

**RR-LEAN-ROUND82-COMPILES.json** contains both attempts, exact source revisions,
SHA256s, commands, full LEAN_PATH, admission and cgroup evidence, time/RSS/swap
and all stdout/axioms. Attempt 1 failed due a let-binder introduction and the
reserved identifier `at`; no failed proof is credited. The corrected source
is **c132a73059502841e498f5672f90f0e8aa3c09782713a1383c6ff7318b89860d**,
committed at **3ee912063bf**. Final **rr-r82-classification-2**: exit **0**,
wall **1.73s**, peak RSS **4432920 KiB**, swaps **0**. Command:

```
FV_CAP_G=8 bash W/fv_slot.sh rr-r82-classification-2 180 bash W/p0/rr/rr50-compile.sh AspisRR82ReadClassificationAudit 3ee912063bf
```

W is `/home/dombarker/project-offloads/future-version-20261111`.
Lean flags `-j1 -M7000 -DElab.async=false`. HOLD absent immediately before both
launches and checked again by the wrapper. MemoryHigh 6GiB, MemoryMax 8GiB,
MemorySwapMax 0; one lane scope at a time; aggregate admission recorded.
Existing fresh `rr/objs-x20` and X20 rebuild roots reused by reference. No old
overlay or copied object tree. No full replay, unchanged regression, Rust,
Aeneas or arithmetic build. No wallet/key operations. X20 model-side credit
only; no Pool/X21 credit. Landing review: **RR-LEAN-ROUND82-LANDING.json**.

## Handoff

The one requested design is incomplete. The exact universally quantified
read-only compatibility inference is refuted; the nonempty local owned-tree
example demonstrates why merely excluding Round81's ordinary opening is not
enough to preserve H4. No client read that cannot be contextually attached to
its own call was established; this is not the protocol STOP specified in (a).

Next deliverable: define the exhaustive typed EXECUTION/READ correspondence,
including total coverage of zero-read structured markers and other returned
events, from a constructive source-shaped grammar. Derive their integrity
rather than including H4 as a field. Then derive H4, exclude Round81's program,
provide a nonempty classified Program, and prove the first-read bridge. This
record does not obtain approval for that design change or install a premise.
Obligation 4 remains done at Round64's accepted conditional model boundary;
obligation 8 and the new classification/source-conformance work remain open.

Out of scope: **obligations 9–13; joins (2) and (3); the endpoint**.
Status: target not yet established.
