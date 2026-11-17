# Round 11 provider/address ordering

## Reused emitted commitment history

The privacy proof-infrastructure lane has completed more than the stale
`lean/assoc1/STATUS.md` reports. The record of authority for this reuse is
`evidence/pv-c56-20261115/C5-ORDER1-CONTINUATION-FINAL.json`, source revision
`e368ce7b7f91bc900e9557c30220eeda5f7690e6`, final replay finish120 exit 0.
Its 91 source files all hash-match the local privacy checkout used here.
RR-LEAN-ROUND11-HISTORY-REUSE.json retains the relevant receipts, full
LEAN_PATH, compiler output, axiom sets, resource measurements and hash checks.
No unchanged privacy replay was rerun. Its emission root is
`/home/dombarker/project-offloads/codex-pv-aspis-pin-reemit-20261116`, distinct
from the OLD verifier emission; its 176-declaration pin check passed.

The reused declarations, all in namespace C56.SourceNode, are:

| Module under privacy `lean/assoc1/` | Theorem | Established scope |
|---|---|---|
| C5SourceNode | parent_model | Binary parent byte grammar and oracle association |
| C5SourceReadTreeLoop | recorded_tree_loop | Concrete tree loop's ordered parent history, preserving its invariant |
| C5SourceReadTreeNew | recorded_tree_new_execution / recorded_tree_new_model | Eighteen-level tree entry, wrong-length and native-result behavior |
| C5SourceReadEntryReaders | concrete_entry_causal | Concrete leaf/tree entry has a finite causal program and exactly the projected read list |
| C5SourceReadCommitmentEntry | commitment_entry_ordered_history / commitment_observed_history_exact | C1 AND C2 (arbitrary emitted CommitmentTime), exact leaf-then-parent history, native preprocessing/leaf failures retained |
| C5SourceReadFoldedEntry | folded_entry_ordered_history | Folded leaf computation followed by the adjacent tree entry, same exact history and native result |

For the C1/C2 top theorem the complete conclusion is: there exist reads and
result such that (1) the recorder observes those reads and result; (2) the
actual emitted new_salted returns result; (3) Forest.run on the concrete
commitmentEntryAddresses and commitmentEntryProgram returns exactly
(result, reads.map OrderedRead.call). The folded theorem has the same three
clauses for recordedFoldedEntry / foldedTreeEntry / stagedFoldedEntry.
Full source statements, with every binder and the underlying definitions,
are reproduced in RR-LEAN-ROUND11-HISTORY-STATEMENTS.md.

Both top statements assume only PlatformWord64 and
HostHashvReadsModelOracle oracle. The latter is a Prop-valued definition
quantifying over ALL hash parts, through HostHashvReadsOracle; it is the
shared host hash/oracle contract, not a theorem about SHA-256. The C1/C2
axiom audit has propext, Classical.choice, Quot.sound plus the emitted
alloc.collections.TryReserveError, alloc.vec.Vec.try_reserve_exact and
aspis_prover.host_hashv. Folded has only the three standard axioms plus
aspis_prover.host_hashv. These are privacy-client externals, recorded as
reused evidence; no new external axiom enters either RR module. Their trust
is not silently identified with AspisX1's external namespace.

The OLD verifier Lean path has no ProverAspis client-emission module. These
privacy objects are NOT injected into it: the new RR theorems are generic
oracle-program mathematics. Reuse closes the local commitment-history
sub-obligation in the source-association inventory. It does not assert a
coherent client/verifier/RR dependency replay or a whole-call source join.

## Actual order inside one attempt

Client citations are at ea976ef67b6, under
`crates/aspis-r1-cost-probe/src/` unless otherwise stated. Digest cost
accounting and hashes are in RR-LEAN-ROUND11-COSTS.md / INPUTS.json.

| Stage | Actual real-source order | What this permits / still owes |
|---|---|---|
| Start | provider(k), public digest/binding, nonce reservation, mask and D derivation (prover.rs:949-953,256-257,293-299) | Retain every reached prefix and consumed private tape; source FreshCallTape/SeedTransport and rejected-footprint join still open |
| Before C1 | Derive ALL C1 salts, then ALL C2 salts, before calling semantic build (prover.rs:321-325,402-418) | Their derived inputs belong to the actual prefix table; no empty-cache substitution |
| C1 | Encode supplied columns, hash salted leaves in ascending u, then build ALL parent levels, then return root (host_commitment.rs:140-160,390-396; reused commitment theorem) | At entry, C1 messages/salts are supplied values. Its leaf addresses do not depend on THIS tree's forthcoming leaf answers. Parent inputs adapt to earlier answers by ordinary reads |
| C1 to C2 | Semantic start includes C1 root, then lambda(row0), chi(row1), pole check/helper, then C2 root, then theta(row2) (host_semantic.rs:323-346; r1_wire.rs:314,335-337) | C2 addresses can depend on C1 labels via root/challenges. No single reservation of all three trees before all labels is justified |
| C2 | Hash C2 leaves, then parents; semantic continuation rows2..26 | Same fixed supplied-value leaf ordering at this entry, conditioned on the ACTUAL C1 prefix |
| Folded | Opening rows27..29 determine folded word; derive folded salts; hash folded leaves in ascending u; all parents; absorb root at row30 (prover.rs:436-453,561-574; reused folded theorem) | Folded addresses depend on earlier trees/challenges. They are selected only at this later cut |
| Publication | Query row31, rho32, checks; compact stored opening values/salts/nodes, then publication adapter prepare/certificate/verify | Values disclosed after roots do not by themselves show the simulator's addresses were fixed before those labels |

Within a tree, the source history gives exactly the order required for a
causal interpreter: leaves first; parents level by level, pairs in source
order; duplicates retained. Across trees, the actual causal cuts differ.
Byte grammar is 0x10 || tag || payload || salt32 for leaves and
0x12 || left32 || right32 for parents. Leaf addresses do not contain the
coordinate index; equal byte addresses must use one cached value. Distinct
indices do not prove freshness/injectivity.

## Remaining named provider obligation

ChronologicalProvider remains OPEN for S's late semantic payloads. It must
supply the source payload/salt byte addresses at the appropriate cut, before
those coordinates' ghost labels are sampled, OR supply a proved stopped
exploration coupling with explicit prior-hit/alias charges. The real
new_salted theorem takes messages/salts as inputs; it does not construct
those inputs for a witness-free simulator. C2/folded cannot be treated as
fixed before C1's labels merely because the full commitment history is now
known. Reserving addresses as a function of the very labels being installed
is still excluded (round-10 ordering diagnostic).

At each valid fixed-address cut, the NEW stopped_charged_log theorem applies
with reserve/order determined by that prefix. It preserves prior cached
answers, takes a common explicit conflict arm, materializes ordinary reads
in that order, and gives the exact joint law to arbitrary full-log tests.
This is how the reused source order is to be consumed; this round does not
supply the missing concrete S provider instance. Source ReadAssociation /
ByteFraming for the whole semantic/opening/publication caller, FreshTranscript,
FullPrefixFootprint and ErasureReachability remain named, as do all unchanged
round-9 trust/target premises.
