# Round 89 — fixed source heights, joint height18 satisfier and operational core

Status: target not yet established.

The ONE requested deliverable is established as conditional authored-model
mathematics: (a) the source-kind height attachment, (b) the whole strengthened
conjunction with ONE source-height positive off-Coll call, and (c) the actual
accepted-drawn-root core. Round62 and the other semantic consumers are not
reworked here. Obligation4 therefore remains open for the reason below.

## Inputs and source attachment

Read /Users/dominic/ZK/AGENTS.md completely, round55's full thirteen-obligation
list and the round88 lead review in RR-LEAN-ROUND21.md:7310 onward. FIRST fetch
and merge origin/future-version, aa38595511c -> 21d4a351d7d, fast-forward exit0.
Final refresh: already up to date, exit0. Client pin is exactly
**aee17fea8c4c1a015fe04de70cef1a283be2519e**. Fresh source hashes and numbered
excerpts are in RR-LEAN-ROUND89-INPUTS.json.

All binary source kinds have height18, including folded:

* crates/aspis-r1-cost-probe/src/multiproof.rs:17-18 explicitly fixes LEAF_BITS=18
  for C1, C2 and the padded folded tree. Arity::Two uses one bit per level
  (:32-44). BinaryTree::new requires exactly 1<<LEAF_BITS leaves, constructs
  LEAF_BITS parent levels and selects level LEAF_BITS as root (:460-479).
* crates/aspis-core/src/r0/mod.rs:29-36 fixes MESSAGE_LEN=1024, HALF_LEN=512,
  FINAL_LEN=256, WORD_LEN=1<<20 and FIBRE_COUNT=1<<18.
* host_commitment.rs:119-162 constructs C1/C2 with FIBRE_COUNT leaf records,
  their kind-specific tags and BinaryTree::new. prover.rs:451-460 constructs
  the folded BinaryTree; :567-585 explicitly emits 2^18 folded leaf records,
  with 128-byte zero padding above the active 2^16 positions. Its smaller
  active domain and u/4 opening map do not make its committed height16.

AspisRR89SourceHeights.lean:18-39 defines treeHeight per kind, SourceHeights
checking every completion's annotated height, and the new ReadOfKind as the
old source-width/ownership clause AND this syntactic height condition on the
SAME call. HonestReadsClassified uses the existing EveryReadExactlyOne;
HonestRunsClassified retains the whole Round86.HonestCodeWellFormed4'. This
is the expressly authorized source attachment, not actual-client conformance.
It carries no accepted-root coverage, owning-read conclusion, route, injection,
collision exclusion or statistical law. No old classifier or model is edited.
The fixed-height requirement is attached even on cached/rejected-call reads.
The all-call completion check covers other kinds inside the read's call too.

retained (:45) proves projection to the entire previous conjunction.
round87_not_source_height (:63) proves the old height1 code cannot satisfy the
new classifier on a SourcePublic input; the old result is retained historically.
height_eq and no_taller_kind (:41/:43) prove all three heights equal18 and no
kind can be taller than an accepted18-path. The taller-other-kind Outside2
branch is consequently impossible here; it is not dropped by an assumption.

## The joint source-height satisfier

**source_height_joint, AspisRR89JointWitness.lean:136**, proves
`JointWitness base 18 x iv` for arbitrary base, x, iv with the existing
`SourcePublic x` byte-domain premise. Its full definition at :87-100 expands to:

* the WHOLE `HonestRunsClassified (jointCode base 18)`;
* ONE existential oracle H for the evaluated call at empty history, whose
  returned replay log equals its Program log and has `cellCount 18+75` reads;
* two source-width C1 leaves at distinct positions0 and1, both actually saved
  in that call; the first leaf's label differs from its root;
* that call's actual height18 treeBuilt marker, with the actual build root
  event and root; both ordinary opening events in the same private run;
* absence of the existing `Coll iv (cellCount 18+75)` on that SAME evaluation.

cell_count_closed (:16) proves cellCount n+1=2^(n+1) by symbolic induction.
production_length (:21) and production_budget (:30) give exactly524362 reads
and that universal first-read bound. There are 524287 tree queries,72
state-producing transcript queries, one phase71 challenge, and two opening
reads. No concrete tree of 262144 leaves is normalized or generated. The
existential off-Coll oracle is obtained from the retained collision mass
bound with kappa524362<1; no injective oracle premise or cryptographic law is
added. joint_unequal (:63) derives unequal leaf/root answers off Coll by
leaf/node frame separation.

The construction and replay proofs are generic in height. joint_satisfier,
AspisRR89JointSatisfier.lean:34, proves the universal conjunction for n with
n=18, EVERY seed/Public/history/oracle. The code checks SourcePublic and
otherwise returns the empty rejected call, retaining round87's precise
byte-domain handling. Planted cache entries are covered by
K=complete h.table H. The positive witness is packaged by positive_joint
(:102) BEFORE specializing height, then source_height_joint applies it at17+1.

uniform_eval, uniform_valid, uniform_run_wellformed, joint_eval,
joint_log_classified, joint_log_chained and joint_replay_log prove evaluation,
all structured pointer/position/received-answer equations, bidirectional full
leaf coverage, internal-node coverage, valid completion, exact read
classification, received-state transcript chaining and exact replay log.
replayOracle reconstructs only the captured tree queries; uniform_recover
proves agreement on those queried inputs. It does not supply an oracle or
validity assumption to joint_satisfier. Every clause concerns one evaluated
Program and returned private run, rather than separate per-clause witnesses.

This is a MODEL satisfiability witness, not pinned-client execution or witness
computation. The uniform construction deliberately uses equal payload/salt
bytes at different leaf positions. It proves off-Coll, as round87 required;
it does NOT claim off-DuplicateHonestLeaf or fresh salts. No accepted NEW
statement, provider/joint-law instance, or off-both-bad-events observation is
claimed. There is no claim that the program contains every other production
challenge or all22 openings. Its completed tree is at the real source height.

## The core, on the actual experiment

**accepted_drawn_core, AspisRR89OperationalCore.lean:36**, is the conditional
operational-model core. Its full quantified statement/proof is numbered in
RR-LEAN-ROUND89-STATEMENTS.md. For the actual game G and experiment T it proves:

```
universal first-read budget -> ReusedAccept ->
  exists p, parseSummed G.forgery.stored = some p AND
    (Coll iv Q (eval H (erase T)) OR
      forall kind<3, committedRoot p kind in own T (eval H (erase T)) ->
        exists v in (VisitTrace.run H T).calls,
          Round54.BuiltRoot v.call.privateRun (committedRoot p kind))
```

BuiltRoot is the UNCHANGED Round54 predicate: an actual eventAt done equals
`treeBuilt id tree height rootEvent root`. The retained WellFormedTree turns
that marker into an actual valid completed build. SourceHeights forces its
height18. The proof uses the SAME invocation which supplied the drawn answer;
it does not replace the drawn observer by a completion-filtered observer.
The statement covers EVERY reused committed kind, not just the selected one.
It is stronger than the requested completed/Coll/Duplicate/Outside2 union:
only completed or existing Coll is needed when all source heights are18.

Every top-level premise is retained or expressly authorized:

* honest: the whole newly strengthened classifier, justified by source heights
  above. Its concrete client conformance remains open.
* provider: existing ChronologicalProviderFixed n c code, the exact returned
  call/program log and chronological provider. Concrete source attachment open.
* law: existing ConditionalTableLawFixed (Round47.simulator runs) n code,
  retaining the same structured simulator and every record coordinate. Its
  implementation instance remains open.
* universal first-read budget and RootSplit.ReusedAccept are the named target
  experiment precondition and antecedent. No off-Coll, no-duplicate, root
  completion, queried membership, path routing, or extraction fact is assumed.

The proof extracts parsed accepted paths from actual acceptance, obtains the
drawn invocation using produced_at, obtains replay equality from the existing
joint-law support and the actual code/read classification from executed_member.
drawn_answer_logged (:19) proves the selected drawn answer occurs in that
call's log, including cached values. Existing operational_shared_log supplies
its embedding and oracle consistency in the actual experiment log.

read_answer_completed, AspisRR89ReadCore.lean:47, compares ANY such classified
read with the accepted18-path's recorded top-node input. Off existing Coll,
equal answers force equal addresses; source frame separation forces NODE
classification. It then invokes node_answer_completed,
AspisRR89NodeCore.lean:46. node_subtree (:19) extracts the actual node's subtree
with height level+1 from its owning complete build. Existing build_alignment
and route_positions force that subtree height to equal the accepted path's18.
The containing build is fixed18, so the subtree is the full root, whose
completion marker is already checked by WellFormedTree. A proper internal
subtree would have smaller height. No taller source-kind case remains.

The core is ROUTED; no c-blocker remains. This does NOT establish obligation4's
semantic first-definer partition. Round62.accepted_recovery_residual and then
Round64.accepted_first_definer_cases must be reworked using this core in the
next rounds; the old six consumers remain historical until re-established.

## Exact statements, hypotheses and validation

RR-LEAN-ROUND89-STATEMENTS.md prints ALL13 new Lean files, definitions,
full statements/proofs and file line numbers. RR-LEAN-ROUND89-CLAIMS.json lists
ALL57 theorem locations and every Prop premise with its justification.
Generic list/build/log/path helpers have only the displayed slice, membership,
validity, recording, consistency and budget antecedents; the operational and
joint proofs derive their instances. They are not extra code assumptions.
There is no new axiom, contract, structure/class carrying a requested result,
changed event/observer/mass, model edit, Rust/emission/library edit or new
platform-width premise. Only the authorized master-record append changes an
existing file. No direct emitted-code refinement or fresh emission-hash check
is claimed; all pinned client source excerpts were freshly hashed.

RR-LEAN-ROUND89-VALIDATION.md is the final13-module receipt table.
RR-LEAN-ROUND89-COMPILES.json contains all33 attempts, including exact target,
command, source SHA256 and committed revision, exit, wall, peak RSS, swap,
X20 LEAN_PATH and full raw cgroup/admission/stdout/time receipts.
All final13 compiles exit0, swaps0. All57 final #print axioms audits contain
only propext/Classical.choice/Quot.sound (or subsets/none):
RR-LEAN-ROUND89-AXIOMS.json. No emission external axiom appears.

Most failed attempts were local elaboration/layout/address-projection errors.
rr-r89-treads-1 hit recursion depth while a broad simplifier expanded a fixed
payload; it was replaced with explicit length equations. rr-r89-joint-2 and
rr-r89-witness-1/-2 hit default heartbeats while conversion inspected concrete
height18 programs. They were replaced with symbolic replay equations and
GENERIC collision/positive-witness lemmas before specialization. No limit was
raised, no memory pressure occurred, and none was rerun unchanged.
The final witness compiles in1.85s at4451096KiB; the core in1.91s at4434992KiB.

HOLD was absent before every launch and rechecked by the wrapper. Each compile
used exactly one fresh FV_CAP_G=8 fv_slot scope, no swap, lean -j1 -M7000
-DElab.async=false, overlay rr/objs-x20 FIRST then the exact X20 environment of
record. Imported cached objects were reused by reference; the retired overlay
was not used. No package/full unchanged replay, Rust/Aeneas/SBF build, large
concrete certificate evaluation, wallet operation or external message occurred.
review_landing.py receipt is RR-LEAN-ROUND89-LANDING.json, recorded separately.

## Handoff

Established: the authorized per-kind height18 classification, one whole
source-height joint model satisfier with exact replay and off-Coll witness,
and the actual all-reused-drawn-root completed-or-Coll core. Conditional
operational/provider/joint-law/source-conformance premises remain explicit.
Obligation4 is NOT DONE: its Round62/64 semantic consumer rework is next;
obligations5-8 still depend on that work and other source attachments.
Out of scope: **obligations9-13; joins(2)/(3); the endpoint**. Round62 rework
follows in the next round, as requested. Status: target not yet established.
