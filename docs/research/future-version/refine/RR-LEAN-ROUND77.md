# RR-LEAN Round 77 — TranscriptChained and queried-or-Collision

The requested deterministic deliverable is established at the conditional
operational-model level. Obligation 8 as a whole remains open: the pre-answer
selector and accepted prior-cut coverage have not been proved. Obligation 4
remains **DONE**, as accepted in Round64. No security event is added or changed.

Read the full Round76 ruling in RR-LEAN-ROUND21.md, the complete root AGENTS.md,
and the thirteen obligations at the end of Round55. Initial HEAD was
`e9a77d7cc26addec1ed7706b6c93706fc7a3c19e`; the first fetch/merge command exited
0 with `Already up to date.` The exact then-current remote tip was not captured.
After source validation, fetched again and merged current origin
`13bb0f7de84f5e6c7e2c81f7db2ddd02512c295d` at `879fd8c4636`; the merge brought
unrelated Vault/HW records and sources, with no RR dependency or new RR source
change. No unchanged compile was repeated for that merge. Client pin remains
`aee17fea8c4c1a015fe04de70cef1a283be2519e`.
New lane files only, except the requested append to RR-LEAN-20261116.md.

## Exact claim and limits

`AspisRR.Round77.queried_or_collision`,
`lean/refine/AspisRR77QueriedOrCollision.lean:23`, is on the ONE actual
`VisitTrace.experiment D dV_aspisR33 (VisitTrace.game ...)`. For EVERY actual
completed honest/simulator invocation v, EVERY d < 8, and EVERY actual
v.call.log read equal to the accepted forgery's d-th Q22 squeeze input:

```text
accepted forgery.statement ∈ terminal Outcome.queried
  OR BinCombinedMerkleCollision.Coll iv Q (eval H (VisitTrace.erase T)).
```

The accepted operand is `actualQueryInput D H forgery d`: the literal
row-31 sampler's d-th state (including its actual prefix and framed payload),
not a supplied state or decoder. Accepted parsing supplies the initial C1
and all payload shapes; `actual_row_inclusion` puts their actual row receipts
in the SAME shared run. `accepted_query_receipts` derives all eight producing
chains and inclusion of their reads. It retains no producing-prefix premise.
`query_binding` compares these against ANY permitted honest challenge phase,
not an assumed row-31 phase. Both public bytes and the row-26 reseed tag are
recovered, giving equality of the full Public value. `named_game` and
`executed_game` derive queried retention and the exact evaluated call/log,
including failed replies and cached reads. They are not assumed invariants.

Thus under the existing `NewStatement` definition the queried arm is
impossible; the same existing Collision arm remains. This theorem is stronger
than a first-definer-only implication: it covers every matching read in a
completed honest/simulator call. It is not a pre-answer instance selector,
prior-cut coverage theorem, mass bound, source refinement or endpoint.

## Before / after and guards

Before: `HonestCodeWellFormed3` does not express transcript progression.
Round76's `old_honest_allows` proves it permits `unprefixedCode` at every seed,
history and oracle; that code has one challenge read and no producing prefix.
No queried-or-Collision transport followed from that predicate alone.

After (authorized by the Round76 ruling, without modifying the old predicate):

```lean
TranscriptChained code := ∀ seed x h H,
  LogTranscriptChained x (eval (complete h.table H) (code seed x h)).1
HonestCodeWellFormed4 code := HonestCodeWellFormed3 code ∧ TranscriptChained code
```

The full definitions are at AspisRR77TranscriptChained.lean:18–70 and in the
complete numbered source transcript. For EVERY actual `challengeInput s` read,
there is an indexed chain of strictly earlier reads in that SAME evaluated
call log, starting with `semanticStartAddress x C1` for the call's OWN x.
Every next input uses the preceding RECEIVED answer. The schedule includes
row-zero absorb/advance, rows1..26, the tag reseed retaining row26's advance
answer, rows27..31, all eight Q22 advancement states, rho and the continuation
through row39. Row32 can resume from the scanner-selected earlier Q22
advancement; it is not forced to use the eighth advance. Payload operands are
the literal framed bytes, so no semantic/opening payload encoding is silently
identified. Cached and rejected reads are included; history reads alone cannot
satisfy a chain.

- `unprefixed_violator` (TranscriptChained:92) excludes Round76's actual code.
  This is not a counterexample under all provider/joint-law premises or a
  statement about the pinned client.
- `chained_satisfier` (ChainedGuard:117) proves H4 for an actual chained Program;
  `satisfier_nonempty` (ChainedGuard:158) proves its log length is **73**.
  It includes the full producing chain through row31 and eight Q22 states,
  then a real challenge read. It has no separation/freshness hypothesis.
  Its empty returned private run guards H4 satisfiability only; provider,
  joint-law conformance and acceptance of that diagnostic are not claimed.

## Coll coverage check — PASS

`BinCombinedMerkleCollision.Coll` abbreviates
`BinRawByteCollisionTargets.event`, i.e. `hitsBad (AllAddressCollision.bad iv pred Q)`
on the unrestricted-byte shared log. Its output-collision arm is NOT restricted
to Merkle-domain reads. `Round50.recorded_equal_or_collision` already proves
that two recorded equal outputs imply equal byte inputs or this SAME Coll.
`transcript_collision_covered` (TranscriptChained:102) specializes it to a
same-answer pair at distinct arbitrary byte inputs. Transcript-domain pairs
are included without any new event, domain precondition or new mass term.
Consistency and total-first-read Q are exactly the existing interface, derived
from the actual evaluation / named budget in the consumer. The STOP condition
in the brief therefore did not apply.

## Every retained premise and source conformance

The full statement of EVERY theorem, including every binder, file and line,
is in RR-LEAN-ROUND77-THEOREMS.json; RR-LEAN-ROUND77-STATEMENTS.md retains the
complete numbered source, including all definitions. Their common limit is
model/interpreter mathematics, never a claimed emitted/Rust refinement.

The operational theorem's data are H, iv, n,c,Q, sample,code,nc,pc,adv,D.
Its ONLY retained protocol/source preconditions are:

1. `ChronologicalProviderFixed n c code`: the existing chronological-provider
   row, used for exact call log equality and prefix decomposition.
2. `HonestCodeWellFormed4 code`: H3 retained verbatim, plus the authorized
   syntactic TranscriptChained clause. H3 is not discharged here.
3. The universal total-first-read bound Q on the actual T: the existing
   collision-budget precondition; no numeric budget is asserted.
4. Acceptance of that actual run, an actual invocation-list member, d < 8,
   and an actual indexed matching read in that invocation: exactly the branch
   antecedent being classified, not source contracts or assumed conclusions.

Consistency, table agreement, both chains, phase matching, queried membership
of the served statement and all receipt inclusions are DERIVED. The helper
shape/index/recording hypotheses in the complete statements are mathematical
local antecedents discharged in this consumer. `Named`, `Executed`,
`BuildRecorded` and `ChainAt` are derived proof invariants/receipt propositions;
none is a retained assumption on the experiment. No new joint-law, prefix,
entropy, independence, collision-freedom or oracle-injectivity premise is added.
The deterministic argument does not need the joint-law row; it remains open
where other lane results require it.

**Client conformance item, OPEN** in the structured-stream/honest-code attachment:
at client `aee17fea8c4`, establish TranscriptChained for the actual code using
`crates/aspis-r1-cost-probe/src/r1_wire.rs:311–337`,
`transcript.rs:7–24` and `38` onwards, and `prover.rs:445–465`.
These are the public-init, semantic absorb/squeeze/advance, retained-state tag
reseed and row31 Q22 loop sites. The full clause includes later continuation
reads too. This record does not discharge that source attachment, the retained
provider/joint law, source opening budget or wallet ownership/sampler items.
No Rust, emitted Lean, Aeneas library, keys or wallet state was changed.

## Validation and receipts

RR-LEAN-ROUND77-COMPILES.json contains **all 50 attempts** (18 exit0 and 32
failed elaborations/import probes), not just successes. Each has exact target,
command, committed source revision and checked SHA256, full X20 LEAN_PATH,
exit, wall time, peak RSS, swaps, cgroup limits/events/admission and stdout.
The collector checks every attempt's hash against its stated committed source.
RR-LEAN-ROUND77-INPUTS.json maps all eleven FINAL sources and objects to their
successful attempts. RR-LEAN-ROUND77-AXIOMS.json records all **58** final theorem
audits; every set is a subset of `[propext, Classical.choice, Quot.sound]`.
The final queried_or_collision set is exactly those three. No emission external
or new axiom occurs. Failed diagnostics containing sorryAx are retained and
are not credited as successful evidence.

All final targets use:

```text
FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh MODULE REV
lean -j1 -M7000 -DElab.async=false -o W/p0/rr/objs-x20/MODULE.olean.new W/p0/rr/src/MODULE.lean
LEAN_PATH=W/p0/rr/objs-x20:$(cat W/p0/rebuild-x20/final/lean_path_verifier_bind.txt)
W=/home/dombarker/project-offloads/future-version-20261111
```

| Final module suffix (AspisRR77) | Receipt in W/receipts | Revision | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| AcceptedPrefix | rr-r77-accepted-4 | a0b28a07f9b | 0 | 0:01.69 | 4434656 | 0 |
| ActualCalls | rr-r77-calls-4 | 996392e4d6f | 0 | 0:01.89 | 4432492 | 0 |
| CanonicalReads | rr-r77-reads-4 | 1abddceae42 | 0 | 0:01.69 | 4433264 | 0 |
| CanonicalRecorded | rr-r77-recorded-2 | aee2fce9419 | 0 | 0:02.15 | 4447920 | 0 |
| CanonicalState | rr-r77-canonical-4 | 34aeb3f995f | 0 | 0:02.40 | 4454096 | 0 |
| ChainBinding | rr-r77-binding-6 | 4138a60e101 | 0 | 0:02.22 | 4438200 | 0 |
| ChainedGuard | rr-r77-guard-6 | f2beabb1efb | 0 | 0:02.25 | 4439328 | 0 |
| ChallengeBinding | rr-r77-challenge-6 | 0df2469444d | 0 | 0:03.30 | 4460208 | 0 |
| QueriedOrCollision | rr-r77-final-4 | 912e3774032 | 0 | 0:01.78 | 4435392 | 0 |
| QueryReceipts | rr-r77-queryreceipts-5 | f2f95e7b182 | 0 | 0:01.86 | 4441200 | 0 |
| TranscriptChained | rr-r77-chain-5 | f2beabb1efb | 0 | 0:01.73 | 4435480 | 0 |

HOLD was absent before every launch and checked again by the wrapper. One lane
scope at a time, MemoryHigh=6GiB, MemoryMax=8GiB, MemorySwapMax=0. No memory kill,
raised limits, heavy Rust gate, package replay or unchanged full regression.
The lane directory is 58MiB, below 3GB. X20 base-path SHA256 is
`f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`.
Existing rr/objs-x20 and read-only rebuild roots were reused by reference;
no retired overlay or object tree was copied. Round76/73/68/57/51/50 and other
unchanged dependencies were reused, not recompiled. The selected modules were
compiled in dependency order, then the operational bridge. Two premature
dependent probes (guard-1 and reads-1) failed on missing dependency objects
before elaboration; those failures are retained. Other failures were namespace,
proof-layout, binder/index, projection and type inference issues. A concrete
transcript-statement projection hit default heartbeats in canonical-3; the
replacement is the generic symbolic actual_statement lemma, without a raised
limit. Address projection recursion failures in reads-3 were replaced by named
symbolic byte/frame rewrites, not larger limits. No false-obligation or client
counterexample is claimed for these elaboration failures.

Landing review evidence is RR-LEAN-ROUND77-LANDING.json. The review is a tool
check, not a security theorem. Only RR/model X20 credit is claimed; no Pool/X21
or emitted-source credit is taken.

Out of scope: **obligations 9–13; joins (2) and (3); the endpoint**. Obligation8's
remaining work is the pre-answer selector against previously published roots
and accepted Available' at that selected instance's prior cut. The reused
Round75 count remains Q_H + Q_S + 1; Q_S is honest sampler work and stays
explicit. No attacker-work-only headline or S0 conformance is asserted.
Status: target not yet established.

Landing review: at `7a944b31d5f`, against pinned origin `13bb0f7de84`,
`review_landing.py` exited **0**, trial tree `e66738cccfa4`. It reports 11/11
clean exact-source X20 compiles; no unsound constructs, raised limits, missing
source hashes or co-author lines. The only non-add change is the requested
Round77 append. The retired bind-first and Pool/X21 informational rows confer
no Pool credit. Subsequent updates record this result only; Lean hashes are
unchanged and no unchanged regression was repeated.
Status: target not yet established.
