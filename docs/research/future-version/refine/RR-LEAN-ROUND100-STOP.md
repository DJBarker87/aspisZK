# Round 100: STOP at the joint scanner-law transport

The requested ONE deliverable, obligation 9, is **not established**. This is
an explicit STOP on step (3)'s additional law fact, not a counterexample to
the corrected campaign bound. No new law hypothesis is introduced. The three
symbolic lemmas below are preparatory indexing/interpreter facts only.

Read the complete /Users/dominic/ZK/AGENTS.md, Round55's thirteen obligations,
and ALL four steps of the Round99 lead review (RR-LEAN-ROUND21.md, final
section; commit 337253f084f). Initial `git fetch origin` and
`git merge origin/future-version` both exited0; merge said already up to date.
Origin/future-version was 15aaa3b97024f5af38ad571bb65df4d2be7ccb52;
prework HEAD was 337253f084f1a13d6c31e53bdf3d66c569e50911, which already contains
that landing. Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e.
No existing Lean, model, Rust, emission, library, event or key is changed.
Only new files and the explicitly requested master-record append are authored.

## Exact missing law fact

Name for the unresolved statement: **EarliestQ22ScannerDomination**. This name
is a record label, NOT a Lean axiom, definition, field, or theorem hypothesis.

Required statement, with quantifiers made explicit: for every reachable
strict pre-answer history h at a deterministic paid-family index i (including
its final-submission alternative), decode the producing chain and select the
instance and raw-carrier set S using h and the current input only. Suppose the
owning call is already completed there and the chain is indexed by its earliest
first-defined squeeze e. Under the actual memoized continuation from h,
including arbitrary permitted interleavings and queries of later-numbered
blocks before earlier-numbered blocks, the mass of

    the chain returns 22 legal indices all in S
    AND the required producing-chain linkage holds
    AND the existing Coll event does not occur

must be at most

    kernel(|S|, 262144, 22) = C(|S|,22) / C(262144,22).

An inequality sufficient for the power envelope would also suffice. A prefix
of positive mass may be normalized; acceptance, eventual chain selection,
success, and the absence of Coll must NOT be conditioned away or divided out.
This is a domination statement about the actual continuation, rather than an
assertion that answers remain uniform after conditioning on no Coll. Aborting
continuations contribute zero. Any comparison to an independently sampled
full vector must account for unused words/blocks and scanner exhaustion.

**This fact is not supplied by ConditionalTableLawFixed.** Its complete
expansion is in AspisRRObligationExecutionFixed.lean:20 and
AspisRRObligationConditionalTableLaw.lean:16:

    0 < n AND (forall x h, IsLaw (S x h)) AND
    forall x h (f : CallRecord -> Rational),
      sum_{(record,w) in S x h} w * f(record)
        = mean_tape (lazyMean (code tape x h) h.table
                      (fun result => f(result.2))).

It transports arbitrary tests of the COMPLETE honest call record. In
particular it retains the supplied table and the actual causal continuation;
it does not itself replace an out-of-order, indexed Q22 continuation by the
independent-answer scanner kernel. The local fresh-read equation is proved
verbatim in fresh_continuation below. Its right-hand side is still lazyMean
of `next answer` under `put t a answer`.

The required missing result is a **derived oracle-interpreter/chain transport
law**, not a proposed new cryptographic assumption. It may be provable from
the existing causal semantics, domain separation, collision alternatives and
symbolic scanner law. No impossibility or actual counterexample to the
corrected argument is asserted. The STOP does not claim that a single-query
conditional law could never support a chain-rule proof; the missing step is
precisely that proof with the actual indexed chain and continuation.

The existing R0C.QuerySource.successful_subset_exact/le is explicitly under
independentMean, with a successMass factor in the equality. The actual retained
law here is lazyMean. UnifiedQueryLaw.background_sampler_law also uses an
independentMean background; UnifiedCausalBound.first_hit_bound assumes its
hfixed density and applies to its own hitsChain3 decoder. Neither theorem
identifies this earliest-block event with that decoder or proves the required
transport. No hfixed premise is added to a new coverage theorem.

## What was proved, full statements and all hypotheses

Full line-numbered source, including ALL binders and statements, is retained
in RR-LEAN-ROUND100-STATEMENTS.md; exact source is
lean/refine/AspisRR100EarliestAudit.lean, SHA256
386bf587e26cd3e9f0012340898ab80e01fb99f6fc03692eec306e27e3ffdeb9.
All three are authored MODEL/indexing/oracle-interpreter theorems. None is a
source helper, source-to-model refinement, coverage attachment, or endpoint.

- earliest_index (:18): for any nonempty Block type and index : Block -> Nat,
  there exists d with forall b, index d <= index b. Only the nonempty carrier
  condition; no Prop premise, finite enumeration or concrete reduction.
- earliest_definition (:31): for any actual Trace T, oracle H, nonempty block
  carrier and address map, if every block address is actually read in run H T,
  there is an ACTUAL indexed QueryCut at the minimum of their firstIdx values.
  Its input, answer and strict prior-log length are identified, and no address
  in the family occurs earlier. The only Prop premise is recorded, the local
  read-membership branch. It is not a coverage/owner/uniformity premise.
  Duplicate addresses are allowed. This does not assume or prove that the
  block family is a particular accepted Q22 chain, or that distinct chains
  have distinct minima. It asserts neither paid origin nor the campaign count.
- fresh_continuation (:58): for arbitrary finite answer carrier A, table t,
  address a, continuation next and rational test observe, if t a = none,
  lazyMean (.ask a next) t observe equals the uniform mean over answer of
  lazyMean (next answer) (put t a answer) with that read prepended to the test.
  The only Prop premise is fresh, the branch condition at a first definition.
  DecidableEq I and Fintype A are generic interpreter type requirements.

No theorem takes EarliestQ22ScannerDomination, independence, target event
inclusion or epsilonCoverage as a premise. No new contract is added. The
recorded/fresh conditions above are local mathematical branch hypotheses,
not new assumptions of the protocol or an asserted obligation-9 closure.

## Status of steps (1)-(4)

1. Minimum first-definition indexing exists symbolically, including actual
   cut attachment. Accepted-chain instantiation, off-Coll injectivity INTO the
   PAID family and final-slot handling at that minimum are not established.
2. Round96.inventory_eq is reused evidence that a completed owner in a prefix
   fixes this instance's revealed set under InstancePerCall and structured
   saves. Completion before every block/minimum still needs the producing-path
   chronology transport. Round79.prediction_into_collision requires an actual
   parsed target and a nonprecedence branch; a squeeze input contains a state,
   not a literal commitment root. Round95's unmatched-root route additionally
   uses the existing Outside2/Reuse/DuplicateHonestLeaf exclusions. Merely citing
   Round79 does not establish this new completion assertion. No counterexample
   to it under the full unchanged exclusions is asserted.
3. **STOP:** EarliestQ22ScannerDomination above is absent; only the single fresh
   step, with the exact retained continuation, is proved. It is not added as
   an assumption. The scanner kernel is not applied to a different event.
4. Round98.obligation8 (:21) remains DONE on its existing d=0 domain and SAME
   candidate/exclusions, with Q_H+Q_S+1 accounting. It is NOT restated at e here;
   no Available' equality at e, union bound at e, or epsilonCoverage attachment
   is claimed. Finishing steps1-3 and that equality is the next deliverable.

## Proposed constants (arithmetic evidence reused, not a proved bound)

Retain the proposed campaign expression, with Q_S explicit:

    (Q_H + Q_S + 1) * kernel(264*k, 262144, 22),
    or the requested power envelope
    (Q_H + Q_S + 1) * (33*k/32768)^22.

At k=1 the power factor is exactly 33^22/2^330,
1.1679065878916687e-66 (approximately 2^-219.023329374114).
The binomial factor C(264,22)/C(262144,22) is
4.753634299697613e-67 (approximately 2^-220.3201514374094).
Exact rational arithmetic evidence is reused from RR-LEAN-ROUND99-CONSTANTS.json;
no numerical Lean evaluation, new measurement or coverage bound is claimed.
The cap <=264*k and SourceOpeningBudget have their unchanged Round92 scope.

## Validation actually run

RR-LEAN-ROUND100-RECEIPTS.json retains BOTH raw attempts, commands, source
revisions and SHA256, full expanded X20 LEAN_PATH, exit, wall, RSS, swaps,
axioms, cgroup limits, admission/reservations and memory events.

| Attempt W/receipts/ | Source revision | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| rr-r100-earliest-1 | 2e7d2658a83 | 1 | 2.08s | 4422816 | 0 |
| rr-r100-earliest-2 | d6145a194bb | 0 | 2.24s | 4431468 | 0 |

Attempt1 failed on classical predicate resolution and an unopened SRun
namespace. Fixed source then passed attempt2. The failed diagnostic's sorryAx
print is not validation evidence. All THREE final audits print exactly
[propext, Classical.choice, Quot.sound]; no emission external axiom occurs.
No memory failure or larger cap. Exact command shape:

    FV_CAP_G=8 bash W/fv_slot.sh rr-r100-earliest-2 180 \
      bash W/p0/rr/rr50-compile.sh AspisRR100EarliestAudit d6145a194bb
    lean -j1 -M7000 -DElab.async=false -o W/p0/rr/objs-x20/MODULE.olean.new W/p0/rr/src/MODULE.lean

W=/home/dombarker/project-offloads/future-version-20261111. HOLD was checked
immediately before each launch and again by the wrapper. Each job used its
own scope: MemoryHigh6GiB, MemoryMax8GiB, MemorySwapMax0. One lane scope at a
time; compiled sources were committed first. Smallest and only changed module
first. Fresh X20 rr/objs-x20 overlay followed by the rebuild-x20 path of record,
base path SHA256 f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2.
Existing dependencies were reused by reference, not rebuilt/copied; no retired
overlay. No package/manifest, Rust, Aeneas, SBF, emission or runtime replay.
RR-LEAN-ROUND100-COLLECT.py only collects receipts. Landing review is retained
separately in RR-LEAN-ROUND100-LANDING.json and does not certify obligation9.

Out of scope: obligations10-13, joins(2)/(3), the endpoint, Rust conformance.
Status: target not yet established.
