# RR-LEAN round 98 — obligation 8 closed in the conditional operational model

**The ONE deliverable compiles. Obligation8 DONE at the existing conditional
authored operational-model boundary. Obligation4 remains DONE (Round90 lead
accepted).** Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e.
This is not Rust/client conformance, emitted-source refinement, a probability
law or an endpoint/security release. Status: target not yet established.

Read the complete /Users/dominic/ZK/AGENTS.md, Round55 thirteen obligations,
Round97 lead review (RR-LEAN-ROUND21.md:7409) and RR-LEAN-ROUND78-STOP.md.
First fetched origin (exit0), then merged origin/future-version (exit0),
fast-forward f0cf24fc924d132338d14963f4c2971613eae928 to 556e943dea26bfc23b66d07d1afa523eeff2901d.
Final fetch and merge exited0; already up to date. New files only except the
explicitly requested append to RR-LEAN-20261116.md. No old Lean/model/event,
Rust/emission/library or HW-SPEC modification. No wallet or key operation.

## Exact established claim

`AspisRR.Round98.obligation8` (AspisRR98Obligation8.lean:21) quantifies over
EVERY `Round56.Candidate D z p q kind k v` on the SAME accepted reused
experiment. It DERIVES an indexed actual FIRST-definition cut of that
accepted proof's first Q22 input (d=0), successful pre-answer root decoding,
a successful owner selection, and a Round75 family index i. The index is
EITHER its actual paid adversary/sampler occurrence (duplicates/cache hits
retained), OR the extra final-submission index with verifier origin and
`f.beforeCalls = z.calls`. Its family cardinality is <= Q_H+Q_S+1.
It then derives all22 clauses

```lean
∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
  (OraclePortSelectedDraft.index q kind pos.val)
```

and the EXACT Round78 required kernel-facing result

```lean
Round96.rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
Round96.rawChoice q ⊆ Round73.opened f (s.2.1,kind)
```

rawChoice remains Finset.univ.image q. opened remains the exact Round70
pullback of the PRIOR openedPositions inventory. No terminal substitution.
All positions, duplicate rules and kind2 u/4 transport are the unchanged
Round96/Round70 interfaces. The prior cap under SourceOpeningBudget remains
Round73.opened_cap / Round92; k stays symbolic, wallet-conformant used-instance
k=1 stays conditional. No new numeric k or Q_S=0 assertion.

Before/after: Round97.root_cut_attachment universally analyzed a SUPPLIED
non-honest literal root-bearing game cut with explicit inputRoot agreement.
The new theorem universally analyzes the SAME accepted Candidate and DERIVES
its actual first-Q22 cut and indexed paid/final attachment. Its top signature
has NO successful-selection, prior-publication, root-bearing-cut, parser-
agreement, prefix-chain or prior-coverage antecedent. Neither candidate/event
carrier nor failure event nor raw-choice conclusion is weakened. Full exact
statements and every helper's explicit premises: RR-LEAN-ROUND98-STATEMENTS.md.

## Parser, chain, matched/unmatched and final branch

1. **Corrected root parser, old retained.** Round98.inputRoot recognizes
   public initialization/kind0; row2/kind1; row30/kind2. Kind2 uses existing
   collision target3, offset38. The source payload is wire offset7751,
   256 bytes (32-byte folded root plus224 bytes); row28 is separate offset7495.
   `canonical_root_frame` proves producing phases0/5/62 are EXACTLY the source
   frames from rows0/2/30. `accepted_root_parser` derives parser agreement from
   SAME accepted parsed p/q and the existing targets40 theorem; it is not an
   added conformance clause or hypothetical callback.
2. **Producing-chain decoder.** producer chooses the uniquely determined
   recorded input for a prior answer; predecessor reads leading state except
   phase55's trailing reseed state. traceBack symbolically walks backwards
   from phase64 to the appropriate root phase. decodeRoot takes ONLY query
   bytes, strict pre-answer log and a fixed kind coordinate. The three fixed
   coordinates form the selector map; no accepted q or supplied root is an
   argument. Consistency/injectivity and full canonical producer membership
   are derived off the SAME existing Coll through parsed-target chronology.
   `accepted_decoder` decodes all3 roots at ANY occurrence of that first-Q22
   input, including its first definition. `candidate_first_decoder` transports
   canonical replay to the actual H cut list, retains p/q/kind/owner, proves
   freshness, and supplies a root-bearing frame STRICTLY BEFORE that cut.
3. **Same-event unmatched route.** `unmatched_before_query` extends Round95's
   existing leaf-prefix route to an existing-target root frame before the
   query. It uses the unchanged salted-leaf Outside2/Reuse predicates,
   DuplicateHonestLeaf and Coll, not an event for an unpublished transcript.
   The global theorem discharges its frame/order premise with the decoder,
   and derives prior publication by excluding those exact events.
4. **Matched and final composition.** `published_owner` uses Round95 witness
   composition and Round96 selectOwner on the SAME p/q/kind. The simulator
   case is excluded using DERIVED completed-call containment and Round86's
   CORRECTED producing-chain binding (not the retired all-answer root clause).
   Game has no verifier queries. Verifier suffix cuts retain precisely the
   terminal completed calls, so the fresh first definition uses the extra
   final index and prior publication follows from the Candidate's actual
   owning call. `Round96.selected_prior` then supplies all22 prior clauses and
   raw transport. Selection is an OUTPUT, including this branch.

The final branch's decoder log is the actual first-definition verifier cut's
strict prior log, which can include verifier work. Its completed-call DATA
is exactly the final-submission inventory. This does not claim those query
bytes/log existed before verifier execution, or a conditional Q22 law for
that branch. Obligation9 must use this EXACT interface. Both selector functions
are noncomputable mathematical functions, like the pre-existing selectOwner;
no extractor runtime/cost claim is made.

## Source rows and retained assumptions

RR-LEAN-ROUND98-SOURCE-ROWS.json records read-only git blobs, SHA256s and numbered
excerpts. At client aee17fea8c4, crates/aspis-r1-cost-probe/src/r1_wire.rs:301–315
binds the initial C1 root; :39–48 gives row2's32-byte root record;
r1_semantic.rs:395–402 identifies C1 and row2 roots. prover.rs:447–465 constructs
the folded root then absorbs root++c1bytes at row30 before queries at31;
compact.rs:11–18,25–46 fixes the stored layout. Model source
OraclePortCompactDraft.lean:68–84 fixes offsets16/7751 and row30's256 bytes;
OraclePortBatchDraft.lean:57–62 fixes all3 committedRoot definitions.
The compiled source-to-frame equations are MODEL facts. These citations do
not prove Rust/source conformance. No emitted source is used, so emission
external contracts and PlatformWord64 are not invoked.

Retained top premises are exactly: Round95.HonestRunsClassified (unchanged
Round89 corrected clauses plus InstancePerCall), ChronologicalProviderFixed,
ConditionalTableLawFixed, universal total-first-read Q, ReusedAccept,
not MissingLabelSHA2/Collision/DuplicateHonestLeaf/Outside2/Reuse, and the
Round75 Q_H/Q_S accounting. Candidate is the universally analyzed branch,
not a new source precondition. All data binders and every generic helper
premise are reproduced in the statements record. New SimCovered/NoVerifier
are PROVED interpreter invariants, never installed as source hypotheses.
No source/trust/law assumption is added or silently repackaged.

## Validation and receipts

RR-LEAN-ROUND98-RECEIPTS.json retains ALL48 attempts: exact command argv,
source revision/hash, expanded X20 path, cgroup admission/limits/events,
exit/wall/RSS/swap and stdout including #print axioms. There are27 exit0
attempts and21 failed elaboration diagnostics. ALL13 final modules compile
in dependency order at revision6347a9fb3d8, via one final focused replay.
ALL43 final theorem audits use only propext, Classical.choice, Quot.sound or
subsets. No emission external, sorryAx or nonstandard axiom in final evidence.

| Final module (AspisRR98 prefix) | Receipt W/receipts/ | Exit | Wall | Peak RSS KiB | Swaps |
|---|---|---:|---|---:|---:|
| AcceptedDecoder | rr-r98-final-accepteddecoder-1 | 0 | 0:02.17 | 4434680 | 0 |
| AcceptedFrames | rr-r98-final-acceptedframes-1 | 0 | 0:02.39 | 4435796 | 0 |
| CandidateDecoder | rr-r98-final-candidatedecoder-1 | 0 | 0:02.34 | 4436292 | 0 |
| ChainDecoder | rr-r98-final-chaindecoder-1 | 0 | 0:02.64 | 4438812 | 0 |
| CutOrigins | rr-r98-final-cutorigins-1 | 0 | 0:02.32 | 4431780 | 0 |
| Obligation8 | rr-r98-final-obligation8-1 | 0 | 0:02.61 | 4439664 | 0 |
| PrefixChain | rr-r98-final-prefixchain-1 | 0 | 0:02.36 | 4434472 | 0 |
| ReplayCuts | rr-r98-final-replaycuts-1 | 0 | 0:02.17 | 4428272 | 0 |
| RootParser | rr-r98-final-rootparser-1 | 0 | 0:02.24 | 4432520 | 0 |
| SelectedOwner | rr-r98-final-selectedowner-1 | 0 | 0:02.15 | 4432264 | 0 |
| SimulatorExclusion | rr-r98-final-simulatorexclusion-1 | 0 | 0:02.21 | 4431184 | 0 |
| SimulatorReads | rr-r98-final-simulatorreads-1 | 0 | 0:02.46 | 4437860 | 0 |
| UnmatchedQuery | rr-r98-final-unmatchedquery-1 | 0 | 0:02.45 | 4437632 | 0 |


Final total compiler wall30.51s; peak4439664KiB; swaps0. Final manifest command:
`python3 docs/research/future-version/refine/RR-LEAN-ROUND98-REPLAY.py` (exit0).
Each target separately used FV_CAP_G=8 fv_slot.sh, timeout180,
lean -j1 -M7000 -DElab.async=false, MemoryHigh6GiB/MemoryMax8GiB/MemorySwapMax0.
Every launch checked HOLD immediately before launch and again in the wrapper;
one scope at a time. Existing rr/objs-x20 and X20 rebuild roots reused by
reference; no retired overlay or object-tree copy. Footprint well under3GB.

Failures retained: symbolic elaboration/projection/namespace/tactic issues.
AcceptedFrames attempt1 hit the DEFAULT heartbeat limit (19.37s,4424716KiB)
while elaborating concrete buildState phases. Replacement marked buildState
locally irreducible and used symbolic state congruence; no raised limit and
no memory-kill/larger-cap rerun. A parser attempt printed source_revision=067
by invocation typo; its hash identifies commit2f2e9ca5fcb. It is NOT final
source-revision evidence. The corrected parser and final replay receipts use
exact committed revisions. No failed diagnostic counts as an axiom audit.

Focused modules first, dependent bridges next, one complete final replay of
this round's13-module dependency closure. Earlier operational/model dependencies
and X20 roots reused, not rebuilt. No package-wide/frozen security manifest,
Aeneas/emission, Rust/arithmetic/SBF or adversarial/runtime suite was run: their
covered source/artifact did not change. review_landing.py is recorded separately
in RR-LEAN-ROUND98-LANDING.json; hygiene is not semantic/security release credit.

Out of scope: **obligations9–13; joins(2)/(3); the endpoint**. Client/provider/
joint-law implementation conformance remains open. Next deliverable:
obligation9's actual conditional RAW Q22 law and epsilonCoverage attachment
on this exact first-definition selector/prior-inventory interface, retaining
sampler accounting and the fresh verifier/final branch.
Status: target not yet established.

Round98 landing review at **c2930596ef7**, against **556e943dea2**:
exit**0**, wall**0.703s**, trial merged tree **c3ac8cb93df4**.
**RR-LEAN-ROUND98-LANDING.json** records **13/13 exact-source clean X20
compiles**, no unsound constructs, raised limits, co-author lines or out-of-lane
changes. Only the authorized master append is non-additive. Failed diagnostics
are retained separately and are not successful axiom evidence. No X21/Pool
credit claimed. Obligation4 DONE; obligation8 DONE at the conditional authored
operational-model boundary stated above; obligations9–13/joins/endpoint remain
open and out of scope. Status: target not yet established.
