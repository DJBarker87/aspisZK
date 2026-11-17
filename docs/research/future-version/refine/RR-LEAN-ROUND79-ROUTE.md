# Round 79 — existing prediction charge; publication-to-freshness STOP

**Part (b) passes: the existing Coll DOES charge a fresh answer matching a
parsed value in an earlier input. Part (a) is NOT established.** The requested
unmatched-root deliverable is therefore incomplete. No event, bound, source
premise, or security target is changed. Part (c)'s condition is false: no new
candidate event is proposed or added. Obligation 4 stays DONE (Round64, lead
accepted); obligation 8 stays OPEN.

First fetched origin and merged origin/future-version, exit 0, fast-forward
6fa1bb2460a → 5f4952ca037f17794b65fad1130d48ea750305f0. Read the complete
/Users/dominic/ZK/AGENTS.md, Round55's thirteen obligations, and the full final
Round78 review in RR-LEAN-ROUND21.md. Client pin remains
aee17fea8c4c1a015fe04de70cef1a283be2519e. The pin record now also describes a
later Pool pin; this round uses model mathematics, no Pool/emitted function,
and makes no source-refinement claim for either pin.

## Exact coverage audit (b), correcting the Round78 audit

The Round78 STOP's claim that Coll needs two distinct inputs with equal
answers was too narrow. That is ONE sufficient witness. The full event also
charges parsed input targets. The lead's requested definition check finds
that charge already present; no additional mass term is needed for it.

Read-only host source:
W/x6/ported-src/AllAddressCollision.lean:21–29. Full definitions:

```lean
def Small (T : Table I A) (Q : Nat) : Prop :=
  ∃ s : Finset I, s.card < Q ∧ ∀ b, T b ≠ none → b ∈ s

def bad {B : Nat} (iv : A) (pred : Fin B → I → Option A) (Q : Nat)
    (a : I) (T : Table I A) (f : A) : Prop :=
  Small T Q ∧ (f = iv ∨ (∃ b, T b = some f) ∨
    ∃ j : Fin B, ∃ b, (b = a ∨ T b ≠ none) ∧ pred j b = some f)
```

Here `pred` is a parameter, instantiated by the following FULL definition
and its readers, W/x6/ported-src/BinRawByteCollisionTargets.lean:21–36:

```lean
def fixed (offset : Nat) (input : Bytes) : Option State :=
  if offset + 32 ≤ input.length then
    some (stateOfBytes (input.drop offset)) else none

def trailing (input : Bytes) : Option State :=
  if 32 ≤ input.length then
    some (stateOfBytes (input.drop (input.length - 32))) else none

def child (j : Fin 2) (input : Bytes) : Option State :=
  (BinMerkleNodeCodec.parse input).map fun cs => cs j

def pred (j : Fin 5) (input : Bytes) : Option State :=
  if h : j.val < 2 then child ⟨j.val, h⟩ input
  else if j.val = 2 then trailing input
  else if j.val = 3 then fixed 38 input
  else fixed 0 input
```

The SAME file defines:

```lean
def event {O : Type} (iv : State) (Q : Nat) (v : View Bytes State O) : Prop :=
  hitsBad (AllAddressCollision.bad iv pred Q) emptyTable v.1
```

BinCombinedMerkleCollision.lean defines:

```lean
abbrev Coll {O : Type} (iv : State) (Q : Nat) (v : View Bytes State O) : Prop :=
  BinRawByteCollisionTargets.event iv Q v

def kappa (Q : Nat) : ℚ := 6 * (Q : ℚ)^2 / (256^32 : ℚ)
```

At the fresh root-address read `a`, an earlier frame address `b` has
`T b ≠ none`; `pred 2 b = some (H a)` or `pred 3 b = some (H a)` supplies
the final arm of bad. `Small` is derived from the existing total-first-read
budget, not assumed as a new freshness premise. This covers specified parsed
positions, not arbitrary substrings of unrestricted input. In particular,
the later Q22 squeeze address contains a chained state, not the literal root;
it must not be confused with its producing root frame.

The five target maps already cost the existing `6*Q^2/2^256` bound, where Q
counts TOTAL first reads of the same shared log. This is reused from
BinCombinedMerkleCollision.mass; no new mass proof or numeric Q is asserted.
Q_S remains explicit in the separate paid-family count Q_H+Q_S+1; it is
honest work, not attacker work. No Q_S=0 or numeric k is assumed.

Full read-only source snapshots, SHA256 values and paths for all four audited
model modules are in RR-LEAN-ROUND79-INPUTS.json. They were inspected, never
modified or rebuilt.

## Proved route and the exact boundary of (a)

Full statements with all implicit context and line numbers are reproduced in
RR-LEAN-ROUND79-STATEMENTS.md. All new theorems are conditional model helpers
or local diagnostics, not source refinements or an instantiated security result.

* AspisRR79FreshPrediction.lean:16, `initial_root_target`: the literal
  semanticStartAddress x root is read by existing pred 2 as exactly root.
  Only x/root data are quantified; no hypothesis.
* :22, `middle_root_target`: pre ++ bytes root ++ tail is read by pred 3 as
  root when pre.length=38. That premise is exactly the frame-position case
  being classified, not a claim about all accepted inputs.
* :32, `prediction_into_collision`: for ANY containing view v, consistent
  with H and within the existing total-first-read Q, if root address a and
  frame are read, an existing pred j parses H a from frame, and a does NOT
  precede frame, then the SAME BinCombinedMerkleCollision.Coll iv Q v holds.
  Proof: contrapositive of AllAddressCollisionTrace.parsed_target_after.
  Read, parse and nonprecedence premises describe the prediction branch;
  they are not discharged from accepted nonpublication.
* :48, `initial_prediction_into_collision`: the literal C1 specialization;
  its parser premise is discharged by initial_root_target. Consistency,
  budget, the two reads and nonprecedence remain explicit.
* :62, `later_first_definition`: if a frame occurs at index i, root address
  a occurs somewhere, a differs from frame, the log is consistent, and a is
  unread at every k<i, there is a FIRST read (a,H a) at a strict later t>i.
  Minimality is over every earlier index and answer, including cache repeats.
  This proves the numerical chronology step for the UNREAD-ADDRESS branch.
  It does not replace that antecedent with absence from beforeCalls.

These are direct branches/helpers for the brief, not new restrictions on the
game. Their hypotheses are listed completely above; no H4/provider/joint law
is needed or discharged for these generic log implications. In particular,
neither a first-definer conclusion nor an accepted-unmatched implication is
placed in a conformance field.

## Why publication absence cannot silently supply the missing antecedent

The lead's statement that an honest root's FIRST definition is its honest
Merkle-root query is stronger than the existing owning-root receipt.
Round54.accepted_root_read obtains an honest owning read of the reused root
and a globally recorded address with H address=root. It does NOT say that
address was fresh in the call's history. Round53 was specifically written to
preserve this distinction: fresh_outside_then_owning_read proves a prior
outside first definition is consumed by a later owning buildNode, even with
different fallback annotations. RootsBuilt/H4 did not remove that cache case.

The compiled local scheduling counterexample is
AspisRR79PublicationAudit.lean:26, `unpublished_does_not_mean_unread`.
For arbitrary H, x, a, subsequent code and submission, the ACTUAL game with
the legal `predefiningSample` has this prefix:

```
read 0: sampler asks a, obtains R = H a
read 1: sampler asks semanticStartAddress x R
        beforeCalls = []; beforeLog = [(a,R)]
then:   invoke the supplied code
```

The frame is an extended-paid-family sampler read. There is no previously
published matching root (there are no completed calls at all), but the root
answer was defined at read 0, strictly EARLIER, not later. This is a
counterexample to the proposed inference from the two scheduling facts
alone. It is not a counterexample to ReusedAccept under all retained premises.
The code parameter is arbitrary; the theorem asserts no root membership,
acceptance, provider or H4 satisfier for that parameter.

AspisRR79PublicationAudit.lean:45, `cached_completed_root`, separately proves
an actual completedSingle RootRead at a cached history, for the depth-zero
root/position shape (l.label=l.root, l.position=0) and the cache hit
h.table l.address=some l.root. These are the local cache case's antecedents,
not a new requirement on callers. It demonstrates compatibility of the
owning-receipt definition with cached answers; it does not assert an accepted
22-opening tree or client conformance. The internal-node version is the
unchanged Round53 theorem quoted above, reused rather than recompiled.

Consequently (a) is NOT proved for an accepted root absent from the published
prior inventory. An earlier sampler/adversary definition of the root address
is a third branch that must be analysed in the full accepted context. The
current proofs do not show it is Coll, Outside, Reuse, or impossible. No
counterexample to the complete accepted context is claimed. The unread-address
condition of later_first_definition or nonprecedence condition of
prediction_into_collision is NOT attached to the endpoint as an assumption.
This record stops with that precise missing implication instead of claiming
the requested unmatched ⇒ prediction theorem. This is a different blocker
from (c): coverage is present; publication-to-freshness is not established.

## Validation and receipts

RR-LEAN-ROUND79-COMPILES.json contains every attempt's exact target, command,
source revision/hash, LEAN_PATH, exit, time, peak RSS, swaps, cgroup peak,
admission and limits, and complete #print axioms output. Targets were compiled
from committed source; the generic changed module ran first, then its
dependent diagnostic. RR-LEAN-ROUND79-COLLECT.py only reads receipts.

| W/receipts/ attempt | Target | Revision | Exit | Wall s | Peak RSS KiB | Swaps |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| rr-r79-pred-1 | AspisRR79FreshPrediction | 7ea912e4b47 | 1 | 1.69 | 4,419,436 | 0 |
| rr-r79-pred-2 | AspisRR79FreshPrediction | 5e2da4f0813 | 0 | 1.72 | 4,430,792 | 0 |
| rr-r79-audit-1 | AspisRR79PublicationAudit | 5e2da4f0813 | 0 | 2.18 | 4,431,972 | 0 |

Attempt 1 failed at an untyped existential index; its generated error-recovery
axioms include sorryAx and are NOT proof evidence. The corrected final source
has exit 0. All SEVEN final theorem audits use only subsets of propext,
Classical.choice, Quot.sound; no emission external or other axiom appears.
The publication-audit compile emits an unused-variable warning for its
depth-zero root-shape antecedent; there is no proof error.

Every launch checked HOLD, then used fv_slot.sh with FV_CAP_G=8 and a unique
attempt name; wrapper rechecked HOLD. Limits were MemoryHigh=6 GiB,
MemoryMax=8 GiB, MemorySwapMax=0. At most one lane scope ran at once.
LEAN_PATH starts with the existing fresh-X20 rr/objs-x20 overlay followed by
the exact X20 base path (SHA256
f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2).
Dependencies were reused by reference, no retired overlay or object tree
copied. Host lane footprint was 58M. No package/manifest replay, Rust gate,
emission build, key operation or client-conformance check ran. Landing review
is recorded separately in RR-LEAN-ROUND79-LANDING.json.

Remaining blocker/next deliverable: analyse the earlier-defined but unpublished
root branch in the SAME accepted experiment, and prove its existing-event
route or give a full accepted-context counterexample. Then compose that with
the proved fresh-prediction charge. No prior-cut coverage work is credited.

Out of scope: obligations 9–13; joins (2) and (3); the endpoint; prior-cut
coverage (Round80). Status: target not yet established.
