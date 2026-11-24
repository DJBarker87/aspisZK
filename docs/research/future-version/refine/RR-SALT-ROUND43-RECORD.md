# RR-SALT round 43: campaign visit cache agreement, partial

Proved: every visit in the generic chronological campaign starts with a cache agreeing with its complete oracle, for any sampler and call code; this includes the existing `genR3S'` run and any future indexed code constructed using the same game. At such a visit, a stage leaf receives its oracle label if the consumer's structured reads agree with that oracle. Open: construction of the indexed campaign and proof that its structured consumer reads agree, recursive build validity, the terminal satisfier, terminal bound and complete size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: this advances RR obligation 15's model transport, needed for obligation 13's composition; neither is closed.

## Remaining obligations, in order

1. Partial: campaign visit caches agree with the oracle for arbitrary code; actual stage-tree reads agree and preserve the cache. Connect the future indexed campaign's structured consumer reads to those stage reads and obtain unconditional received answers for its leaves.
2. Partial: stageBuild's root and a height-zero single-leaf fixture are valid. Prove indexed event lookups and recursive child-reference validity.
3. Open: marker placement and full consumer validity and coverage at the default tag and marker, including saves.
4. Open: construct `genR3I` from the generalized indexed tree with actual family, attempt salt and node tag.
5. Open: stage-by-stage and campaign erased-program, oracle-log and public-output replay equivalence.
6. Open: saved-leaf inventory, same-instance label and publication visibility attachments for that run.
7. Open: joint real-shaped terminal-arm satisfier for every branch without restricting adversary submissions or queries.
8. Open: instantiate label-window transport and prove `terminal_mass_window` on `genR3I`, with exceptional branches and query budget.
9. Open: compose remaining END obligations, including stored arm, freshness and collision charges, into `RR_end_R3`.
10. Open: derive the complete requested size table from the established bound.

## Statements and scope

The following are the complete Lean declarations, with their implicit section variables `Tape`, `O`, and `R` types for the `vagree_*` helpers. `VAgree H` follows the actual oracle branch of a trace and requires agreement at every visit; its definition is in `AspisRRSalt43Visit.lean:18`. The copied generic argument is the round 224 proof factored over the smaller round 26 dependencies. It is not an additional assumption on the adversary.

`AspisRRSalt43Visit.lean:23`:

```lean
theorem vagree_lift (H : Bytes → State) (origin : VisitTrace.Origin) (P : Program Bytes State O)
    (k : O → Trace Tape R) (tail : VAgree H (k (eval H P).2)) :
    VAgree H (seq (lift origin P) k)
```

`AspisRRSalt43Visit.lean:30`:

```lean
theorem vagree_seq (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
    (head : VAgree H P) (tail : VAgree H (k (eval H (erase P)).2)) :
    VAgree H (seq P k)
```

`AspisRRSalt43Visit.lean:38`:

```lean
theorem vagree_invoke (H : Bytes → State)
    (code : Public → History → Program Bytes State (JointCall Tape))
    (x : Public) (h : History) (agree : TableAgrees H h.table)
    (k : Reply → History → Trace Tape O)
    (tail : ∀ reply hh, TableAgrees H hh.table → VAgree H (k reply hh)) :
    VAgree H (invoke code x h k)
```

`AspisRRSalt43Visit.lean:50`:

```lean
theorem vagree_game {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    VAgree H (VisitTrace.game sample code nc pc adv j xs hs q h)
```

`AspisRRSalt43Visit.lean:79`:

```lean
theorem vagree_experiment (H : Bytes → State) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Trace Tape Outcome) (head : VAgree H P) : VAgree H (VisitTrace.experiment D d P)
```

`AspisRRSalt43Visit.lean:85`:

```lean
theorem vagree_member (H : Bytes → State) (P : Trace Tape O) (agree : VAgree H P)
    (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) : TableAgrees H v.history.table
```

`AspisRRSalt43Visit.lean:100`:

```lean
theorem campaign_visit_agree {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2) :
    TableAgrees H v.history.table
```

`AspisRRSalt43Visit.lean:115`:

```lean
theorem genR3S_visit_agree {n : Nat} (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun)
    (hv : v ∈ (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2) :
    TableAgrees H v.history.table
```

`AspisRRSalt43Received.lean:16`:

```lean
theorem visit_stage_received {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (root : State) (x : Public) (r : SRun)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = H av.1)
    (j i : Nat) :
    let l := stageLeaf D tape v.history m y c id root H i
    Round50.receivedAt x v.history r j l.address (H l.address) = l.label
```

The generic helpers' hypotheses state the trace invariant for the relevant head, continuation, initial cache or visit; they establish closure of that invariant under the stated program constructors. `campaign_visit_agree` needs only membership in the actual experiment, a witness to the conclusion's subject, and derives initial agreement from the empty table. `genR3S_visit_agree` specializes it. `visit_stage_received` additionally assumes `consistent`, agreement of every structured read of the supplied run with the oracle; this is a structural condition on the instrumented run, not a restriction on submissions or queries. It is not yet proved for the missing indexed campaign. The stage parameters and supplied `r` are arbitrary; the theorem does not assert that `r` is the generated stage. No source-level claim or terminal event bound follows.

## Sizes and validation

The full END table cannot be derived until `RR_end_R3` and its terms exist. For reference only, round 16's separately proved `total16` charge sheet has the following sizes in units of 2^-100; it is not an END bound. Columns are seed collision, TouchLab, NodeHit, and their total, respectively (rounded values from round 16):

| n | Q | seed collision | TouchLab | NodeHit | total16 |
|---|---|---:|---:|---:|---:|
| 1 | 1 | 3.07e-46 | 8.76e-47 | 1.74e-33 | 1.74e-33 |
| 1 | 2^40 | 3.07e-46 | 9.63e-35 | 1.51e-28 | 1.51e-28 |
| 1000 | 1 | 3.50e-40 | 8.26e-34 | 1.30e-27 | 1.30e-27 |
| 1000 | 2^40 | 3.50e-40 | 9.71e-32 | 1.53e-25 | 1.53e-25 |

The X20 compile receipts, hashes, revision, ordered search path, cap and axiom audits are in `RR-SALT-ROUND43-RECEIPTS.json`. Existing objects were reused. The first attempt to import round 224's module exposed a missing transitive dependency object on the permitted path; the source was changed to use its smaller dependencies, without rebuilding that object. The receive theorem was compiled against the same visit declarations before the latter's additional axiom-print commands were added. Landing check exits 0.

Stopped within item 1 at the connection between the generalized stage reads and the indexed consumer run. Next: construct that run and prove its structured-read consistency, then use `visit_stage_received`; continue with recursive child validity. The terminal satisfier and subsequent endpoint remain open. Status: target not yet established.
