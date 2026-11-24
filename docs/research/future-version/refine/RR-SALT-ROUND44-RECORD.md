# RR-SALT round 44: projected stage read bridge, partial

Proved: default-projected generalized events preserve the exact structured consumer read sequence; for a stage with those projected events, reads agree with the oracle and a campaign visit receives the stage leaf label. Open: proving the structural projection and event equality for the actual indexed campaign, recursive child validity, the terminal satisfier, terminal bound and complete size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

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

`AspisRRSalt44Projection.lean:16`:

```lean
theorem projected_reads (x : Public) (es : List TreeEvent)
    (projectable : ∀ e ∈ es, ∃ old, e.toDefault = some old) :
    allReads x ((es.filterMap TreeEvent.toDefault).flatMap SEvent.erase) =
      es.flatMap TreeEvent.reads
```

`AspisRRSalt44Projection.lean:33`:

```lean
theorem projected_stage_consistent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) (r : SRun)
    (projectable : ∀ e ∈ treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off,
      ∃ old, e.toDefault = some old)
    (events : r.events = (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape h m y c id root K) K n i off).filterMap TreeEvent.toDefault) :
    ∀ av ∈ allReads x r.erase.events, av.2 = K av.1
```

`AspisRRSalt44Received.lean:15`:

```lean
theorem projected_visit_received {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (root : State) (x : Public) (r : SRun) (n i off j k : Nat)
    (projectable : ∀ e ∈ treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root H) H n i off,
      ∃ old, e.toDefault = some old)
    (events : r.events = (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root H) H n i off).filterMap TreeEvent.toDefault) :
    let l := stageLeaf D tape v.history m y c id root H k
    Round50.receivedAt x v.history r j l.address (H l.address) = l.label
```

The quantified data are arbitrary. `projectable` is a structural condition on generated events; the existing consumer supports the default node tag, and this premise is not proved for an arbitrary stage tag. `events` identifies the supplied consumer run with the projected stage; it is not yet established for an indexed campaign. `hv` identifies a visit in the actual generic experiment. No hypothesis restricts adversary submissions or queries. The conclusion does not establish membership of the selected leaf in a tree, child validity, or terminal event satisfiability. The source declarations above are full theorem statements, including every hypothesis.

## Sizes and validation

The END bound and its terms are not yet established, so its complete size table cannot be derived. For reference only, the round 16 `total16` charge sheet is in units of 2^-100 and is not an END bound (rounded values):

| n | Q | seed collision | TouchLab | NodeHit | total16 |
|---|---|---:|---:|---:|---:|
| 1 | 1 | 3.07e-46 | 8.76e-47 | 1.74e-33 | 1.74e-33 |
| 1 | 2^40 | 3.07e-46 | 9.63e-35 | 1.51e-28 | 1.51e-28 |
| 1000 | 1 | 3.50e-40 | 8.26e-34 | 1.30e-27 | 1.30e-27 |
| 1000 | 2^40 | 3.50e-40 | 9.71e-32 | 1.53e-25 | 1.53e-25 |

The X20 receipts list source hashes, revision, attempt, limits, resource use, search path and axiom audits. Existing dependencies were reused. Landing check exits 0.

Stopped within item 1: prove projection for the actual stage tags and connect the indexed campaign's full structured events, including surrounding events, to the generated stages. Then prove recursive lookups and validity. The terminal satisfier remains open. Status: target not yet established.
