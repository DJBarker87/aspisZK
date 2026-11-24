# RR-SALT round 49: nodeC stage and cached answers, partial

Proved: parameterized structured execution preserves oracle-consistent caches; stage leaves receive their labels at nodeC, including at campaign visits under read consistency; a marker-bearing nodeC stage has the same reads and value as its program, and its height-zero indexed candidate is valid. Open: the actual indexed campaign and its consistency, recursive validity, downstream terminal consumer and terminal satisfier, terminal bound, RR_end_R3, and the size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: nodeC received answers at visits follow from oracle-consistent structured reads; establish that consistency for the actual indexed campaign.
2. Partial: height-zero candidate validity; recursive child validity remains open.
3. Partial: nodeC stage marker position and replay; full consumer validity and coverage remain open.
4. Open: construct genR3I with the nodeC indexed tree and actual family and attempt salt.
5. Partial: a marker-bearing stage replays; campaign erased-program, log and public-output equivalence remain open.
6. Open: inventory and same-instance visibility for that run.
7. Open: joint terminal satisfier for all branches.
8. Open: instantiate the terminal window transport and mass bound.
9. Open: compose RR_end_R3.
10. Open: derive the requested size table from the established END bound.

## Statements and scope

All statements below are model theorems. `agree` says the starting cache agrees with the complete oracle; `consistent` says the structured run's recorded read answers agree with it. These are execution-consistency obligations, not conditions on adversary submissions or queries. `hv` identifies an actual campaign visit; the generic campaign invariant proves its starting cache agreement. No claim is made that an arbitrary supplied run is the visit's own run, or that consistency has been established for genR3I. The marker and leaf fixture do not establish an inhabited terminal event. The ordinary-event and downstream terminal interpretation remain as in round 48; full nodeC terminal transport remains open.

The following are the complete theorem statements, with implicit universally quantified parameters as written in the sources.

`AspisRRSalt49Received.lean:17`:

```lean
theorem events_agree (node : NodeAddress) (K : Bytes → State) (x : Public)
    (s : Acc) (es : List SEvent) (agree : TableAgrees K s.table)
    (consistent : ∀ av ∈ es.flatMap (eventReads node x), av.2 = K av.1) :
    TableAgrees K (es.foldl (step node x) s).table
```

`AspisRRSalt49Received.lean:40`:

```lean
theorem received (node : NodeAddress) (K : Bytes → State) (x : Public)
    (h : History) (r : SRun) (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ r.events.flatMap (eventReads node x), av.2 = K av.1)
    (j : Nat) (a : Bytes) : receivedAt node x h r j a (K a) = K a
```

`AspisRRSalt49Received.lean:52`:

```lean
theorem stage_received_nodeC (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (x : Public) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ r.events.flatMap (eventReads nodeC x), av.2 = K av.1)
    (j i : Nat) :
    let l := stageLeaf D tape h m y c id root K i
    receivedAt nodeC x h r j l.address (K l.address) = l.label
```

`AspisRRSalt49Visit.lean:16`:

```lean
theorem visit_stage_received_nodeC {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (root : State) (x : Public) (r : SRun)
    (consistent : ∀ av ∈ r.events.flatMap (eventReads nodeC x), av.2 = H av.1)
    (j i : Nat) :
    let l := stageLeaf D tape v.history m y c id root H i
    receivedAt nodeC x v.history r j l.address (H l.address) = l.label
```

`AspisRRSalt49Stage.lean:16`:

```lean
theorem events_length (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (events node family id leaf K n i off).length = cellCount n
```

`AspisRRSalt49Stage.lean:28`:

```lean
theorem marker_nodeC (family : Tree) (id : CommitmentId) (leaf : Nat → Leaf)
    (K : Bytes → State) (n : Nat) :
    (completed nodeC family id leaf K n)[cellCount n]? =
      some (.treeBuilt id family n (cellCount n - 1) (value nodeC leaf K n 0))
```

`AspisRRSalt49Stage.lean:34`:

```lean
theorem completed_replay_nodeC (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    eval K (program nodeC (fun j => (leaf j).address) n 0) =
      ((completed nodeC family id leaf K n).flatMap (eventReads nodeC x),
       value nodeC leaf K n 0)
```

`AspisRRSalt49Stage.lean:42`:

```lean
theorem stage_leaf_build_valid_nodeC (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId)
    (K : Bytes → State) (x : Public) :
    let root := K (addrC D tape h m y c 0)
    let leaf := stageLeaf D tape h m y c id root K
    valid nodeC x Provenance.empty.history
      (Round50.completedSingle (famT (stageFamily y)) (leaf 0))
      id (famT (stageFamily y)) root 0 (RoundSalt47.build nodeC leaf K 0 0 0)
```

## Validation and handoff

Focused X20 compiles, source hashes, resource measurements and axiom outputs are in RR-SALT-ROUND49-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped before full step (1): the downstream consumer and terminal predicates still require transport; the marker and cache results are focused stage infrastructure. Next prove recursive indexed validity against nodeC structured execution, construct its campaign, and transport the terminal arm before attempting its satisfier. No END bound or size table is claimed. Status: target not yet established.
