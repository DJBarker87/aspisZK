# Round 67 theorem statements and limits

The requested all-opening coverage deliverable is incomplete. Obligation 5 is OPEN.
This file records model event mathematics and local diagnostics, not source refinement,
Rust conformance, an accepted-forgery construction, or a composed security result.
Client pin: aee17fea8c4c1a015fe04de70cef1a283be2519e.

The authorized event is implemented using actual structured commits in the honest
invocation list, the same notion of historical save as Round58.HistoricalSave.
It compares (instanceId, Tree, position), exactly as requested. No root coordinate
is added. Ordinary observer `.save` events are not silently assigned a structured
Tree or an owning commit: Round58.information_association retains Unassociated.
Extending the event to these events would need an explicit definition/justification;
it must not be treated as a salt-draw coincidence without causal sampler evidence.

The diagnostic observes that the existing ordinary save/opening language is still
permitted by HonestCodeWellFormed2. Its statement has no provider/joint-law,
terminal acceptance, 18-level alignment, or actual-game reachability premise.
Accordingly it refutes ONLY the local identification/Available promotion under
the listed local facts. It does not refute the full accepted-experiment obligation 5.
The ordinary-only code theorem is universally quantified over all histories and
oracles, but is not asserted to instantiate the pinned client or the full game.
No conclusion-shaped hypothesis, observer change, new honesty contract or model
edit was introduced to fill the gap. The requested proof has not been supplied.

Before: Round65 provides visible same-instance labels; Round66 records Available
as unresolved. After: a sixth charged event is defined and its conservative union
inclusion is proved, but Available remains unresolved in the full accepted context.
`saved_coordinates` proves exactly the consequence of nonduplication for TWO
structured saves. It does not establish that a visible leaf has a structured save,
or that coordinate equality identifies root, tag, payload, salt and label fields.

All seven theorems below are model theorems/local diagnostics. Every explicit
hypothesis is printed below. For widens the hypothesis is the previous charged
union (to prove event widening). For saved_coordinates the premises are precisely
off the authorized event and two actual saves with equal address; this is only a
definition consequence, not a coverage theorem. All other arguments are arbitrary
data; their diagnostics have no assumed propositions. No sampler law is used.

## Full statements

### widens — AspisRR67DuplicateHonestLeaf.lean:34

```lean
theorem widens (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z : Round56.Observation) :
    (Round56.Reuse D z ∨ Round56.Outside D z ∨ Round64.MissingLabelSHA2 D z ∨
      Round56.Collision iv Q z) →
    (Round56.Reuse D z ∨ Round56.Outside D z ∨ Round64.MissingLabelSHA2 D z ∨
      Round56.Collision iv Q z ∨ DuplicateHonestLeaf z)
```

### duplicate_satisfier — AspisRR67DuplicateHonestLeaf.lean:46

```lean
theorem duplicate_satisfier (o : Outcome) (x : Public) (l : Leaf) :
    let m := { l with position := l.position + 1 }
    DuplicateHonestLeaf (Round56.testObservation o [] []
      [Round56.hidden x l,Round56.hidden x m])
```

### duplicate_violator — AspisRR67DuplicateHonestLeaf.lean:61

```lean
theorem duplicate_violator (o : Outcome) (x : Public) (l : Leaf) :
    ¬ DuplicateHonestLeaf
      (Round56.testObservation o [] [] [Round56.hidden x l])
```

### saved_coordinates — AspisRR67DuplicateHonestLeaf.lean:77

```lean
theorem saved_coordinates (z : Round56.Observation) (t u : Tree) (l m : Leaf)
    (off : ¬ DuplicateHonestLeaf z) (a : HonestSave z.2.2.2 t l)
    (b : HonestSave z.2.2.2 u m) (eq : l.address = m.address) :
    coordinate t l = coordinate u m
```

### observer_visible — AspisRR67DuplicateHonestLeaf.lean:92

```lean
theorem observer_visible (x : Public) (l : Leaf) : Round56.Visible (observer x l) l
```

### observer_code_wellformed — AspisRR67DuplicateHonestLeaf.lean:106

```lean
theorem observer_code_wellformed (l : Leaf) :
    Round54.HonestCodeWellFormed2 (observerCode l)
```

### visible_not_owner_off_events — AspisRR67DuplicateHonestLeaf.lean:141

```lean
theorem visible_not_owner_off_events (o : Outcome) (x : Public) (iv : State)
    (base : Leaf) :
    ∃ l : Leaf,
      let m := { l with position := l.position + 1 }
      let z := Round56.testObservation o [(l.address,l.label)] [.simulator]
        [Round56.hidden x l,observer x m]
      HonestSave z.2.2.2 .C1 l ∧
      Round56.Visible (observer x m) m ∧
      m.instanceId = l.instanceId ∧ m.root = l.root ∧
      m.address = l.address ∧ m.label = l.label ∧ m ≠ l ∧
      ¬ DuplicateHonestLeaf z ∧ ¬ Round56.Collision iv 1 z ∧
      ¬ Round56.Available z.2.2.2 z.2.2.2.length l.instanceId l.root
        l.position l.address l.label
```


## Validation

RR-LEAN-ROUND67-COMPILES.json retains all three capped X20 attempts, including
failed elaborations. Attempts 1/2 exited 1; they are superseded by source changes
(namespace resolution, a reserved local identifier, explicit observation reduction
and a let-bound RootsBuilt call). They are not memory failures and never received
proof-completion credit. Attempt 3, rr-r67-duplicate-3, compiled the single new
module at revision 2a61240b69161ceca87e084548295f8dbb62c8c3, exit 0, 2.00 s wall,
4,445,704 KiB peak RSS, 0 swaps. Source SHA256:
5aa25da7f7c03fbed33402b9fdda83a3d19e5545eb3cafc68eec79440340a82b.
The exact commands, X20 LEAN_PATH, source hashes/revisions, admission, limits and
all stdout/axioms are retained in that JSON. MemoryHigh 6 GiB, MemoryMax 8 GiB,
MemorySwapMax 0; HOLD was checked before each launch; one lane scope at a time.
The final seven #print axioms outputs each show only
[propext, Classical.choice, Quot.sound]. No external emission axioms appear.
No frozen manifest, package replay, bridge falsely claiming coverage, Rust,
Aeneas, SBF or emission replay was run. Existing dependencies were reused by
reference on the X20 path. The pinned emission was not used.

## Pending sampler item, obligation 12

Named pending premise **HW_SPEC_K2_E1pp_AdaptiveSaltMinEntropy**: for each new
honest leaf salt draw at client aee17fea8c4, conditional on every positive-mass
preceding adaptive history (including earlier salts/addresses and retries), every
fixed salt has probability at most 2^(-h_salt). The draw-to-structured-save mapping
must also be proved, distinguishing a new draw from a repeated save of the same
sample. The source attachment must cite HW-SPEC.md:12–15 (K2's canonical eight-M31-limb
rejection sampler) and :163–185 (E1'' derived-address nonce keys, independent
192-bit seeds and independence from witness/private entropy). Those are DIFFERENT
samplers; neither text alone proves the conditional law of the actual leaf salts.
Their mapping to the client's leaf-salt derivation must be proved. This is a pending
named source/target premise, not a Lean axiom or an established client fact. Neither marginal min-entropy nor a duplicate-output
birthday heuristic proves this conditional premise.

The mass of DuplicateHonestLeaf must be attached on the SAME experiment, with
actual eligible distinct-draw pair counts, conditioning and an address-equality
to salt-equality argument. If at most N eligible fresh draws and that conditional
premise are established, the intended pair-union term is C(N,2)*2^(-h_salt).
No N, h_salt, independence or numerical bound is claimed here. Repeated saves,
ordinary observer saves and their causal association cannot be charged as fresh
salt coincidences by renaming them. No 2^-256 charge is used.

Remaining blocker: derive the visible-leaf/owning-save association, including its
exact root, from the unchanged full accepted premises; or provide a genuine
counterexample under those premises. The new local diagnostic is not that full
counterexample. Next deliverable remains obligation 5, without adding the desired
association as a hypothesis. Obligation 4 remains DONE (Round64, lead accepted).
Out of scope: obligations 6–13 (apart from recording the required new mass item),
joins (2)/(3), the endpoint, and Rust conformance.
Status: target not yet established.
