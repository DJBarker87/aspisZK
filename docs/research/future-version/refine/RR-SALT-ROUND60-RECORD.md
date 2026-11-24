# RR-SALT round 60: computed stage root, partial

Proved: stage value is independent of the advertised root metadata; installing its computed root yields a nodeC stage satisfying the whole-tree consumer when the starting cache agrees, including for a stage constructed at an arbitrary campaign visit. Open: genR3I and proof that its actual stages have this construction, campaign replay and the terminal predicates. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: campaign visit caches agree; actual indexed campaign label consistency remains open.
2. Partial: all-height stage validity; actual campaign instance open.
3. Partial: the self-rooted stage consumer holds at any campaign visit; its connection to the campaign's own stages remains open.
4. Open: genR3I at nodeC.
5. Partial: stage replay; campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Statements and scope

`AspisRRSalt60Stage.lean:16`:

```lean
theorem stage_value_root_independent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (r s : State)
    (K : Bytes → State) (n i : Nat) :
    value nodeC (stageLeaf D tape h m y c id r K) K n i =
      value nodeC (stageLeaf D tape h m y c id s K) K n i
```

`AspisRRSalt60Stage.lean:27`:

```lean
theorem computed_root_stage (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (seed : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let root := value nodeC (stageLeaf D tape h m y c id seed K) K n 0
    RoundSalt55.WellFormedTree nodeC x start (stageRun D tape h m y c id root K n)
```

`AspisRRSalt60Stage.lean:37`:

```lean
theorem visit_computed_root_stage {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run K (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (seed : State) (n : Nat) (x : Public) :
    let root := value nodeC (stageLeaf D tape v.history m y c id seed K) K n 0
    RoundSalt55.WellFormedTree nodeC x v.history
      (stageRun D tape v.history m y c id root K n)
```

The first result uses no hypotheses beyond its universally quantified inputs. The second takes cache agreement, the structural precondition of the stage consumer, and selects the computed root. The third discharges that cache precondition for a generic campaign visit using membership `hv`; the sampler, code, adversary and decoder remain arbitrary. This constructs a stage at the visit; it does not assert that the campaign actually executed that stage or installed that root. No hypothesis restricts adversarial submissions or queries.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND60-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in step (1), before constructing genR3I. Next construct its nodeC stage chain and establish its actual root installation and replay, then link the consumer at each visit. The terminal arm of step (2), installed-table score equality, campaign inventory, joint satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
