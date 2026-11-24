# RR-SALT round 102: saved-coordinate inventory at nodeC

Proved: each saved leaf has a single derivation coordinate matching its stage tree, instance identifier and position, with a populated sampler entry. The same coordinate identifies its address and value in the full campaign log. This instantiates FreshSaltInventory and the duplicate-event bound on the installed nodeC END trace, conditional on distinct attempt seeds. These are model theorems. Stored-arm routing, the joint satisfier, installed-table score equality, remaining terminal mass bounds, RR_end_R3 and the END size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt102Coordinate.lean:20`, model theorem:

```lean
theorem saved_stage_salt_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      l.instanceId = ⟨8 * m + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧
      m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ (eval K (sampleR D.P D.acc tape m 0)).1
```

The observation hypotheses select an actual visit and saved leaf. The same bounded sampler coordinate supplies the instance and position, salt, populated table and sampler log.

`AspisRRSalt102Tree.lean:16`, model theorem:

```lean
theorem events_commit_tree (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height i off : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ events node family id leaf K height i off) :
    t = family
```

A generated subtree commit carries its stage tree. This is a general model helper.

`AspisRRSalt102Shift.lean:17`, model theorem:

```lean
theorem shifted_commit_tree (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.commit t l v p c o)) : t = family
```

The same tree identity holds after stage-event index shifting. This is a general model helper.

`AspisRRSalt102Full.lean:23`, model theorem:

```lean
theorem saved_full_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      l.instanceId = ⟨8 * m + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧
      t = famT (j.val % 3) ∧
      m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ (eval K (sampleR D.P D.acc tape m 0)).1
```

The selected visit and saved leaf have a single bounded coordinate for the instance, tree, position, sampler value, populated table and sampler log.

`AspisRRSalt102Inventory.lean:25`, model theorem:

```lean
theorem fresh_inventory {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (distinct : Function.Injective seeds) (C : CampN n) (dec : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory (genI nodeC D (tapeOf seeds) C dec)
      (Fintype.card (DerivIndex n)) (derivAddress D seeds) derivCoord
```

The coordinate map is fixed before oracle execution. Distinct seeds give distinct derivation addresses; every actual campaign save maps to its own logical coordinate and a read of that address in the full log.

`AspisRRSalt102Duplicate.lean:17`, model theorem:

```lean
theorem duplicate_target {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (distinct : Function.Injective seeds) (C : CampN n) (dec : LiteralByteProtocol.Decoder) :
    Round154.DuplicateTarget (genI nodeC D (tapeOf seeds) C dec)
      (Round160.duplicateEps (Fintype.card (DerivIndex n)))
```

Round 160 gives the duplicate-event mass bound on the installed nodeC trace, with the inventory census as its N.

`derivCoord` is defined in AspisRRSalt102Inventory.lean:19 from the call, attempt/family and leaf index. The helper `attempt_arith` in AspisRRSalt102Full.lean:18 uses only the stated arithmetic inequalities.

The visit, stage-event and save hypotheses select actual observations; the parameters are otherwise arbitrary. The `distinct` hypothesis in `fresh_inventory` and `duplicate_target` is seed injectivity, not a restriction on adversarial submissions or queries. It is not derived for sampled seeds. An eventual averaged END estimate must charge its complement as the attempt-seed birthday term, bounded by `4*n*(8*n-1)/(2^256-1)` as in round 2. The duplicate bound here is `choose N 2 / 256^32`, where `N = Fintype.card (DerivIndex n)`; it is conditional on distinct seeds. No cryptographic contract or external axiom is assumed.

## Ten-item status

1–3. Done at model whole-visit consumer level in round 94.
4. Partial: installed events, replay and visit consumer; downstream attachment remains.
5. Done at public replay level in round 74.
6. FreshSaltInventory and duplicate target established on the installed nodeC trace for distinct seeds. The sampled-seed collision charge and installed-table score equality remain.
7. Open: joint terminal satisfier.
8. Partial: nodeC terminal hidden-label inclusion from round 95; stored-arm routing and terminal mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND102-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at stored-arm routing: the supplied stored bytes must be connected to an issued input without constraining the adversary. Next establish that transport and the joint satisfier on one real-shaped run, then finish the remaining mass bounds and score equality. No source refinement, numerical table or final probability theorem is claimed. Status: target not yet established.
