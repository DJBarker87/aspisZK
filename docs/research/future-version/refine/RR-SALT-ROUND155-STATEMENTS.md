# RR-SALT round 155 statements

All declarations below are in `AspisRR.RoundSalt155`, with `autoImplicit false`
and `noncomputable section`. The imports, namespace opens and exact definitions
are in the linked source files. `State`, `Bytes`, `Program`, `Leaf`, `Built`,
`CallTrace`, `OrderedData`, `ShowPlan`, `Invocation`, `FamilyTrace`,
`historyEnd`, `indexedLeaf` and `indexedStage` retain their imported meanings.
`reads` is fixed-observer read erasure; `FamilyExact` says that a returned
family's retained tree is its executed nodeC program; `BuiltExact` is the
three-family conjunction. These predicates are discharged for the executed
attempt before the history theorems are applied.

Public-input independence: **no** for every theorem below. None of these proofs
uses independence of `OrderedData.publicInput` from earlier replies or oracle
answers. The invocation read-erasure statements allow arbitrary `x : Public`;
`history_family_not_append_replay` instantiates it at `D.publicInput m.val`.
This observation does not enlarge the campaign model or prove an adaptive-input
campaign theorem.

## tree_no_opening

[lean/refine/AspisRRSalt155OpeningReads.lean:19](../lean/refine/AspisRRSalt155OpeningReads.lean#L19).

Public-input independence used: **no**.

```lean
theorem tree_no_opening (node : NodeAddress) (tree : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (H : Bytes → State) (n i off : Nat) (l : Leaf) :
    Event.opening l ∉ (events node tree id leaf H n i off).flatMap SEvent.erase
```

## completed_no_opening

[lean/refine/AspisRRSalt155OpeningReads.lean:30](../lean/refine/AspisRRSalt155OpeningReads.lean#L30).

Public-input independence used: **no**.

```lean
theorem completed_no_opening (node : NodeAddress) (tree : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (H : Bytes → State) (n : Nat) (l : Leaf) :
    Event.opening l ∉
      (RoundSalt49.completed node tree id leaf H n).flatMap SEvent.erase
```

## no_opening_not_visible

[lean/refine/AspisRRSalt155OpeningReads.lean:39](../lean/refine/AspisRRSalt155OpeningReads.lean#L39).

Public-input independence used: **no**.

```lean
theorem no_opening_not_visible (node : NodeAddress) (v : Invocation SRun)
    (absent : ∀ l, Event.opening l ∉ v.call.privateRun.erase.events) (l : Leaf) :
    ¬ Round325.Semantics.Visible node v l := fun visible => absent l visible.1

/-- An opening is a read, even if its address is already cached. -/
theorem append_opening_reads (node : NodeAddress) (x : Public)
    (es : List SEvent) (ls : List Leaf) :
    reads node x (es ++ ls.map (fun l => .ordinary (.opening l))) =
      reads node x es ++ ls.map (fun l => (l.address,l.label))
```

## append_opening_reads

[lean/refine/AspisRRSalt155OpeningReads.lean:44](../lean/refine/AspisRRSalt155OpeningReads.lean#L44).

Public-input independence used: **no**.

```lean
theorem append_opening_reads (node : NodeAddress) (x : Public)
    (es : List SEvent) (ls : List Leaf) :
    reads node x (es ++ ls.map (fun l => .ordinary (.opening l))) =
      reads node x es ++ ls.map (fun l => (l.address,l.label))
```

## nonempty_openings_change_reads

[lean/refine/AspisRRSalt155OpeningReads.lean:62](../lean/refine/AspisRRSalt155OpeningReads.lean#L62).

Public-input independence used: **no**.

```lean
theorem nonempty_openings_change_reads (node : NodeAddress) (x : Public)
    (es : List SEvent) (ls : List Leaf) (nonempty : ls ≠ []) :
    reads node x (es ++ ls.map (fun l => .ordinary (.opening l))) ≠ reads node x es
```

## known_exclusion_of_visible

[lean/refine/AspisRRSalt155OpeningReads.lean:72](../lean/refine/AspisRRSalt155OpeningReads.lean#L72).

Public-input independence used: **no**.

```lean
theorem known_exclusion_of_visible (node : NodeAddress) (calls : List (Invocation SRun))
    (j : Nat) (v : Invocation SRun) (l : Leaf)
    (atCall : calls[j]? = some v) (visible : Round325.Semantics.Visible node v l) :
    Round325.Semantics.KnownLabel node calls l.instanceId l.label
```

## tree_log_length

[lean/refine/AspisRRSalt155Slots.lean:12](../lean/refine/AspisRRSalt155Slots.lean#L12).

Public-input independence used: **no**.

```lean
theorem tree_log_length (node : NodeAddress) (addr : Nat → Bytes) (H : Bytes → State)
    (n base : Nat) : (eval H (program node addr n base)).1.length = cellCount n
```

## opening_slot_bound

[lean/refine/AspisRRSalt155Slots.lean:21](../lean/refine/AspisRRSalt155Slots.lean#L21).

Public-input independence used: **no**.

```lean
theorem opening_slot_bound (n i : Nat) (bound : i < 2^n) :
    (openingSlots n i).1 < cellCount n
```

## opening_slot_read

[lean/refine/AspisRRSalt155Slots.lean:37](../lean/refine/AspisRRSalt155Slots.lean#L37).

Public-input independence used: **no**.

```lean
theorem opening_slot_read (node : NodeAddress) (addr : Nat → Bytes)
    (H : Bytes → State) (n base i : Nat) (bound : i < 2^n) :
    (eval H (program node addr n base)).1[(openingSlots n i).1]? =
      some (addr (2^n*base+i), H (addr (2^n*base+i)))
```

## opening_label_from_tree

[lean/refine/AspisRRSalt155Slots.lean:67](../lean/refine/AspisRRSalt155Slots.lean#L67).

Public-input independence used: **no**.

```lean
theorem opening_label_from_tree (f : Fin 3) (t : FamilyTrace) (H : Bytes → State)
    (tree : t.tree = eval H (program nodeC
      (AspisRR.RoundSalt8.famAddr f.val t.payload (fun j => t.salts[j]?.getD 0)) 18 0))
    (i : Fin 262144) :
    (opening f t i).label =
      H (AspisRR.RoundSalt8.famAddr f.val t.payload (fun j => t.salts[j]?.getD 0) i.val)
```

## retained_family_constructor

[lean/refine/AspisRRSalt155Retained.lean:26](../lean/refine/AspisRRSalt155Retained.lean#L26).

Public-input independence used: **no**.

```lean
theorem retained_family_constructor (derive : Program Bytes State (List State))
    (pay : Nat → Bytes)
    (build : (Nat → Bytes) → List State → Program Bytes State State) (H : Bytes → State) :
    let t := (eval H (retainedFamilyBody derive pay build)).2
    t.tree = eval H (build t.payload t.salts)
```

## family_body_equation

[lean/refine/AspisRRSalt155Retained.lean:33](../lean/refine/AspisRRSalt155Retained.lean#L33).

Public-input independence used: **no**.

```lean
theorem family_body_equation (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (pay : Nat → Bytes) :
    family P m s k f pay = retainedFamilyBody (readList (famInputs P m s k f)) pay
      (fun p salts => program nodeC (famAddr f.val p (fun j => salts[j]?.getD 0)) 18 0)
```

## executed_family_exact

[lean/refine/AspisRRSalt155Retained.lean:40](../lean/refine/AspisRRSalt155Retained.lean#L40).

Public-input independence used: **no**.

```lean
theorem executed_family_exact (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State) :
    FamilyExact f H (eval H (family P m s k f pay)).2
```

## attempt_constructor_exact

[lean/refine/AspisRRSalt155Retained.lean:52](../lean/refine/AspisRRSalt155Retained.lean#L52).

Public-input independence used: **no**.

```lean
theorem attempt_constructor_exact (early : Option Bool) (accept : List State → Option Bool)
    (pay : Nat → List State → Nat → Bytes)
    (transcript : State → State → Program State State Unit)
    (fam : Fin 3 → (Nat → Bytes) → Program Bytes State FamilyTrace)
    (H : Bytes → State) (exactFamily : ∀ f p, FamilyExact f H (eval H (fam f p)).2)
    (b : Built)
    (completed : (eval H (attemptCore early accept pay transcript fam)).2.built = some b) :
    BuiltExact H b
```

## attempt_body_equation

[lean/refine/AspisRRSalt155Retained.lean:70](../lean/refine/AspisRRSalt155Retained.lean#L70).

Public-input independence used: **no**.

```lean
theorem attempt_body_equation {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) :
    attempt D m s k = attemptCore (D.early (D.privateInput m k))
      (D.accept (D.privateInput m k)) (D.pay m k (D.privateInput m k))
      (D.transcript m k (D.privateInput m k)) (family D.P m s k)
```

## completed_attempt_exact

[lean/refine/AspisRRSalt155Retained.lean:78](../lean/refine/AspisRRSalt155Retained.lean#L78).

Public-input independence used: **no**.

```lean
theorem completed_attempt_exact {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State) (b : Built)
    (completed : (eval H (attempt D m s k)).2.built = some b) : BuiltExact H b
```

## family_at_exact

[lean/refine/AspisRRSalt155Retained.lean:86](../lean/refine/AspisRRSalt155Retained.lean#L86).

Public-input independence used: **no**.

```lean
theorem family_at_exact (H : Bytes → State) (b : Built) (exactBuilt : BuiltExact H b)
    (f : Fin 3) : FamilyExact f H (familyAt b f)
```

## history_opening_label

[lean/refine/AspisRRSalt155Retained.lean:93](../lean/refine/AspisRRSalt155Retained.lean#L93).

Public-input independence used: **no**.

```lean
theorem history_opening_label {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built) (f : Fin 3) (i : Fin 262144)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    (opening f (familyAt b f) i).label = (indexedLeaf m.val k.val f H b i.val).label
```

## opening_slot_indexed

[lean/refine/AspisRRSalt155Indexed.lean:18](../lean/refine/AspisRRSalt155Indexed.lean#L18).

Public-input independence used: **no**.

```lean
theorem opening_slot_indexed (node : NodeAddress) (leaf : Nat → Leaf)
    (H : Bytes → State) (n base off i : Nat) (bound : i < 2^n) :
    (off + (openingSlots n i).1,leaf (2^n*base+i)) ∈
      (RoundSalt47.build node leaf H n base off).leaves
```

## history_indexed_opening

[lean/refine/AspisRRSalt155Indexed.lean:44](../lean/refine/AspisRRSalt155Indexed.lean#L44).

Public-input independence used: **no**.

```lean
theorem history_indexed_opening {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built) (f : Fin 3) (i : Fin 262144)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    let l := indexedLeaf m.val k.val f H b i.val
    ((openingSlots 18 i.val).1,l) ∈ (indexedStage m.val k.val f H b).leaves ∧
    (opening f (familyAt b f) i).leafInput = l.address ∧
    (opening f (familyAt b f) i).label = l.label ∧
    l.instanceId = ⟨8*m.val+k.val,f⟩ ∧ l.position = i.val
```

## tree_observer_reads

[lean/refine/AspisRRSalt155Indexed.lean:61](../lean/refine/AspisRRSalt155Indexed.lean#L61).

Public-input independence used: **no**.

```lean
theorem tree_observer_reads (node : NodeAddress) (x : Public) (tree : Tree)
    (id : AspisRR.Repaired.CommitmentId) (leaf : Nat → Leaf) (H : Bytes → State)
    (n base off : Nat) :
    reads node x (events node tree id leaf H n base off) =
      (eval H (program node (fun j => (leaf j).address) n base)).1
```

## singleton_opening_not_replay

[lean/refine/AspisRRSalt155Indexed.lean:82](../lean/refine/AspisRRSalt155Indexed.lean#L82).

Public-input independence used: **no**.

```lean
theorem singleton_opening_not_replay (node : NodeAddress) (x : Public) (tree : Tree)
    (id : AspisRR.Repaired.CommitmentId) (leaf : Nat → Leaf) (H : Bytes → State)
    (n base off : Nat) (l : Leaf) :
    reads node x (events node tree id leaf H n base off ++ [.ordinary (.opening l)]) ≠
      (eval H (program node (fun j => (leaf j).address) n base)).1
```

## history_family_not_append_replay

[lean/refine/AspisRRSalt155Indexed.lean:93](../lean/refine/AspisRRSalt155Indexed.lean#L93).

Public-input independence used: **no**.

```lean
theorem history_family_not_append_replay {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built) (f : Fin 3) (i : Fin 262144)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    reads nodeC (D.publicInput m.val)
      (events nodeC (famT f.val) ⟨8*m.val+k.val,f⟩ (indexedLeaf m.val k.val f H b)
        H 18 0 0 ++ [.ordinary (.opening (indexedLeaf m.val k.val f H b i.val))]) ≠
      (familyAt b f).tree.1
```

## Scope and premises

`history_opening_label` and `history_indexed_opening` select an attempt in
`historyEnd`'s returned history and its completed `Built`. Their only
propositional inputs are that entered membership and the returned completion
identity. They do not assume publication factorisation, seed injectivity,
visibility, a terminal consumer, a probability law or restrictions on the
adversary. `post` and the decoder remain arbitrary.

`history_family_not_append_replay` uses the same selections. It refutes the
specific append-opening construction's exact read replay on that returned
family. It is not a theorem that every conceivable semantic instrumentation is
impossible, nor a counterexample to the desired final R1 theorem.

The generic `opening_label_from_tree`, `attempt_constructor_exact` and
`family_at_exact` accept structural execution equalities; the concrete
`executed_family_exact`, `completed_attempt_exact` and actual-history theorems
discharge them. `no_opening_not_visible` and `known_exclusion_of_visible` are
generic predicate facts. No arbitrary `calls` parameter from them is used as
the actual corrected invocation history.

No new theorem proves `KnownLabel` exclusion implies `openingData` for the
corrected invocation, an `OrderedTerminalConsumer` instance, `RR_end_R3`, or a
source refinement.
