Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`.
Terminal-arm target: not proved. All theorems below are model results.
The two OPEN target definitions have no proof and are not hypotheses of any theorem.

## AspisRR179Interleave.lean

### extends_reads

AspisRR179Interleave.lean:15

```lean
theorem extends_reads {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (installed current : Table I A) (tr : List (I × A))
    (extension : Round178.Extends installed current) (valid : Round172.ReadLog current tr) :
    Round178.Extends installed (Round167.cacheWrites tr current)
```

### extends_partial

AspisRR179Interleave.lean:31

```lean
theorem extends_partial {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (installed current : Table I A) (tr : List (I × A))
    (extension : Round178.Extends installed current) (fresh : PartialFresh installed current tr) :
    Round178.Extends installed (Round167.cacheWrites tr current)
```

### tree_at_cache

AspisRR179Interleave.lean:45

```lean
theorem tree_at_cache (a : Nat → Bytes) (tree : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (score : View Bytes State State → ℚ) :
    lazyMean (program a tree) current (fun v =>
      if PartialFresh installed current v.1 then score v else 0) =
    mean (fun s : PartialTree.Samples a installed tree =>
      let v
```

### interleaved_tree_product

AspisRR179Interleave.lean:60

```lean
theorem interleaved_tree_product {X O : Type}
    (a b : Nat → Bytes) (left right : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (middle : State → Program Bytes State X)
    (post : State → X → State → Program Bytes State O)
    (score : View Bytes State State → View Bytes State X →
      View Bytes State State → View Bytes State O → ℚ) :
    lazyMean (program a left) current (fun l =>
      if PartialFresh installed current l.1 then
        let u
```

### prefix_interleaved_tree_product

AspisRR179Interleave.lean:106

```lean
theorem prefix_interleaved_tree_product {Y X O : Type}
    (pre : Program Bytes State Y)
    (a b : Y → Nat → Bytes) (left right : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (middle : Y → State → Program Bytes State X)
    (post : Y → State → X → State → Program Bytes State O)
    (score : View Bytes State Y → View Bytes State State → View Bytes State X →
      View Bytes State State → View Bytes State O → ℚ) :
    lazyMean pre current (fun p =>
      let c
```

## AspisRR179Cached.lean

### cached_program_eval

AspisRR179Cached.lean:26

```lean
theorem cached_program_eval {O : Type} (p : Program Bytes State O)
    (installed : Table Bytes State) (H : Bytes → State) :
    (eval H (cachedProgram installed p)).2 = eval (complete installed H) p
```

### cached_program_law_at

AspisRR179Cached.lean:38

```lean
theorem cached_program_law_at {O : Type} (p : Program Bytes State O)
    (installed current remainder : Table Bytes State)
    (extension : Round178.Extends installed current)
    (same : ∀ input, installed input = none → current input = remainder input)
    (score : View Bytes State O → ℚ) :
    lazyMean p current score =
      lazyMean (cachedProgram installed p) remainder (fun r => score r.2)
```

### cached_program_law

AspisRR179Cached.lean:75

```lean
theorem cached_program_law {O : Type} (p : Program Bytes State O)
    (installed : Table Bytes State) (score : View Bytes State O → ℚ) :
    lazyMean p installed score =
      lazyMean (cachedProgram installed p) emptyTable (fun r => score r.2)
```

### cached_eval_transport

AspisRR179Cached.lean:84

```lean
theorem cached_eval_transport {O P : Type}
    (p : Program Bytes State O) (q : Program Bytes State P)
    (installed : Table Bytes State)
    (score : View Bytes State O → ℚ) (test : View Bytes State P → ℚ)
    (same : ∀ H, score (eval (complete installed H) p) =
      test (eval (complete installed H) q)) :
    lazyMean p installed score = lazyMean q installed test
```

## AspisRR179Phases.lean

### indexed_value_eq

AspisRR179Phases.lean:18

```lean
theorem indexed_value_eq (tape : Nat → State) (b : Leaf) (H : Bytes → State) (n i : Nat) :
    Round168.Fixed.indexedValue tape b H n i =
      Round163Core.indexedValue (Round168.Fixed.saltAt tape H b) b H n i
```

### openings_eval

AspisRR179Phases.lean:27

```lean
theorem openings_eval (a : Nat → Bytes) (H : Bytes → State) :
    eval H (openings a) = ([(a 0,H (a 0)),(a 1,H (a 1))],())
```

### phase_chain_eval

AspisRR179Phases.lean:53

```lean
theorem phase_chain_eval {P O : Type}
    (sample0 : Program Bytes State P) (tree0 : Program Bytes State State)
    (semantic0 : State → Program Bytes State Unit) (opening0 : Program Bytes State Unit)
    (sample1 : Program Bytes State P) (tree1 : Program Bytes State State)
    (semantic1 : State → Program Bytes State Unit) (opening1 : Program Bytes State Unit)
    (post : State → State → Program Bytes State O) (H : Bytes → State) :
    eval H (phaseChain sample0 tree0 semantic0 opening0 sample1 tree1 semantic1 opening1 post) =
      joinPhases (eval H sample0).1 (eval H sample1).1
        (fun r => (eval H (semantic0 r)).1) (fun r => (eval H (semantic1 r)).1)
        (eval H opening0).1 (eval H opening1).1 (fun l r => eval H (post l r))
        (eval H tree0) (eval H tree1)
```

### staged_tree_eval

AspisRR179Phases.lean:80

```lean
theorem staged_tree_eval (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (a : Fin 2) :
    let K
```

### pair_replies

AspisRR179Phases.lean:95

```lean
theorem pair_replies (tape : Nat → State) (H : Bytes → State) :
    (Round168.Fixed.firstTrack tape H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0)) ∧
    (Round168.Fixed.secondTrack tape H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0))
```

### phase_program_eval

AspisRR179Phases.lean:106

```lean
theorem phase_program_eval {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    let tape
```

### phase_view_join

AspisRR179Phases.lean:123

```lean
theorem phase_view_join {O : Type} (v : View Bytes State O)
    (before s0 s1 l0 l1 o0 o1 : List (Bytes × State))
    (sem0 sem1 : State → List (Bytes × State)) (post : State → State → View Bytes State O)
    (left right : State)
    (law : v = (before ++ (post left right).1,(post left right).2))
    (phases : before = s0 ++ (l0 ++ sem0 left ++ o0) ++
      s1 ++ (l1 ++ sem1 right ++ o1)) :
    v = joinPhases s0 s1 sem0 sem1 o0 o1 post (l0,left) (l1,right)
```

### two_call_public_eval

AspisRR179Phases.lean:134

```lean
theorem two_call_public_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    eval H (Round174.twoCallProgram tape post) =
      let z
```

### actual_pair_phased_eval

AspisRR179Phases.lean:146

```lean
theorem actual_pair_phased_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    eval H (Round174.twoCallProgram tape post) =
      joinPhases (Round168.Fixed.sampleLog tape H 0) (Round168.Fixed.sampleLog tape H 1)
        (Round173.semanticLog H Round155.fixedPublic) (Round173.semanticLog H Round155.fixedPublic)
        [(Round168.Fixed.indexedAddress tape (Round156.base 0) H 0,
            H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 0)),
          (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1,
            H (Round168.Fixed.indexedAddress tape (Round156.base 0) H 1))]
        [(Round168.Fixed.indexedAddress tape (Round156.base 1) H 0,
            H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 0)),
          (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1,
            H (Round168.Fixed.indexedAddress tape (Round156.base 1) H 1))]
        (fun l r => eval H (post (some (Round155.proofInput Round155.fixedPublic l))
          (some (Round155.proofInput Round155.fixedPublic r))))
        (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 0))
          (Round156.base 0) H 18 0,Round168.Fixed.indexedValue tape (Round156.base 0) H 18 0)
        (Round163Core.indexedLog (Round168.Fixed.saltAt tape H (Round156.base 1))
          (Round156.base 1) H 18 0,Round168.Fixed.indexedValue tape (Round156.base 1) H 18 0)
```

### staged_openings_eval

AspisRR179Phases.lean:168

```lean
theorem staged_openings_eval (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) (a : Fin 2) :
    let K
```

### staged_phase_eval

AspisRR179Phases.lean:183

```lean
theorem staged_phase_eval {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    let K
```

### staged_phase_law

AspisRR179Phases.lean:203

```lean
theorem staged_phase_law {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)
      (Round174.stagedTable coins salt labels) score =
    lazyMean (phaseProgram coins salt post) (Round174.stagedTable coins salt labels) score
```

## AspisRR179Product.lean

### staged_interleaved_product

AspisRR179Product.lean:79

```lean
theorem staged_interleaved_product {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State Public → View Bytes State State → View Bytes State Unit →
      View Bytes State State → View Bytes State O → ℚ) :
    chronologicalMean coins salt labels post score = productMean coins salt labels post score
```

## AspisRR179Obstacle.lean

### clean_suffix_score_nonnegative

AspisRR179Obstacle.lean:64

```lean
theorem clean_suffix_score_nonnegative {O : Type}
    (labels : Fin Round174.B → State) (iv : State) (Q : Nat)
    (v : View Bytes State (View Bytes State O)) : 0 ≤ cleanSuffixScore labels iv Q v
```

### OPEN target CleanPhaseJoin

```lean
def CleanPhaseJoin (O : Type) (iv : State) (Q : Nat) : Prop :=
  ∀ (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State), Function.Injective salt →
    ∀ (post : Reply → Reply → Program Bytes State O),
    (∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) →
    lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
      (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q) =
    chronologicalMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z))
```

### OPEN target InterleavedKernelTarget

```lean
def InterleavedKernelTarget (O : Type) (iv : State) (W Q : Nat) : Prop :=
  ∀ (post : Reply → Reply → Program Bytes State O),
    (∀ coins H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) →
    (∀ coins H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) →
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then
          mean (fun labels : Fin Round174.B → State =>
            lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
              (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q))
        else 0)) ≤ threeTerm W Q
```
