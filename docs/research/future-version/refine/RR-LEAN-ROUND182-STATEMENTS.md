# Round 182 theorem statements

All declarations are mathematical or operational model theorems. They do not refine the real program. Every binder is included below. The original interleaved campaign join remains open; see RR-LEAN-ROUND182-RECORD.md.

## `root_mean`

Separates an internal root from its two child sample carriers without reducing a concrete tree.

Location: `lean/refine/AspisRR182Joint.lean:29`.

```lean
theorem root_mean (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (score : PartialTree.Samples a t (.node l r) → ℚ) :
    mean score = mean (fun root : State => mean (fun c : Children a t l r =>
      score (packRoot a t l r c root)))
```

## `arbitrary_trees_public_cache_law`

Erases both arbitrary sampled tree caches and the staged table from the canonical public program; it does not rewrite the interleaved product.

Location: `lean/refine/AspisRR182Joint.lean:38`.

```lean
theorem arbitrary_trees_public_cache_law (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (roots : Fin 2 → State) (tree0 tree1 : Round176.HashTree)
    (left : PartialTree.Samples (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) tree0)
    (right : PartialTree.Samples (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) tree1)
    (score : View Bytes State Unit → ℚ) :
    lazyMean (publicProgram roots)
      (Round167.cacheWrites
        (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) tree0 left ++
          PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) tree1 right)
        (Round174.stagedTable coins salt labels)) score =
      lazyMean (publicProgram roots) emptyTable score
```

## `root_pack`

Identifies the reconstructed sample root with the separated root coordinate.

Location: `lean/refine/AspisRR182Joint.lean:59`.

```lean
theorem root_pack (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (c : Children a t l r) (root : State) :
    PartialTree.root a t (.node l r) (packRoot a t l r c root) = root
```

## `joint_tree_public_factorization`

Factors the joint two-root/public-view law outside every private mean at the stated boundary; the original product-to-boundary join is open.

Location: `lean/refine/AspisRR182Joint.lean:66`.

```lean
theorem joint_tree_public_factorization {V : Type} [Fintype V] [Nonempty V]
    (coins : V → Fin Round168.coinCount) (salt : V → Fin Round168.Fixed.N → State)
    (labels : V → Fin Round174.B → State) (l0 r0 l1 r1 : Round176.HashTree)
    (score : (v : V) →
      PartialTree.Samples (fixedLeaf (salt v) 0) (Round174.stagedTable (coins v) (salt v) (labels v)) (.node l0 r0) →
      PartialTree.Samples (fixedLeaf (salt v) 1) (Round174.stagedTable (coins v) (salt v) (labels v)) (.node l1 r1) →
      View Bytes State Unit → ℚ) :
    mean (fun v : V =>
      let t
```

## `public_reads_bind`

Preserves the honest public-read grammar under program sequencing.

Location: `lean/refine/AspisRR182PublicLaw.lean:18`.

```lean
theorem public_reads_bind {X Y : Type} (visible : Bytes → Prop)
    (p : Program Bytes State X) (next : X → Program Bytes State Y)
    (hp : PublicReads visible p) (hn : ∀ x, PublicReads visible (next x)) :
    PublicReads visible (bind p next)
```

## `public_reads_law`

Gives complete-view law equality when two tables agree on the honest public-read domain.

Location: `lean/refine/AspisRR182PublicLaw.lean:27`.

```lean
theorem public_reads_law {O : Type} (visible : Bytes → Prop)
    (p : Program Bytes State O) (hp : PublicReads visible p)
    (t u : Table Bytes State) (agree : ∀ input, visible input → t input = u input)
    (score : View Bytes State O → ℚ) : lazyMean p t score = lazyMean p u score
```

## `public_cache_law`

Removes classified private writes from an honest public phase starting without public cells.

Location: `lean/refine/AspisRR182PublicLaw.lean:49`.

```lean
theorem public_cache_law {O : Type} (visible : Bytes → Prop)
    (p : Program Bytes State O) (hp : PublicReads visible p)
    (t : Table Bytes State) (empty : ∀ input, visible input → t input = none)
    (entries : List (Bytes × State))
    (hidden : ∀ entry ∈ entries, ¬ visible entry.1)
    (score : View Bytes State O → ℚ) :
    lazyMean p (Round167.cacheWrites entries t) score = lazyMean p emptyTable score
```

## `joint_public_factorization`

Commutes independent finite means with the honest public phase while retaining every coupled score.

Location: `lean/refine/AspisRR182PublicLaw.lean:65`.

```lean
theorem joint_public_factorization {Private Roots O : Type}
    [Fintype Private] [Nonempty Private] [Fintype Roots] [Nonempty Roots]
    (visible : Bytes → Prop) (p : Roots → Program Bytes State O)
    (hp : ∀ roots, PublicReads visible (p roots))
    (t : Private → Table Bytes State)
    (empty : ∀ v input, visible input → t v input = none)
    (entries : Private → Roots → List (Bytes × State))
    (hidden : ∀ v roots entry, entry ∈ entries v roots → ¬ visible entry.1)
    (score : Private → Roots → View Bytes State O → ℚ) :
    mean (fun v : Private => mean (fun roots : Roots =>
      lazyMean (p roots) (Round167.cacheWrites (entries v roots) (t v)) (score v roots))) =
    mean (fun roots : Roots => lazyMean (p roots) emptyTable
      (fun r => mean (fun v : Private => score v roots r)))
```

## `private_not_public`

Separates leaf, node and private tagged frames from the public frame domain.

Location: `lean/refine/AspisRR182PublicPhase.lean:21`.

```lean
theorem private_not_public (input : Bytes) (h : PrivateAddress input) : ¬ PublicAddress input
```

## `build_public_reads`

Proves the public-read grammar for the fixed semantic construction through row 71.

Location: `lean/refine/AspisRR182PublicPhase.lean:36`.

```lean
theorem build_public_reads (root : State) (n : Nat) (bound : n ≤ 71) :
    PublicReads PublicAddress (Round77.buildProgram Round155.fixedPublic root Round87.payload n)
```

## `semantic_public_reads`

Proves the public-read grammar for each concrete semantic phase including the challenge.

Location: `lean/refine/AspisRR182PublicPhase.lean:50`.

```lean
theorem semantic_public_reads (root : State) :
    PublicReads PublicAddress (Round173.semanticPhase Round155.fixedPublic root)
```

## `public_program_reads`

Proves the public-read grammar for the canonical two-root public reference prefix.

Location: `lean/refine/AspisRR182PublicPhase.lean:63`.

```lean
theorem public_program_reads (roots : Fin 2 → State) : PublicReads PublicAddress (publicProgram roots)
```

## `public_program_eval`

Identifies the canonical public prefix with the exact publicEntries log.

Location: `lean/refine/AspisRR182PublicPhase.lean:69`.

```lean
theorem public_program_eval (roots : Fin 2 → State) (H : Bytes → State) :
    eval H (publicProgram roots) = (Round181.publicEntries H roots,())
```

## `staged_public_empty`

Proves the installed salts and eligible labels occupy no public-domain cell.

Location: `lean/refine/AspisRR182PublicPhase.lean:74`.

```lean
theorem staged_public_empty (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State) :
    ∀ input, PublicAddress input → Round174.stagedTable coins salt labels input = none
```

## `partial_tree_private`

Classifies every sampled partial-tree log entry as a private frame.

Location: `lean/refine/AspisRR182PublicPhase.lean:97`.

```lean
theorem partial_tree_private (salt : Fin Round168.Fixed.N → State) (call : Fin 2)
    (installed : Table Bytes State) (tree : Round176.HashTree)
    (s : PartialTree.Samples (fixedLeaf salt call) installed tree) :
    ∀ entry ∈ PartialTree.log (fixedLeaf salt call) installed tree s, PrivateAddress entry.1
```

## `two_tree_public_cache_law`

Erases both sampled height-18 tree caches from the canonical public phase at fixed roots; the chronological campaign join is not asserted.

Location: `lean/refine/AspisRR182PublicPhase.lean:118`.

```lean
theorem two_tree_public_cache_law (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (roots : Fin 2 → State)
    (left : PartialTree.Samples (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0))
    (right : PartialTree.Samples (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0))
    (score : View Bytes State Unit → ℚ) :
    lazyMean (publicProgram roots)
      (Round167.cacheWrites
        (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (perfect 18 0) left ++
          PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (perfect 18 0) right)
        (Round174.stagedTable coins salt labels)) score =
      lazyMean (publicProgram roots) emptyTable score
```

## `inputQ_log`

Identifies the input-support cardinality with the original firstReads-from-emptyTable ledger.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:15`.

```lean
theorem inputQ_log (log : List (Bytes × State)) :
    inputQ (log.map Prod.fst) = firstReads emptyTable log
```

## `inputW_log`

Identifies the weighted distinct-input support with the original distinct-window ledger.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:20`.

```lean
theorem inputW_log (log : List (Bytes × State)) :
    inputW (log.map Prod.fst) = Round178.distinctW log
```

## `inputQ_mono`

Proves first-read support-cardinality monotonicity under list-support inclusion.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:26`.

```lean
theorem inputQ_mono (xs ys : List Bytes) (sub : ∀ x ∈ xs, x ∈ ys) : inputQ xs ≤ inputQ ys
```

## `inputW_mono`

Proves distinct-window monotonicity under list-support inclusion.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:31`.

```lean
theorem inputW_mono (xs ys : List Bytes) (sub : ∀ x ∈ xs, x ∈ ys) : inputW xs ≤ inputW ys
```

## `budget_reference_cap`

Proves both accumulated reference caps at every evaluation from an initially capped input list.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:48`.

```lean
theorem budget_reference_cap {O : Type} (Q W : Nat) (seen : List Bytes)
    (p : Program Bytes State O) (H : Bytes → State)
    (initial : inputQ seen ≤ Q ∧ inputW seen ≤ W) :
    inputQ (seen ++ (eval H (budgetReference Q W seen p)).1.map Prod.fst) ≤ Q ∧
    inputW (seen ++ (eval H (budgetReference Q W seen p)).1.map Prod.fst) ≤ W
```

## `budget_reference_preserves`

Preserves the full log and output whenever the original complete execution meets both caps.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:65`.

```lean
theorem budget_reference_preserves {O : Type} (Q W : Nat) (seen : List Bytes)
    (p : Program Bytes State O) (H : Bytes → State)
    (budget : inputQ (seen ++ (eval H p).1.map Prod.fst) ≤ Q ∧
      inputW (seen ++ (eval H p).1.map Prod.fst) ≤ W) :
    eval H (budgetReference Q W seen p) = ((eval H p).1,some (eval H p).2)
```

## `reference_budgets`

Proves Q first reads and W distinct windows for the independent reference at every table completion.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:87`.

```lean
theorem reference_budgets {O : Type} (Q W : Nat) (p : Program Bytes State O)
    (base : Table Bytes State) (H : Bytes → State) :
    firstReads emptyTable (eval (complete base H) (budgetReference Q W [] p)).1 ≤ Q ∧
    Round178.distinctW (eval (complete base H) (budgetReference Q W [] p)).1 ≤ W
```

## `reference_preserves_budgeted_suffix`

Preserves every budget-compliant suffix from the empty accumulated input list.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:95`.

```lean
theorem reference_preserves_budgeted_suffix {O : Type} (Q W : Nat)
    (p : Program Bytes State O) (H : Bytes → State)
    (budget : firstReads emptyTable (eval H p).1 ≤ Q ∧ Round178.distinctW (eval H p).1 ≤ W) :
    eval H (budgetReference Q W [] p) = ((eval H p).1,some (eval H p).2)
```

## `budget_reference_three_term`

Applies round 178 to the bounded reference with exactly three terms; no original campaign law is inferred.

Location: `lean/refine/AspisRR182ReferenceBudget.lean:104`.

```lean
theorem budget_reference_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (p : Program Bytes State O) (base : Table Bytes State) :
    mean (fun values : Fin M → State => lazyMean (budgetReference Q W [] p) base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧
        Round177.danger labels seeds guards seedDecode guardDecode values input then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## `eval_agrees_on_log`

Proves deterministic complete replay from equality at the original issued inputs.

Location: `lean/refine/AspisRR182Stopped.lean:15`.

```lean
theorem eval_agrees_on_log {O : Type} (p : Program Bytes State O) (H J : Bytes → State)
    (agree : ∀ entry ∈ (eval H p).1, J entry.1 = H entry.1) : eval J p = eval H p
```

## `retained_prefix_replay`

Derives deterministic replay at every completion of an actual retained honest log.

Location: `lean/refine/AspisRR182Stopped.lean:26`.

```lean
theorem retained_prefix_replay {O : Type} (p : Program Bytes State O)
    (t : Table Bytes State) (H J : Bytes → State) :
    eval (complete (Round167.cacheWrites (eval H p).1 t) J) p = eval H p
```

## `retained_suffix_budgets`

Carries the original Q and W to every completion of the concrete retained suffix boundary.

Location: `lean/refine/AspisRR182Stopped.lean:40`.

```lean
theorem retained_suffix_budgets {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H J : Bytes → State) :
    let t
```

## `capped_hit_law`

Preserves the full-guard hit law under caps justified at every current-table completion.

Location: `lean/refine/AspisRR182Stopped.lean:78`.

```lean
theorem capped_hit_law {O : Type} (p : Program Bytes State O) (current : Table Bytes State)
    (Q W : Nat) (danger : Bytes → Prop)
    (budgets : ∀ J, firstReads emptyTable (eval (complete current J) p).1 ≤ Q ∧
      Round178.distinctW (eval (complete current J) p).1 ≤ W) :
    lazyMean p current (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean (budgetReference Q W [] p) current (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0)
```

## `staged_terminal_capped_reference`

Dominates the original clean terminal-boundary submass by the capped public-background full-guard event; the distribution of the before oracle is not factored here.

Location: `lean/refine/AspisRR182Stopped.lean:93`.

```lean
theorem staged_terminal_capped_reference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (iv : State) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    let t
```

## `campaign_suffix_budgets`

Extracts both original ledgers for the actual public suffix, including terminal-verifier reads.

Location: `lean/refine/AspisRR182TerminalReference.lean:22`.

```lean
theorem campaign_suffix_budgets {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    firstReads emptyTable (eval H
      (publicSuffix post (Round181.actualRoots (Round168.decodeCoins coins) H))).1 ≤ Q ∧
    Round178.distinctW (eval H
      (publicSuffix post (Round181.actualRoots (Round168.decodeCoins coins) H))).1 ≤ W
```

## `campaign_reference_preserves`

Shows the caps preserve the original campaign suffix at its actual two-root boundary.

Location: `lean/refine/AspisRR182TerminalReference.lean:44`.

```lean
theorem campaign_reference_preserves {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    let p
```

## `public_reference_three_term`

Proves the three-term bound after the independent canonical public prefix; inventory attachment and original campaign substitution are open.

Location: `lean/refine/AspisRR182TerminalReference.lean:59`.

```lean
theorem public_reference_three_term {O : Type} (M B S G W Q : Nat)
    (labels : Fin B → Fin M) (seeds : Fin S → Fin M) (guards : Fin G → Fin M)
    (seedDecode : Fin S → Bytes → Bytes) (guardDecode : Fin G → Bytes → Bytes)
    (post : Reply → Reply → Program Bytes State O) :
    mean (fun roots : Fin 2 → State => lazyMean (publicProgram roots) emptyTable (fun pub =>
      mean (fun values : Fin M → State =>
        lazyMean (budgetReference Q W [] (publicSuffix post roots))
          (Round167.cacheWrites pub.1 emptyTable) (fun r =>
            if ∃ input answer, (input,answer) ∈ r.1 ∧
              Round177.danger labels seeds guards seedDecode guardDecode values input
            then (1:ℚ) else 0)))) ≤
      (W:ℚ)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 + (Q:ℚ)*G/(2:ℚ)^256
```

## Reference and target definitions

```lean
def PublicAddress (input : Bytes) : Prop :=
  input = [] ∨ ∃ k, Round87.TranscriptKind k ∧ Frame Round155.fixedPublic k input
```

```lean
def PrivateAddress (input : Bytes) : Prop :=
  Frame Round155.fixedPublic .leaf input ∨ Frame Round155.fixedPublic .node input ∨
    Frame Round155.fixedPublic .tagged input
```

```lean
def publicProgram (roots : Fin 2 → State) : Program Bytes State Unit :=
  .ask [] fun _ => bind (Round173.semanticPhase Round155.fixedPublic (roots 0)) fun _ =>
    bind (Round173.semanticPhase Round155.fixedPublic (roots 1)) fun _ => .done ()
```

```lean
def inputQ (inputs : List Bytes) : Nat := inputs.toFinset.card
def inputW (inputs : List Bytes) : Nat := ∑ input ∈ inputs.toFinset, (input.length - 31)
```

```lean
def inputW (inputs : List Bytes) : Nat := ∑ input ∈ inputs.toFinset, (input.length - 31)
```

```lean
def budgetReference {O : Type} (Q W : Nat) (seen : List Bytes) :
    Program Bytes State O → Program Bytes State (Option O)
  | .done o => .done (some o)
  | .ask input next =>
    if inputQ (seen ++ [input]) ≤ Q ∧ inputW (seen ++ [input]) ≤ W then
      .ask input fun answer => budgetReference Q W (seen ++ [input]) (next answer)
    else .done none
```

```lean
def publicSuffix {O : Type} (post : Reply → Reply → Program Bytes State O)
    (roots : Fin 2 → State) : Program Bytes State O :=
  post (some (Round155.proofInput Round155.fixedPublic (roots 0)))
    (some (Round155.proofInput Round155.fixedPublic (roots 1)))
```

```lean
abbrev Children (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree) :=
  PartialTree.Samples a t l × PartialTree.Samples a t r
```

```lean
def packRoot (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (c : Children a t l r) (root : State) : PartialTree.Samples a t (.node l r) :=
  (c.1,c.2,root)
```

```lean
def rootsOf (left right : State) : Fin 2 → State := fun i => if i = 0 then left else right
```
