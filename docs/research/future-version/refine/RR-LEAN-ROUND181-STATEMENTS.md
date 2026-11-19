# Round 181 statements

All theorem names below are in `AspisRR.Round181`. The source imports and namespace openings resolve the displayed names. Every parameter and hypothesis is shown; proofs are in the cited new sources. No theorem below proves `Round179.InterleavedKernelTarget`.

## `phase_query_budget`

`lean/refine/AspisRR181Budgets.lean:17`

Model ledger transport; no distributional independence or terminal probability estimate is asserted.

```lean
theorem phase_query_budget {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (Q : Nat) (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State) :
    firstReads emptyTable (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))).1 ≤ Q
```

## `phase_window_budget`

`lean/refine/AspisRR181Budgets.lean:30`

Model ledger transport; no distributional independence or terminal probability estimate is asserted.

```lean
theorem phase_window_budget {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W : Nat) (budget : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W)
    (H : Bytes → State) :
    distinctW (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))).2.1 ≤ W
```

## `product_ledger_bound`

`lean/refine/AspisRR181Budgets.lean:44`

Model ledger transport; no distributional independence or terminal probability estimate is asserted.

```lean
theorem product_ledger_bound {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (ledger : View Bytes State (View Bytes State O) → Nat) (cap : Nat)
    (budget : ∀ H, ledger (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))) ≤ cap) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (ledger (joinedSuffixView p l m r z) : ℚ)) ≤ cap
```

## `product_ledger_no_overshoot`

`lean/refine/AspisRR181Budgets.lean:64`

Model ledger transport; no distributional independence or terminal probability estimate is asserted.

```lean
theorem product_ledger_no_overshoot {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (ledger : View Bytes State (View Bytes State O) → Nat) (cap : Nat)
    (budget : ∀ H, ledger (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))) ≤ cap) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if cap < ledger (joinedSuffixView p l m r z) then (1:ℚ) else 0) = 0
```

## `product_budgets`

`lean/refine/AspisRR181Budgets.lean:87`

Model ledger transport; no distributional independence or terminal probability estimate is asserted.

```lean
theorem product_budgets {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (firstReads emptyTable (joinedSuffixView p l m r z).1 : ℚ)) ≤ Q ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (distinctW (joinedSuffixView p l m r z).2.1 : ℚ)) ≤ W
```

## `product_budget_no_overshoot`

`lean/refine/AspisRR181Budgets.lean:105`

Model ledger transport; no distributional independence or terminal probability estimate is asserted.

```lean
theorem product_budget_no_overshoot {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if Q < firstReads emptyTable (joinedSuffixView p l m r z).1
        then (1:ℚ) else 0) = 0 ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if W < distinctW (joinedSuffixView p l m r z).2.1
        then (1:ℚ) else 0) = 0
```

## `publicEntries`

`lean/refine/AspisRR181Background.lean:17`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
def publicEntries (H : Bytes → State) (roots : Fin 2 → State) : List (Bytes × State) :=
  [([],H [])] ++ Round173.semanticLog H Round155.fixedPublic (roots 0) ++
    Round173.semanticLog H Round155.fixedPublic (roots 1)
```

## `publicBackground`

`lean/refine/AspisRR181Background.lean:21`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
def publicBackground (H : Bytes → State) (roots : Fin 2 → State) : Table Bytes State :=
  Round167.cacheWrites (publicEntries H roots) emptyTable
```

## `actualRoots`

`lean/refine/AspisRR181Background.lean:24`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
def actualRoots (seeds : Round168.SeedTape) (H : Bytes → State) (a : Fin 2) : State :=
  Round168.Fixed.indexedValue (Round168.expand seeds) (Round156.base a.val) H 18 0
```

## `fullDanger`

`lean/refine/AspisRR181Background.lean:29`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
def fullDanger (seeds : Round168.SeedTape) (H : Bytes → State)
    (labels : Fin Round174.B → State) (input : Bytes) : Prop :=
  (∃ j, Round56.SuppliedLabel input (labels j)) ∨
    Round167.secretInput seeds Round168.seedCandidate input ∨
    ∃ a : Fin 2, Round176.treeTouch
      (Round168.Fixed.saltAt (Round168.expand seeds) H (Round156.base a.val))
      (Round156.base a.val) H 18 0 input
```

## `cache_lookup`

`lean/refine/AspisRR181Background.lean:38`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
theorem cache_lookup (H : Bytes → State) (log : List (Bytes × State))
    (consistent : ∀ e ∈ log, e.2 = H e.1) (input : Bytes) :
    Round167.cacheWrites log emptyTable input =
      if input ∈ log.map Prod.fst then some (H input) else none
```

## `project_consistent_cache`

`lean/refine/AspisRR181Background.lean:53`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
theorem project_consistent_cache (H : Bytes → State) (danger : Bytes → Prop)
    (full shownLog : List (Bytes × State))
    (consistent : ∀ e ∈ full, e.2 = H e.1)
    (subset : ∀ e ∈ shownLog, e ∈ full)
    (shape : ∀ e ∈ full, e ∈ shownLog ∨ danger e.1) :
    ∀ input, ¬ danger input →
      Round167.cacheWrites full emptyTable input =
        Round167.cacheWrites shownLog emptyTable input
```

## `public_entries_in_pair`

`lean/refine/AspisRR181Background.lean:75`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
theorem public_entries_in_pair (seeds : Round168.SeedTape) (H : Bytes → State) :
    ∀ e ∈ publicEntries H (actualRoots seeds H),
      e ∈ Round174.pairLog (Round168.expand seeds) H
```

## `opening_touch`

`lean/refine/AspisRR181Background.lean:97`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
theorem opening_touch (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (e : Bytes × State)
    (mem : e ∈ [(Round163Core.indexedAddress σ b 0,H (Round163Core.indexedAddress σ b 0)),
      (Round163Core.indexedAddress σ b 1,H (Round163Core.indexedAddress σ b 1))]) :
    Round176.treeTouch σ b H 18 0 e.1
```

## `pair_write_classification`

`lean/refine/AspisRR181Background.lean:111`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
theorem pair_write_classification (seeds : Round168.SeedTape) (H : Bytes → State)
    (labels : Fin Round174.B → State) :
    ∀ e ∈ Round174.pairLog (Round168.expand seeds) H,
      e ∈ publicEntries H (actualRoots seeds H) ∨ fullDanger seeds H labels e.1
```

## `terminal_background_agreement`

`lean/refine/AspisRR181Background.lean:157`

Model cache projection at an actually evaluated two-call boundary; the roots and prefix oracle are fixed parameters. This is not their distributional factorization.

```lean
theorem terminal_background_agreement (seeds : Round168.SeedTape) (H : Bytes → State)
    (labels : Fin Round174.B → State) :
    ∀ input, ¬ fullDanger seeds H labels input →
      Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) H) emptyTable input =
        publicBackground H (actualRoots seeds H) input
```

## `salt_guards_leaves`

`lean/refine/AspisRR181Staged.lean:15`

Model cache projection including the installed salt and eligible-label entries. The injectivity premise is the original staged salt branch.

```lean
theorem salt_guards_leaves (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    Round174.saltGuards σ b n i = ((perfect n i).leaves).map (σ b)
```

## `leaf_position_touch`

`lean/refine/AspisRR181Staged.lean:21`

Model cache projection including the installed salt and eligible-label entries. The injectivity premise is the original staged salt branch.

```lean
theorem leaf_position_touch (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i p : Nat) (mem : p ∈ (perfect n i).leaves) :
    Round176.treeTouch σ b H n i (Round163Core.indexedAddress σ b p)
```

## `staged_safe_empty`

`lean/refine/AspisRR181Staged.lean:31`

Model cache projection including the installed salt and eligible-label entries. The injectivity premise is the original staged salt branch.

```lean
theorem staged_safe_empty (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    ∀ input, ¬ fullDanger (Round168.decodeCoins coins) K labels input → t input = none
```

## `cache_safe_congr`

`lean/refine/AspisRR181Staged.lean:68`

Model cache projection including the installed salt and eligible-label entries. The injectivity premise is the original staged salt branch.

```lean
theorem cache_safe_congr (danger : Bytes → Prop) (entries : List (Bytes × State))
    (t u : Table Bytes State) (agree : ∀ input, ¬ danger input → t input = u input) :
    ∀ input, ¬ danger input →
      Round167.cacheWrites entries t input = Round167.cacheWrites entries u input
```

## `staged_terminal_background_agreement`

`lean/refine/AspisRR181Staged.lean:84`

Model cache projection including the installed salt and eligible-label entries. The injectivity premise is the original staged salt branch.

```lean
theorem staged_terminal_background_agreement (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    ∀ input, ¬ fullDanger seeds K labels input →
      Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) K) t input =
        publicBackground K (actualRoots seeds K) input
```

## `staged_terminal_reference_coverage`

`lean/refine/AspisRR181Terminal.lean:17`

Model theorem for every suffix program at the concrete terminal boundary. The public-background law is not asserted independent of the sampled coordinates.

```lean
theorem staged_terminal_reference_coverage {O : Type}
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt)
    (H : Bytes → State) (p : Program Bytes State O) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    let danger := fullDanger seeds K labels
    Round132.StoppedCoverage (fun a b e => a = b ∧ e = Equiv.refl State)
      (Round167.stopBefore danger p) (Round167.stopBefore danger p)
      (Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) K) t)
      (publicBackground K (actualRoots seeds K))
```

## `staged_terminal_first_bad`

`lean/refine/AspisRR181Terminal.lean:35`

Model theorem for every suffix program at the concrete terminal boundary. The public-background law is not asserted independent of the sampled coordinates.

```lean
theorem staged_terminal_first_bad {O : Type}
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt)
    (H : Bytes → State) (p : Program Bytes State O) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    let danger := fullDanger seeds K labels
    lazyMean p (Round167.cacheWrites (Round174.pairLog (Round168.expand seeds) K) t)
      (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean p (publicBackground K (actualRoots seeds K))
      (fun r => if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0)
```

## `cleanTerminalScore`

`lean/refine/AspisRR181Terminal.lean:54`

Model theorem for every suffix program at the concrete terminal boundary. The public-background law is not asserted independent of the sampled coordinates.

```lean
def cleanTerminalScore {O : Type} (labels : Fin Round174.B → State)
    (iv : State) (Q : Nat) (before : List (Bytes × State)) (r : View Bytes State O) : ℚ :=
  if ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ r.1,r.2) ∧
    Round179.suffixWindow labels r.1 then 1 else 0
```

## `staged_terminal_clean_reference`

`lean/refine/AspisRR181Terminal.lean:62`

Model theorem for every suffix program at the concrete terminal boundary. The public-background law is not asserted independent of the sampled coordinates.

```lean
theorem staged_terminal_clean_reference {O : Type}
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (good : Function.Injective salt)
    (iv : State) (Q : Nat) (H : Bytes → State) (p : Program Bytes State O) :
    let t := Round174.stagedTable coins salt labels
    let K := complete t H
    let seeds := Round168.decodeCoins coins
    let before := Round174.pairLog (Round168.expand seeds) K
    lazyMean p (Round167.cacheWrites before t) (cleanTerminalScore labels iv Q before) ≤
      lazyMean p (publicBackground K (actualRoots seeds K)) (fun r =>
        if ∃ input answer, (input,answer) ∈ r.1 ∧ fullDanger seeds K labels input
          then (1:ℚ) else 0)
```

## `clean_terminal_score_capture`

`lean/refine/AspisRR181Terminal.lean:90`

Model theorem for every suffix program at the concrete terminal boundary. The public-background law is not asserted independent of the sampled coordinates.

```lean
theorem clean_terminal_score_capture {O : Type} (labels : Fin Round174.B → State)
    (iv : State) (Q : Nat) (before : List (Bytes × State)) (r : View Bytes State O) :
    cleanTerminalScore labels iv Q before r =
      Round179.cleanSuffixScore labels iv Q (before ++ r.1,r)
```

## `first_reads_subset`

`lean/refine/AspisRR181SuffixBudgets.lean:15`

Model ledger transport from the original full-program query budget and captured-suffix window budget. Product indicators are retained.

```lean
theorem first_reads_subset (small large : List (Bytes × State))
    (included : ∀ input ∈ small.map Prod.fst, input ∈ large.map Prod.fst) :
    firstReads emptyTable small ≤ firstReads emptyTable large
```

## `first_reads_append_right`

`lean/refine/AspisRR181SuffixBudgets.lean:25`

Model ledger transport from the original full-program query budget and captured-suffix window budget. Product indicators are retained.

```lean
theorem first_reads_append_right (before after : List (Bytes × State)) :
    firstReads emptyTable after ≤ firstReads emptyTable (before ++ after)
```

## `captured_suffix_queries`

`lean/refine/AspisRR181SuffixBudgets.lean:34`

Model ledger transport from the original full-program query budget and captured-suffix window budget. Product indicators are retained.

```lean
theorem captured_suffix_queries {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    firstReads emptyTable
      (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2.1 ≤
    firstReads emptyTable (eval H (Round174.twoCallProgram tape post)).1
```

## `phase_suffix_query_budget`

`lean/refine/AspisRR181SuffixBudgets.lean:42`

Model ledger transport from the original full-program query budget and captured-suffix window budget. Product indicators are retained.

```lean
theorem phase_suffix_query_budget {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (Q : Nat) (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State) :
    firstReads emptyTable (eval (complete (Round174.stagedTable coins salt labels) H)
      (phaseProgram coins salt (fun l r => Round87.capture (post l r)))).2.1 ≤ Q
```

## `product_suffix_budgets`

`lean/refine/AspisRR181SuffixBudgets.lean:55`

Model ledger transport from the original full-program query budget and captured-suffix window budget. Product indicators are retained.

```lean
theorem product_suffix_budgets {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (firstReads emptyTable (joinedSuffixView p l m r z).2.1 : ℚ)) ≤ Q ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => (distinctW (joinedSuffixView p l m r z).2.1 : ℚ)) ≤ W
```

## `product_suffix_no_overshoot`

`lean/refine/AspisRR181SuffixBudgets.lean:72`

Model ledger transport from the original full-program query budget and captured-suffix window budget. Product indicators are retained.

```lean
theorem product_suffix_no_overshoot {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if Q < firstReads emptyTable (joinedSuffixView p l m r z).2.1
        then (1:ℚ) else 0) = 0 ∧
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => if W < distinctW (joinedSuffixView p l m r z).2.1
        then (1:ℚ) else 0) = 0
```
