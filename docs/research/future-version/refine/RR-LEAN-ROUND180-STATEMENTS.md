# Round 180 theorem statements

All declarations below are mathematical or operational model theorems. None is a source-to-model refinement of the real program. All binders, including local helper hypotheses, are displayed. Their use and discharge are described in RR-LEAN-ROUND180-RECORD.md.

## `lazy_bind`

Location: `lean/refine/AspisRR180Collect.lean:14`.

Exact chronological lazy bind, with the prefix cache and full log retained.

```lean
theorem lazy_bind {X Y : Type} (p : Program Bytes State X)
    (next : X → Program Bytes State Y) (t : Table Bytes State)
    (score : View Bytes State Y → ℚ) :
    lazyMean (bind p next) t score = lazyMean p t (fun r =>
      lazyMean (next r.2) (Round167.cacheWrites r.1 t)
        (fun s => score (r.1 ++ s.1,s.2)))
```

## `captured_bind`

Location: `lean/refine/AspisRR180Collect.lean:37`.

The bind law for a phase whose view is captured as output.

```lean
theorem captured_bind {X Y : Type} (p : Program Bytes State X)
    (next : View Bytes State X → Program Bytes State Y) (t : Table Bytes State)
    (score : Y → ℚ) :
    lazyMean (bind (Round87.capture p) next) t (fun r => score r.2) =
      lazyMean p t (fun r => lazyMean (next r) (Round167.cacheWrites r.1 t)
        (fun s => score s.2))
```

## `collect_eval`

Location: `lean/refine/AspisRR180Collect.lean:61`.

Exact five-block captured output.

```lean
theorem collect_eval {O : Type} (pre : Program Bytes State Public)
    (left : Program Bytes State State) (middle : State → Program Bytes State Unit)
    (right : Program Bytes State State) (tail : State → State → Program Bytes State O)
    (H : Bytes → State) :
    (eval H (collectFive pre left middle right tail)).2 =
      (eval H pre,eval H left,eval H (middle (eval H left).2),eval H right,
        eval H (tail (eval H left).2 (eval H right).2))
```

## `collect_phase_eval`

Location: `lean/refine/AspisRR180Collect.lean:85`.

Generic equality of the captured five-block view and the eight-phase program.

```lean
theorem collect_phase_eval {O : Type}
    (s0 s1 : Program Bytes State Public) (t0 t1 : Program Bytes State State)
    (m0 m1 : State → Program Bytes State Unit) (o0 o1 : Program Bytes State Unit)
    (post : State → State → Program Bytes State O) (H : Bytes → State) :
    blocksView (eval H (collectFive s0 t0
      (fun l => bind (m0 l) fun _ => bind o0 fun _ => bind s1 fun _ => .done ())
      t1 (fun l r => bind (m1 r) fun _ => bind o1 fun _ => post l r))).2 =
      eval H (phaseChain s0 t0 m0 o0 s1 t1 m1 o1 post)
```

## `blocks_eval`

Location: `lean/refine/AspisRR180Collect.lean:97`.

The specialized capture preserves the original complete phase view.

```lean
theorem blocks_eval {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (post : Reply → Reply → Program Bytes State O)
    (H : Bytes → State) :
    blocksView (eval H (blocksProgram coins salt post)).2 = eval H (phaseProgram coins salt post)
```

## `blocks_indicator_law`

Location: `lean/refine/AspisRR180Collect.lean:110`.

Both tree indicators can be placed at the end of the collected score or at their chronological positions.

```lean
theorem blocks_indicator_law {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O)
    (score : View Bytes State Public → View Bytes State State → View Bytes State Unit →
      View Bytes State State → View Bytes State O → ℚ) :
    lazyMean (blocksProgram coins salt post) (Round174.stagedTable coins salt labels)
      (fun v => if blocksFresh (Round174.stagedTable coins salt labels) v.2 then
        score v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 else 0) =
      chronologicalMean coins salt labels post score
```

## `fixed_leaf_frame`

Location: `lean/refine/AspisRR180Fresh.lean:16`.

Every fixed salted leaf has the source-width leaf frame.

```lean
theorem fixed_leaf_frame (salt : Fin Round168.Fixed.N → State) (a : Fin 2) (i : Nat) :
    Frame Round155.fixedPublic .leaf (fixedLeaf salt a i)
```

## `tree_input_frame`

Location: `lean/refine/AspisRR180Fresh.lean:24`.

Every tree input is a leaf or node frame.

```lean
theorem tree_input_frame (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (tree : Round176.HashTree) (input : Bytes)
    (mem : input ∈ tree.inputs (fixedLeaf salt a) H) :
    Frame Round155.fixedPublic .leaf input ∨ Frame Round155.fixedPublic .node input
```

## `semantic_input_frame`

Location: `lean/refine/AspisRR180Fresh.lean:33`.

Every semantic-phase read has a transcript frame kind.

```lean
theorem semantic_input_frame (H : Bytes → State) (root : State) (entry : Bytes × State)
    (mem : entry ∈ Round173.semanticLog H Round155.fixedPublic root) :
    ∃ k, Round87.TranscriptKind k ∧ Frame Round155.fixedPublic k entry.1
```

## `semantic_tree_disjoint`

Location: `lean/refine/AspisRR180Fresh.lean:48`.

Semantic inputs differ from every tree input.

```lean
theorem semantic_tree_disjoint (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (root : State) (tree : Round176.HashTree) :
    ∀ input ∈ tree.inputs (fixedLeaf salt a) H,
      ∀ entry ∈ Round173.semanticLog H Round155.fixedPublic root, input ≠ entry.1
```

## `sampler_tree_disjoint`

Location: `lean/refine/AspisRR180Fresh.lean:58`.

Sampler derivations and the public empty cell differ from every tree input.

```lean
theorem sampler_tree_disjoint (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (tree : Round176.HashTree) (call : Nat) :
    ∀ input ∈ tree.inputs (fixedLeaf salt a) H,
      ∀ entry ∈ Round168.Fixed.sampleLog (Round168.expand (Round168.decodeCoins coins)) H call,
        input ≠ entry.1
```

## `cache_absent`

Location: `lean/refine/AspisRR180Fresh.lean:91`.

Writes at other inputs preserve an absent cell.

```lean
theorem cache_absent {I A : Type} [DecidableEq I] (tr : List (I × A))
    (t : Table I A) (input : I) (absent : t input = none)
    (apart : ∀ entry ∈ tr, input ≠ entry.1) :
    Round167.cacheWrites tr t input = none
```

## `cache_agrees`

Location: `lean/refine/AspisRR180Fresh.lean:102`.

Consistent writes preserve agreement with a fixed oracle.

```lean
theorem cache_agrees {I A : Type} [DecidableEq I] [Fintype A] [Nonempty A]
    (t : Table I A) (H : I → A) (tr : List (I × A))
    (agree : ∀ i v, t i = some v → H i = v)
    (consistent : ∀ e ∈ tr, e.2 = H e.1) :
    ∀ i v, Round167.cacheWrites tr t i = some v → H i = v
```

## `eval_at_agree`

Location: `lean/refine/AspisRR180Fresh.lean:118`.

Completion by an agreeing oracle preserves evaluation.

```lean
theorem eval_at_agree {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    (H : Bytes → State) (agree : ∀ i v, t i = some v → H i = v) :
    eval (complete t H) p = eval H p
```

## `middle_eval`

Location: `lean/refine/AspisRR180Join.lean:17`.

The middle phase contains semantics, opening replays and the second sampler in that order.

```lean
theorem middle_eval (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (root : State) (H : Bytes → State) :
    eval H (middlePhase coins salt root) =
      (Round173.semanticLog H Round155.fixedPublic root ++
        (eval H (openings (fixedLeaf salt 0))).1 ++
        Round168.Fixed.sampleLog (Round168.expand (Round168.decodeCoins coins)) H 1,())
```

## `tree_eval_inputs`

Location: `lean/refine/AspisRR180Join.lean:26`.

The evaluated tree log has exactly the symbolic tree input sequence.

```lean
theorem tree_eval_inputs (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (tree : Round176.HashTree) :
    (eval H (program (fixedLeaf salt a) tree)).1.map Prod.fst =
      tree.inputs (fixedLeaf salt a) H
```

## `captured_suffix_log`

Location: `lean/refine/AspisRR180Join.lean:33`.

Capturing the suffix preserves the entire issued log.

```lean
theorem captured_suffix_log {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).1 =
      (eval H (Round174.twoCallProgram tape post)).1
```

## `clean_blocks_fresh`

Location: `lean/refine/AspisRR180Join.lean:41`.

The original clean execution entails both chronological partial-fresh markers.

```lean
theorem clean_blocks_fresh {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (iv : State) (Q : Nat)
    (post : Reply → Reply → Program Bytes State O)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State)
    (clean : let K := complete (Round174.stagedTable coins salt labels) H
      ¬ BinCombinedMerkleCollision.Coll iv Q
        (eval K (phaseProgram coins salt (fun l r => Round87.capture (post l r))))) :
    blocksFresh (Round174.stagedTable coins salt labels)
      (eval (complete (Round174.stagedTable coins salt labels) H)
        (blocksProgram coins salt (fun l r => Round87.capture (post l r)))).2
```

## `clean_phase_join`

Location: `lean/refine/AspisRR180Join.lean:131`.

The exact Round179.CleanPhaseJoin proposition is proved.

```lean
theorem clean_phase_join (O : Type) (iv : State) (Q : Nat) : CleanPhaseJoin O iv Q
```

## `clean_original_product`

Location: `lean/refine/AspisRR180Product.lean:16`.

The original two-call program has the clean in-place product law for every suffix.

```lean
theorem clean_original_product {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (iv : State) (Q : Nat)
    (post : Reply → Reply → Program Bytes State O)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) :
    lazyMean (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
      (fun l r => Round87.capture (post l r))) (Round174.stagedTable coins salt labels)
      (cleanSuffixScore labels iv Q) =
    productMean coins salt labels (fun l r => Round87.capture (post l r))
      (fun p l m r z => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z))
```

## `clean_average_product`

Location: `lean/refine/AspisRR180Product.lean:33`.

The same equality holds after the honest-coin, salt and eligible-label averages.

```lean
theorem clean_average_product {O : Type} (iv : State) (Q : Nat)
    (post : Reply → Reply → Program Bytes State O)
    (budget : ∀ coins H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q) :
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
            (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q))
        else 0)) =
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          productMean coins salt labels (fun l r => Round87.capture (post l r))
            (fun p l m r z => cleanSuffixScore labels iv Q (joinedSuffixView p l m r z)))
        else 0))
```

## `coll_log`

Location: `lean/refine/AspisRR180Terminal.lean:27`.

The original Collision event depends only on the issued log.

```lean
theorem coll_log {O P : Type} (iv : State) (Q : Nat) (v : View Bytes State O)
    (w : View Bytes State P) (same : v.1 = w.1) :
    BinCombinedMerkleCollision.Coll iv Q v ↔ BinCombinedMerkleCollision.Coll iv Q w
```

## `captured_post_eval`

Location: `lean/refine/AspisRR180Terminal.lean:33`.

The captured output is the actual suffix evaluation.

```lean
theorem captured_post_eval {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2 =
      eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply)
```

## `captured_post_log`

Location: `lean/refine/AspisRR180Terminal.lean:40`.

The captured suffix log is the actual suffix read list.

```lean
theorem captured_post_log {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2.1 =
      (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
        (Round168.Fixed.secondTrack tape H).2.1.reply)).1
```

## `clean_score_one`

Location: `lean/refine/AspisRR180Terminal.lean:47`.

A clean full log and a suffix label window give score one.

```lean
theorem clean_score_one {O P : Type} (labels : Fin Round174.B → State) (iv : State) (Q : Nat)
    (v : View Bytes State (View Bytes State O)) (w : View Bytes State P)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q w) (logs : v.1 = w.1)
    (window : suffixWindow labels v.2.1) :
    (1:ℚ) ≤ cleanSuffixScore labels iv Q v
```

## `terminal_log_replay`

Location: `lean/refine/AspisRR180Terminal.lean:55`.

The terminal verifier replays on an oracle reconstructed from a consistent covering log.

```lean
theorem terminal_log_replay (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (log : List (Bytes × State)) (o : Outcome) (row : Program Bytes State Bool)
    (same : row = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 o.forgery)
    (consistent : ∀ e ∈ log, e.2 = H e.1)
    (sub : ∀ input ∈ (eval H row).1.map Prod.fst, input ∈ log.map Prod.fst) :
    (eval (OracleProgramReplay.oracleOf log)
      (AspisRR.experiment D AspisR33.dV_aspisR33 (.done o))).1 = (eval H row).1
```

## `end_suffix_log`

Location: `lean/refine/AspisRR180Terminal.lean:65`.

The existing campaign suffix contains the probe and actual terminal reads.

```lean
theorem end_suffix_log (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (endSuffix f D (Round168.Fixed.firstTrack tape H).2.1.reply
      (Round168.Fixed.secondTrack tape H).2.1.reply)).1 =
      (Round168.Fixed.probe,H Round168.Fixed.probe) ::
        (eval H (Round168.Fixed.terminal tape f D H)).1
```

## `end_program_log`

Location: `lean/refine/AspisRR180Terminal.lean:73`.

The explicit two-call suffix program has the original campaign log.

```lean
theorem end_program_log (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram tape (endSuffix f D))).1 =
      (run H (Round168.Fixed.campaign tape f D)).1
```

## `end_program_budget`

Location: `lean/refine/AspisRR180Terminal.lean:84`.

The original campaign first-read bound applies to the explicit suffix program.

```lean
theorem end_program_budget (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (Round174.twoCallProgram tape (endSuffix f D))).1 ≤ Round168.Fixed.Q
```

## `end_terminal_replay`

Location: `lean/refine/AspisRR180Terminal.lean:93`.

The terminal replay has exactly the actual campaign verifier log.

```lean
theorem end_terminal_replay (tape : Nat → State) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (Round64.terminal D (run H (Round168.Fixed.campaign tape f D))).1 =
      (eval H (Round168.Fixed.terminal tape f D H)).1
```

## `terminal_suffix_window`

Location: `lean/refine/AspisRR180Terminal.lean:111`.

The charged terminal event supplies a window in the original suffix log.

```lean
theorem terminal_suffix_window (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (f : Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (hit : Round170.chargedTerminal D iv Round168.Fixed.Q
      (run (complete (Round174.stagedTable coins salt labels) H) (Round168.campaign coins f D))) :
    let K := complete (Round174.stagedTable coins salt labels) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    suffixWindow labels (eval K (endSuffix f D (Round168.Fixed.firstTrack tape K).2.1.reply
      (Round168.Fixed.secondTrack tape K).2.1.reply)).1
```

## `captured_window`

Location: `lean/refine/AspisRR180Terminal.lean:128`.

Capturing a suffix preserves its label-window event.

```lean
theorem captured_window {O : Type} (labels : Fin Round174.B → State) (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State)
    (hit : suffixWindow labels (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
      (Round168.Fixed.secondTrack tape H).2.1.reply)).1) :
    suffixWindow labels
      (eval H (Round174.twoCallProgram tape (fun l r => Round87.capture (post l r)))).2.1
```

## `end_captured_log`

Location: `lean/refine/AspisRR180Terminal.lean:137`.

The captured end program retains the complete original campaign log.

```lean
theorem end_captured_log (coins : Fin Round168.coinCount) (f : Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
      (fun l r => Round87.capture (endSuffix f D l r)))).1 =
    (Round56.view (run H (Round168.campaign coins f D))).1
```

## `terminal_clean_score`

Location: `lean/refine/AspisRR180Terminal.lean:146`.

The actual charged terminal indicator is dominated by the clean suffix score.

```lean
theorem terminal_clean_score (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (f : Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State) :
    let K := complete (Round174.stagedTable coins salt labels) H
    (if Round170.chargedTerminal D iv Round168.Fixed.Q (run K (Round168.campaign coins f D))
      then (1:ℚ) else 0) ≤
    cleanSuffixScore labels iv Round168.Fixed.Q
      (eval K (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (endSuffix f D l r))))
```

## `cached_eval_domination`

Location: `lean/refine/AspisRR180Terminal.lean:166`.

Pointwise completed-oracle domination transports to a retained-table lazy mean.

```lean
theorem cached_eval_domination {O P : Type} (p : Program Bytes State O) (q : Program Bytes State P)
    (t : Table Bytes State) (score : View Bytes State O → ℚ) (test : View Bytes State P → ℚ)
    (dom : ∀ H, score (eval (complete t H) p) ≤ test (eval (complete t H) q)) :
    lazyMean p t score ≤ lazyMean q t test
```

## `terminal_product_domination`

Location: `lean/refine/AspisRR180Terminal.lean:178`.

The original terminal mass is dominated by the in-place clean product; no numerical product estimate is asserted.

```lean
theorem terminal_product_domination (coins : Fin Round168.coinCount)
    (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D) (Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          productMean coins salt labels (fun l r => Round87.capture (endSuffix f D l r))
            (fun p l m r z => cleanSuffixScore labels iv Round168.Fixed.Q (joinedSuffixView p l m r z)))
        else 0)
```

## `average_terminal_product_domination`

Location: `lean/refine/AspisRR180Terminal.lean:201`.

The same terminal domination holds under the honest-coin average.

```lean
theorem average_terminal_product_domination (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.averageMass (fun coins : Fin Round168.coinCount => Round168.campaign coins f D)
      (fun _ => Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          productMean coins salt labels (fun l r => Round87.capture (endSuffix f D l r))
            (fun p l m r z => cleanSuffixScore labels iv Round168.Fixed.Q (joinedSuffixView p l m r z)))
        else 0))
```

## `partial_of_oracle`

Location: `lean/refine/AspisRR180TreeClean.lean:14`.

A consistent distinct tree log with the named absent cells is partially fresh.

```lean
theorem partial_of_oracle (installed current : Table Bytes State) (H : Bytes → State)
    (tr : List (Bytes × State))
    (agree : ∀ input value, installed input = some value → H input = value)
    (consistent : ∀ e ∈ tr, e.2 = H e.1) (distinct : (tr.map Prod.fst).Nodup)
    (missing : ∀ input ∈ tr.map Prod.fst, installed input = none → current input = none) :
    PartialFresh installed current tr
```

## `fixed_leaf_coords`

Location: `lean/refine/AspisRR180TreeClean.lean:33`.

Injective salts separate fixed honest call and leaf coordinates.

```lean
theorem fixed_leaf_coords (salt : Fin Round168.Fixed.N → State)
    (good : Function.Injective salt) (a b : Fin 2) (i j : Nat)
    (hi : i < Round168.Fixed.L) (hj : j < Round168.Fixed.L)
    (same : fixedLeaf salt a i = fixedLeaf salt b j) : a = b ∧ i = j
```

## `clean_fixed_trees`

Location: `lean/refine/AspisRR180TreeClean.lean:46`.

Off local output collisions, injective salts give distinct inputs in and between the two honest trees.

```lean
theorem clean_fixed_trees (salt : Fin Round168.Fixed.N → State)
    (good : Function.Injective salt) (H : Bytes → State)
    (clean : ∀ x ∈ (perfect 18 0).inputs (fixedLeaf salt 0) H ++
        (perfect 18 0).inputs (fixedLeaf salt 1) H,
      ∀ y ∈ (perfect 18 0).inputs (fixedLeaf salt 0) H ++
        (perfect 18 0).inputs (fixedLeaf salt 1) H, H x = H y → x = y) :
    ((perfect 18 0).inputs (fixedLeaf salt 0) H).Nodup ∧
    ((perfect 18 0).inputs (fixedLeaf salt 1) H).Nodup ∧
    (∀ x ∈ (perfect 18 0).inputs (fixedLeaf salt 0) H,
      ∀ y ∈ (perfect 18 0).inputs (fixedLeaf salt 1) H, x ≠ y)
```

## `leaf_in_inputs`

Location: `lean/refine/AspisRR180TreeClean.lean:76`.

Every syntactic leaf occurrence is an issued tree input.

```lean
theorem leaf_in_inputs (a : Nat → Bytes) (H : Bytes → State) (tree : Round176.HashTree)
    (i : Nat) (mem : i ∈ tree.leaves) : a i ∈ tree.inputs a H
```

## `perfect_leaf_mem`

Location: `lean/refine/AspisRR180TreeClean.lean:86`.

Every position in the perfect-tree interval is a leaf.

```lean
theorem perfect_leaf_mem (n i j : Nat) (lo : i*2^n ≤ j) (hi : j < (i+1)*2^n) :
    j ∈ (perfect n i).leaves
```

## `openings_in_tree`

Location: `lean/refine/AspisRR180TreeClean.lean:100`.

Both opening replays are inputs of their own honest tree.

```lean
theorem openings_in_tree (salt : Fin Round168.Fixed.N → State) (a : Fin 2)
    (H : Bytes → State) (entry : Bytes × State)
    (mem : entry ∈ (eval H (openings (fixedLeaf salt a))).1) :
    entry.1 ∈ (perfect 18 0).inputs (fixedLeaf salt a) H
```

## Expanded named statements

`clean_phase_join` proves the original `CleanPhaseJoin` below. `InterleavedKernelTarget` remains open. These definitions are unchanged.

```lean
def threeTerm (W Q : Nat) : ℚ :=
  (W:ℚ)*524284/(2:ℚ)^256 + (Q:ℚ)*2/(2:ℚ)^256 + (Q:ℚ)*1048574/(2:ℚ)^256

/-- The suffix log is execution data, including every verifier read. -/
def suffixWindow (labels : Fin Round174.B → State) (log : List (Bytes × State)) : Prop :=
  ∃ j input answer, (input,answer) ∈ log ∧ Round56.SuppliedLabel input (labels j)

/-- Keep the original Collision exclusion on the full chronological log.
The captured suffix supplies precisely the window-tested reads. -/
def cleanSuffixScore {O : Type} (labels : Fin Round174.B → State) (iv : State) (Q : Nat)
    (v : View Bytes State (View Bytes State O)) : ℚ :=
  if ¬ BinCombinedMerkleCollision.Coll iv Q v ∧ suffixWindow labels v.2.1 then 1 else 0

def joinedSuffixView {O : Type} (p : View Bytes State Public) (l : View Bytes State State)
    (m : View Bytes State Unit) (r : View Bytes State State)
    (z : View Bytes State (View Bytes State O)) : View Bytes State (View Bytes State O) :=
  (p.1 ++ l.1 ++ m.1 ++ r.1 ++ z.1,z.2)

/-- OPEN target, not a theorem premise: insert both in-place tree indicators
from the original clean branch, with every intervening cache retained.
No theorem in this round assumes or consumes this proposition. -/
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

/-- OPEN target, not a theorem premise: the complete interleaved kernel join.
The suffix is universally quantified; only the named quantitative budgets
occur as preconditions. The noninjective-salt branch contributes zero.
No theorem in this round assumes or consumes this proposition. -/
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
