# Round 170 theorem statements

All declarations below are model results in `AspisRR.Round170`. Full hypotheses are shown; proof bodies remain in the linked source files.

## `hashed_input_collision_included`

[AspisRR170Collision.lean:19](../lean/refine/AspisRR170Collision.lean#L19)

```lean
theorem hashed_input_collision_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q : Nat) (H : Bytes → State)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (hit : HashedInputCollision H (run H T).1) :
    Round56.Collision iv Q (run H T)
```

## `noninjective_answers_included`

[AspisRR170Collision.lean:34](../lean/refine/AspisRR170Collision.lean#L34)

```lean
theorem noninjective_answers_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (H : Bytes → State) (address : Fin N → Bytes)
    (distinct : Function.Injective address)
    (issued : ∀ i, (address i,H (address i)) ∈ (run H T).1)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (hit : ¬ Function.Injective (fun i => H (address i))) :
    Round56.Collision iv Q (run H T)
```

## `duplicate_included_collision`

[AspisRR170Collision.lean:54](../lean/refine/AspisRR170Collision.lean#L54)

```lean
theorem duplicate_included_collision (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (address : Fin N → Bytes)
    (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (H : Bytes → State)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (hit : Round67.DuplicateHonestLeaf (run H T)) :
    Round56.Collision iv Q (run H T)
```

## `duplicate_mass_one_collision`

[AspisRR170Collision.lean:77](../lean/refine/AspisRR170Collision.lean#L77)

```lean
theorem duplicate_mass_one_collision (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (address : Fin N → Bytes)
    (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (budget : ∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    Round154.mass T Round67.DuplicateHonestLeaf ≤ Round159.collisionEps Q
```

## `parent_alias_included`

[AspisRR170Collision.lean:96](../lean/refine/AspisRR170Collision.lean#L96)

```lean
theorem parent_alias_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q : Nat) (H : Bytes → State) (a b : Bytes)
    (ha : Read (run H T).1 a) (hb : Read (run H T).1 b) (different : a ≠ b)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (same : Fixed.nodeAddress (H a) 0 = Fixed.nodeAddress (H b) 0) :
    Round56.Collision iv Q (run H T)
```

## `indexed_leaf_issued`

[AspisRR170CampaignCollision.lean:19](../lean/refine/AspisRR170CampaignCollision.lean#L19)

```lean
theorem indexed_leaf_issued (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i j : Nat) (bound : j < 2^n) :
    (Round163Core.indexedAddress σ b (2^n*i+j),
      H (Round163Core.indexedAddress σ b (2^n*i+j))) ∈
        Round163Core.indexedLog σ b H n i
```

## `campaign_leaf_issued`

[AspisRR170CampaignCollision.lean:47](../lean/refine/AspisRR170CampaignCollision.lean#L47)

```lean
theorem campaign_leaf_issued (t : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (j : Nat) (bound : j < Round168.Fixed.L) :
    let a := Round168.Fixed.indexedAddress t (Round156.base 0) H j
    (a,H a) ∈ (run H (Round168.Fixed.campaign t f D)).1
```

## `campaign_alias_paid`

[AspisRR170CampaignCollision.lean:69](../lean/refine/AspisRR170CampaignCollision.lean#L69)

```lean
theorem campaign_alias_paid (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (good : Function.Injective salt)
    (H : Bytes → State) (f : OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) :
    let K := Round169.zeroLeafOracle coins salt H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round56.Collision iv Round168.Fixed.Q (run K (Round168.Fixed.campaign t f D))
```

## `campaign_noninjective_salt_paid`

[AspisRR170CampaignCollision.lean:109](../lean/refine/AspisRR170CampaignCollision.lean#L109)

```lean
theorem campaign_noninjective_salt_paid (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (H : Bytes → State)
    (bad : ¬ Function.Injective salt) (f : OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) :
    let K := complete (Round102.install (Round168.address coins) salt emptyTable) H
    Round56.Collision iv Round168.Fixed.Q
      (run K (Round168.campaign coins f D))
```

## `charges_disjoint`

[AspisRR170Partition.lean:26](../lean/refine/AspisRR170Partition.lean#L26)

```lean
theorem charges_disjoint (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (z : Round56.Observation) :
    ¬ (Round56.Collision iv Q z ∧ chargedTerminal D iv Q z) ∧
    ¬ (Round56.Collision iv Q z ∧ chargedOutside D iv Q z) ∧
    ¬ (chargedTerminal D iv Q z ∧ chargedOutside D iv Q z)
```

## `events_charged_once`

[AspisRR170Partition.lean:35](../lean/refine/AspisRR170Partition.lean#L35)

```lean
theorem events_charged_once (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord) (H : Bytes → State)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    let z := run H T
    ((Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round164.TerminalArm D z ∨ Round80.Outside2 D z) ↔
      (Round56.Collision iv Q z ∨ chargedTerminal D iv Q z ∨ chargedOutside D iv Q z)) ∧
    (if Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round164.TerminalArm D z ∨ Round80.Outside2 D z then (1:ℚ) else 0) =
      (if Round56.Collision iv Q z then 1 else 0) +
      (if chargedTerminal D iv Q z then 1 else 0) +
      (if chargedOutside D iv Q z then 1 else 0)
```

## `mass_charged_once`

[AspisRR170Partition.lean:60](../lean/refine/AspisRR170Partition.lean#L60)

```lean
theorem mass_charged_once (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (budget : ∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    mass T (fun z => Round56.Collision iv Q z ∨ Round67.DuplicateHonestLeaf z ∨
      Round164.TerminalArm D z ∨ Round80.Outside2 D z) =
      mass T (Round56.Collision iv Q) + mass T (chargedTerminal D iv Q) +
      mass T (chargedOutside D iv Q)
```

## `parent_left_window`

[AspisRR170Frontier.lean:23](../lean/refine/AspisRR170Frontier.lean#L23)

```lean
theorem parent_left_window (left right : State) :
    Round56.SuppliedLabel (Fixed.nodeAddress left right) left
```

## `cached_frontier`

[AspisRR170Frontier.lean:33](../lean/refine/AspisRR170Frontier.lean#L33)

```lean
theorem cached_frontier (addresses : List Bytes) (t : Table Bytes State)
    (H : Bytes → State) (cached : ∀ a ∈ addresses, t a = some (H a))
    (score : View Bytes State Unit → ℚ) :
    lazyMean (readFrontier addresses) t score =
      score (addresses.map (fun a => (a,H a)),())
```

## `finite_fresh_roots`

[AspisRR170Frontier.lean:46](../lean/refine/AspisRR170Frontier.lean#L46)

```lean
theorem finite_fresh_roots (R : Nat) (address : Fin R → Bytes)
    (distinct : Function.Injective address) (score : List State → ℚ) :
    lazyMean (readFrontier (List.ofFn address)) emptyTable (fun r => score (r.1.map Prod.snd)) =
      mean (fun roots : Fin R → State => score (List.ofFn roots))
```

## `frontier_write_shape`

[AspisRR170Frontier.lean:66](../lean/refine/AspisRR170Frontier.lean#L66)

```lean
theorem frontier_write_shape (R : Nat) (address : Fin R → Bytes)
    (left right : Fin R → State) (shape : ParentFrontier address left right)
    (H : Bytes → State) (entry : Bytes × State)
    (mem : entry ∈ (eval H (readFrontier (List.ofFn address))).1) :
    ∃ i, Round56.SuppliedLabel entry.1 (left i)
```

## `finite_frontier_terminal_boundary`

[AspisRR170Frontier.lean:80](../lean/refine/AspisRR170Frontier.lean#L80)

```lean
theorem finite_frontier_terminal_boundary {O : Type} (R : Nat)
    (address : Fin R → Bytes) (left right : Fin R → State)
    (shape : ParentFrontier address left right) (distinct : Function.Injective address)
    (p : List State → Program Bytes State O)
    (score : List State → View Bytes State (Option O) → ℚ) :
    let danger := fun input => ∃ i, Round56.SuppliedLabel input (left i)
    lazyMean (readFrontier (List.ofFn address)) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p (r.1.map Prod.snd)))
        (Round167.cacheWrites r.1 emptyTable) (score (r.1.map Prod.snd))) =
      mean (fun roots : Fin R → State =>
        lazyMean (Round167.stopBefore danger (p (List.ofFn roots))) emptyTable
          (score (List.ofFn roots)))
```

## `RR_end_collision_partition`

[AspisRR170End.lean:18](../lean/refine/AspisRR170End.lean#L18)

```lean
theorem RR_end_collision_partition (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (eps_terminal eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    Round160.FreshSaltInventory T N address coord →
    mass T (chargedTerminal D iv Q) ≤ eps_terminal → OutsideTarget T D eps_outside →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
      ((Q_H + Q_S + 1111 : Nat) : ℚ) *
        ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q + eps_outside
```

## `tree_write_shape`

[AspisRR170TreeBoundary.lean:31](../lean/refine/AspisRR170TreeBoundary.lean#L31)

```lean
theorem tree_write_shape (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog σ b H n i) :
    ∃ label ∈ treeGuards σ b H n i, Round56.SuppliedLabel entry.1 label
```

## `tree_guards_length`

[AspisRR170TreeBoundary.lean:59](../lean/refine/AspisRR170TreeBoundary.lean#L59)

```lean
theorem tree_guards_length (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i : Nat) : (treeGuards σ b H n i).length = Round89.cellCount n
```

## `tree_terminal_cache`

[AspisRR170TreeBoundary.lean:67](../lean/refine/AspisRR170TreeBoundary.lean#L67)

```lean
theorem tree_terminal_cache {O : Type} (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n i : Nat) (base : Table Bytes State)
    (p : Program Bytes State O) (score : View Bytes State (Option O) → ℚ) :
    let danger := fun input => ∃ label ∈ treeGuards σ b H n i,
      Round56.SuppliedLabel input label
    lazyMean (Round167.stopBefore danger p)
      (Round167.cacheWrites (Round163Core.indexedLog σ b H n i) base) score =
    lazyMean (Round167.stopBefore danger p) base score
```

## `round168_tree_grammar`

[AspisRR170TreeBoundary.lean:81](../lean/refine/AspisRR170TreeBoundary.lean#L81)

```lean
theorem round168_tree_grammar (t : Nat → State) (h : History) (b : Leaf) (n i : Nat) :
    HonestTreeGrammar (Round168.Fixed.salts t h) b n i
      (Round163Core.indexedProgram (Round168.Fixed.salts t h) b n i)
```

## `round168_reply_factorization`

[AspisRR170TreeBoundary.lean:87](../lean/refine/AspisRR170TreeBoundary.lean#L87)

```lean
theorem round168_reply_factorization (t : Nat → State) (H : Bytes → State) :
    (Round168.Fixed.firstTrack t H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue t (Round156.base 0) H 18 0)) ∧
    (Round168.Fixed.secondTrack t H).2.1.reply =
      some (Round155.proofInput Round155.fixedPublic
        (Round168.Fixed.indexedValue t (Round156.base 1) H 18 0))
```

## `equal_saved_labels_included`

[AspisRR170TreeBoundary.lean:100](../lean/refine/AspisRR170TreeBoundary.lean#L100)

```lean
theorem equal_saved_labels_included (T : Trace SRun (Outcome × Bool))
    (iv : State) (Q N : Nat) (address : Fin N → Bytes)
    (coord : Fin N → CommitmentId × Tree × Nat)
    (source : Round160.FreshSaltInventory T N address coord)
    (H : Bytes → State) (t u : Tree) (l m : Leaf)
    (savedL : Round67.HonestSave (run H T).2.2.2 t l)
    (savedM : Round67.HonestSave (run H T).2.2.2 u m)
    (different : Round67.coordinate t l ≠ Round67.coordinate u m)
    (readL : (l.address,l.label) ∈ (run H T).1)
    (readM : (m.address,m.label) ∈ (run H T).1)
    (same : l.label = m.label)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    Round56.Collision iv Q (run H T)
```
