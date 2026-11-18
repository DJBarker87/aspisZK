# Round 86 exhaustive consumer re-check

Compiled declaration census: `rr-r86-census-2`, 589 theorem constants in namespaces Round62–Round85; 21 have a transitive definition/type/proof dependency on `Round54.RootsBuilt`. All round62–85 source modules are explicitly imported. The traversal follows authored RR declarations and private RR helpers; older PVSim/Mathlib/emission modules cannot reference the later Round54 declaration. No private theorem declarations occur in those accepted sources. Generated theorem constants were included in the scan.

“Re-proved” below means the corrected H2′/H3′/H4′/classified statement, not the old premise supplied by a caller. Concrete old positive guards transport forwards by the compiled old-to-new lemmas. Negative results were proved directly from retained clauses. The first-leaf recheck is stronger: it omits the unnecessary firstness antecedent. No old-to-new implication is used backwards. Old toy guards are retained as diagnostics; none counts as the joint real-source-call satisfier required for round87.

“Needs rework” means the theorem has NOT been re-established after replacing the premise. It does not mean its corrected statement has been refuted. The shared missing step is owning-build coverage for an arbitrary root from the unchanged all-query observer. The correction supplies only completed-root coverage.

| Accepted theorem / source | Corrected status / evidence |
| --- | --- |
| `Round62.accepted_recovery_residual` / AspisRR62RecoveryResidual.lean:41 | Needs rework: arbitrary drawn-answer → owning completed build is no longer available; dependent accepted-root alignment/association chain must be reconstructed. |
| `Round64.accepted_first_definer_cases` / AspisRR64MissingLabelSHA2.lean:163 | Needs rework: arbitrary drawn-answer → owning completed build is no longer available; dependent accepted-root alignment/association chain must be reconstructed. |
| `Round65.accepted_all_labels` / AspisRR65AllOpeningCoverage.lean:58 | Needs rework: arbitrary drawn-answer → owning completed build is no longer available; dependent accepted-root alignment/association chain must be reconstructed. |
| `Round67.observer_code_wellformed` / AspisRR67DuplicateHonestLeaf.lean:106 | Re-proved: `observer_code_wellformed_corrected`, AspisRR86ConsumerRecheck.lean:36. |
| `Round68.honest_satisfier` / AspisRR68SavesStructured.lean:48 | Re-proved: `empty_h3_corrected`, AspisRR86ConsumerRecheck.lean:40. |
| `Round69.accepted_positions` / AspisRR69AcceptedPositions.lean:31 | Needs rework: arbitrary drawn-answer → owning completed build is no longer available; dependent accepted-root alignment/association chain must be reconstructed. |
| `Round70.accepted_carrier` / AspisRR70AcceptedCarrier.lean:20 | Needs rework: arbitrary drawn-answer → owning completed build is no longer available; dependent accepted-root alignment/association chain must be reconstructed. |
| `Round71.accepted_cap` / AspisRR71AcceptedCap.lean:20 | Needs rework: arbitrary drawn-answer → owning completed build is no longer available; dependent accepted-root alignment/association chain must be reconstructed. |
| `Round76.old_honest_allows` / AspisRR76PrefixSourceStop.lean:77 | Re-proved: `old_honest_allows_corrected`, AspisRR86ConsumerRecheck.lean:43. |
| `Round77.chained_satisfier` / AspisRR77ChainedGuard.lean:117 | Re-proved: `chained_satisfier_corrected`, AspisRR86ConsumerRecheck.lean:47. |
| `Round77.queried_or_collision` / AspisRR77QueriedOrCollision.lean:23 | Re-proved: `queried_or_collision_corrected`, AspisRR86ConsumerRecheck.lean:110. |
| `Round77.unprefixed_violator` / AspisRR77TranscriptChained.lean:92 | Re-proved: `unprefixed_violator_corrected`, AspisRR86ConsumerRecheck.lean:51. |
| `Round80.honest_predicate_does_not_supply_independence` / AspisRR80DescentAudit.lean:122 | Re-proved: `independence_diagnostic_corrected`, AspisRR86ConsumerRecheck.lean:58. |
| `Round81.opening_honest` / AspisRR81HonestChildAudit.lean:27 | Re-proved: `opening_honest_corrected`, AspisRR86ConsumerRecheck.lean:64. |
| `Round82.classification_alone_insufficient` / AspisRR82ReadClassificationAudit.lean:99 | Re-proved: `classification_alone_insufficient_corrected`, AspisRR86ConsumerRecheck.lean:80. |
| `Round82.ghost_not_h4` / AspisRR82ReadClassificationAudit.lean:48 | Re-proved: `ghost_not_h4_corrected`, AspisRR86ConsumerRecheck.lean:68. |
| `Round83.prefix_h4` / AspisRR83FrameOverlap.lean:36 | Re-proved: `prefix_h4_corrected`, AspisRR86ConsumerRecheck.lean:89. |
| `Round84.first_leaf_own_tree` / AspisRR84HonestRunsClassified.lean:98 | Re-proved: `first_leaf_own_tree_corrected`, AspisRR86CompletedRoots.lean:85. |
| `Round84.nonempty_satisfier` / AspisRR84HonestRunsClassified.lean:137 | Re-proved: `nonempty_satisfier_corrected`, AspisRR86ConsumerRecheck.lean:97. |
| `Round84.opening_violator` / AspisRR84HonestRunsClassified.lean:121 | Re-proved: `opening_violator_corrected`, AspisRR86ConsumerRecheck.lean:100. |
| `Round84.retained_h4` / AspisRR84HonestRunsClassified.lean:64 | Re-proved: `retained_h4_corrected`, AspisRR86ConsumerRecheck.lean:93. |

## Complete old consumer statements and dependency paths

### AspisRR.Round62.accepted_recovery_residual

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR62RecoveryResidual.lean:41

```lean
theorem accepted_recovery_residual (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      (Round56.Collision iv Q z ∨
        ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
            l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
            Round56.LeafRead z v j t l ∧
            ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
            ((∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
              Round56.MissingAt z v id t (committedRoot p kind) ∨
              ((∀ root, l.label ∉ labels (scan H T) (scan H T).length id root) ∧
                ¬ Round56.SuppliedLabel z.2.1.1.forgery.stored l.label))) ∧
          (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
          (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z))
```

Dependency: `AspisRR.Round62.accepted_recovery_residual -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round64.accepted_first_definer_cases

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR64MissingLabelSHA2.lean:163

```lean
theorem accepted_first_definer_cases (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      (Round56.Collision iv Q z ∨
        ∃ (id : CommitmentId) (t : Tree) (done rootEvent : Nat) (b : TreeBuild 18),
          v.call.privateRun.eventAt done = some (.treeBuilt id t 18 rootEvent (committedRoot p kind)) ∧
          b.event = rootEvent ∧ b.root = committedRoot p kind ∧
          b.valid v.publicInput v.history v.call.privateRun id t (committedRoot p kind) 0 ∧
          (∀ pos, pos < 22 → ∃ j l, l.instanceId = id ∧ l.root = committedRoot p kind ∧
            l.address = leaf p kind pos ∧ (j,l) ∈ b.leaves ∧
            Round56.LeafRead z v j t l ∧
            ClassifiedLeaf x0 (scan H T) z v id t (leaf p kind pos) ∧
            (Round56.ReuseAt z id (leaf p kind pos) ∨
              Round56.OutsideAt z v id t (leaf p kind pos) ∨
              (∃ root, l.label ∈ labels (scan H T) (scan H T).length id root) ∨
              MissingLabelSHA2 D z)) ∧
          (∀ pos, pos < 22 → Round56.ReuseAt z id (leaf p kind pos) → Round56.Reuse D z) ∧
          (∀ pos, pos < 22 → Round56.OutsideAt z v id t (leaf p kind pos) → Round56.Outside D z))
```

Dependency: `AspisRR.Round64.accepted_first_definer_cases -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round65.accepted_all_labels

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR65AllOpeningCoverage.lean:58

```lean
theorem accepted_all_labels (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round56.Reuse D z → ¬ Round56.Outside D z →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun)
      (id : CommitmentId) (t : Tree),
      Round56.Candidate D z p q kind k v ∧
      Round56.Instance v id t (committedRoot p kind) ∧
      ∀ pos : Fin 22, ∃ j l, Round56.LeafRead z v j t l ∧
        l.instanceId = id ∧ l.root = committedRoot p kind ∧
        l.address = leaf p kind pos.val ∧
        ∃ root, l.label ∈ labels (scan H T) (scan H T).length id root
```

Dependency: `AspisRR.Round65.accepted_all_labels -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round67.observer_code_wellformed

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR67DuplicateHonestLeaf.lean:106

```lean
theorem observer_code_wellformed (l : Leaf) :
    Round54.HonestCodeWellFormed2 (observerCode l)
```

Dependency: `AspisRR.Round67.observer_code_wellformed -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round68.honest_satisfier

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR68SavesStructured.lean:48

```lean
theorem honest_satisfier : HonestCodeWellFormed3 Round49.emptyCode
```

Dependency: `AspisRR.Round68.honest_satisfier -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round69.accepted_positions

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR69AcceptedPositions.lean:31

```lean
theorem accepted_positions (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round68.HonestCodeWellFormed3 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      ∃ (id : CommitmentId) (t : Tree),
        Round56.Instance v id t (committedRoot p kind) ∧ Covered' z q kind id
```

Dependency: `AspisRR.Round69.accepted_positions -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round70.accepted_carrier

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR70AcceptedCarrier.lean:20

```lean
theorem accepted_carrier (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round68.HonestCodeWellFormed3 code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      ∃ (id : CommitmentId) (t : Tree),
        Round56.Instance v id t (committedRoot p kind) ∧
          choice q ∈ covered 22 (pullback kind
            (Round69.openedPositions z.2.2.2 z.2.2.2.length id))
```

Dependency: `AspisRR.Round70.accepted_carrier -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round71.accepted_cap

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR71AcceptedCap.lean:20

```lean
theorem accepted_cap (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round68.HonestCodeWellFormed3 code)
    (sourceBudget : SourceOpeningBudget code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      ∃ (id : CommitmentId) (t : Tree),
        Round56.Instance v id t (committedRoot p kind) ∧
          Round70.choice q ∈ covered 22 (Round70.pullback kind
            (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) ∧
      (Round70.pullback kind (Round69.openedPositions z.2.2.2 z.2.2.2.length id)).card ≤
        264 * Round71.k z.2.2.2 z.2.2.2.length id ∧
      ((covered 22 (Round70.pullback kind
        (Round69.openedPositions z.2.2.2 z.2.2.2.length id))).card : ℚ) /
        (choices (Pos := Round70.Raw) 22).card ≤
          Round44.coverage (Round71.k z.2.2.2 z.2.2.2.length id)
```

Dependency: `AspisRR.Round71.accepted_cap -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round76.old_honest_allows

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR76PrefixSourceStop.lean:77

```lean
theorem old_honest_allows (s : State) :
    Round68.HonestCodeWellFormed3 (unprefixedCode s)
```

Dependency: `AspisRR.Round76.old_honest_allows -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round77.chained_satisfier

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR77ChainedGuard.lean:117

```lean
theorem chained_satisfier (c1 : State) (payload : Nat → Bytes) :
    HonestCodeWellFormed4 (chainedCode c1 payload)
```

Dependency: `AspisRR.Round77.chained_satisfier -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round77.queried_or_collision

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR77QueriedOrCollision.lean:23

```lean
theorem queried_or_collision (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (honest : HonestCodeWellFormed4 code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let r := eval H (VisitTrace.erase T)
    (∀ K, FS.firstReads (fun _ => none) (eval K (VisitTrace.erase T)).1 ≤ Q) →
    r.2.2 = true →
    ∀ (v : Invocation SRun), v ∈ (VisitTrace.run H T).2.2.2 →
    ∀ (d : Nat), d < 8 → ∀ (i : Nat) (answer : State),
      v.call.log[i]? = some (actualQueryInput D H r.2.1.forgery d,answer) →
      r.2.1.forgery.statement ∈ r.2.1.queried ∨ BinCombinedMerkleCollision.Coll iv Q r
```

Dependency: `AspisRR.Round77.queried_or_collision -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round77.unprefixed_violator

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR77TranscriptChained.lean:92

```lean
theorem unprefixed_violator (x : Public) (s : State) :
    ¬ HonestCodeWellFormed4 (Round76.unprefixedCode s)
```

Dependency: `AspisRR.Round77.unprefixed_violator -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round80.honest_predicate_does_not_supply_independence

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR80DescentAudit.lean:122

```lean
theorem honest_predicate_does_not_supply_independence :
    Round77.HonestCodeWellFormed4 Round49.emptyCode ∧
      ¬ SamplerProverIndependent (id : Bool → Bool) id
```

Dependency: `AspisRR.Round80.honest_predicate_does_not_supply_independence -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round81.opening_honest

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR81HonestChildAudit.lean:27

```lean
theorem opening_honest (l : Leaf) : Round77.HonestCodeWellFormed4 (openingCode l)
```

Dependency: `AspisRR.Round81.opening_honest -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round82.classification_alone_insufficient

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR82ReadClassificationAudit.lean:99

```lean
theorem classification_alone_insufficient {Kind : Type} (x : Public) (l : Leaf)
    (R : Public → History → JointCall SRun → List (Bytes × State) →
      Nat → Bytes → State → Kind → Prop) :
    ¬ (∀ code : Unit → Public → History → Program Bytes State (JointCall SRun),
      EveryReadExactlyOne code R → Round77.HonestCodeWellFormed4 code)
```

Dependency: `AspisRR.Round82.classification_alone_insufficient -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round82.ghost_not_h4

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR82ReadClassificationAudit.lean:48

```lean
theorem ghost_not_h4 (x : Public) (l : Leaf) :
    ¬ Round77.HonestCodeWellFormed4 (ghostCode l)
```

Dependency: `AspisRR.Round82.ghost_not_h4 -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round83.prefix_h4

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR83FrameOverlap.lean:36

```lean
theorem prefix_h4 (root : State) :
    Round77.HonestCodeWellFormed4 (prefixCode root)
```

Dependency: `AspisRR.Round83.prefix_h4 -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round84.first_leaf_own_tree

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR84HonestRunsClassified.lean:98

```lean
theorem first_leaf_own_tree {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestRunsClassified code) (seed : Seed) (x : Public) (h : History)
    (H : Bytes → State) (i : Nat) (t : Tree) (target : Leaf) (v : State)
    (width : SourceLeaf t target)
    (read : (eval (complete h.table H) (code seed x h)).1[i]? =
      some (target.address,v))
    (_first : ∀ q ∈ (eval (complete h.table H) (code seed x h)).1.take i,
      q.1 ≠ target.address) :
    let r := (eval (complete h.table H) (code seed x h)).2.privateRun
    ∃ (ownTree : Tree) (ownLeaf : Leaf) (n : Nat) (b : TreeBuild n) (done : Nat),
      SourceLeaf ownTree ownLeaf ∧ target.address = ownLeaf.address ∧ v = ownLeaf.label ∧
      Round49.Saved r ownTree ownLeaf ∧ b.root = ownLeaf.root ∧
      b.valid x h r ownLeaf.instanceId ownTree ownLeaf.root 0 ∧ b.event < done ∧
      r.eventAt done = some (.treeBuilt ownLeaf.instanceId ownTree n b.event ownLeaf.root) ∧
      ∃ j, (j,ownLeaf) ∈ b.leaves
```

Dependency: `AspisRR.Round84.first_leaf_own_tree -> AspisRR.Round84.HonestRunsClassified -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round84.nonempty_satisfier

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR84HonestRunsClassified.lean:137

```lean
theorem nonempty_satisfier : HonestRunsClassified satisfierCode
```

Dependency: `AspisRR.Round84.nonempty_satisfier -> AspisRR.Round84.HonestRunsClassified -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round84.opening_violator

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR84HonestRunsClassified.lean:121

```lean
theorem opening_violator (x : Public) (t : Tree) (l : Leaf) (width : SourceLeaf t l) :
    Round77.HonestCodeWellFormed4 (Round81.openingCode l) ∧
      ¬ HonestRunsClassified (Round81.openingCode l)
```

Dependency: `AspisRR.Round84.opening_violator -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

### AspisRR.Round84.retained_h4

/Users/dominic/ZK/.worktrees/rr-lean/docs/research/future-version/lean/refine/AspisRR84HonestRunsClassified.lean:64

```lean
theorem retained_h4 {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestRunsClassified code) : Round77.HonestCodeWellFormed4 code
```

Dependency: `AspisRR.Round84.retained_h4 -> AspisRR.Round84.HonestRunsClassified -> AspisRR.Round77.HonestCodeWellFormed4 -> AspisRR.Round68.HonestCodeWellFormed3 -> AspisRR.Round54.HonestCodeWellFormed2 -> AspisRR.Round54.RootsBuilt`.

