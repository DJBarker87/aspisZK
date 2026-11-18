# Round 96 theorem statements and scope

All declarations are conditional authored operational-model mathematics. No Rust/emission refinement, probability law, or endpoint is claimed. The complete definitions are in the five new source files; in particular OwnerAt, selectOwner and the publication/selection antecedents must not be read as discharged obligation-8 conclusions.

## candidate_positions

`AspisRR96CandidatePositions.lean:22`. All 22 terminal Available' clauses for ANY supplied accepted Candidate and ANY supplied completed instance in that candidate call. Generalizes the existential Round91 witness; no prior-cut conclusion.

```lean
theorem candidate_positions (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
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
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
      ∀ (id : CommitmentId) (t : Tree),
        Round56.Instance v id t (committedRoot p kind) → Covered' z q kind id
```

## matched_selection

`AspisRR96MatchedSelector.lean:23`. For the matched branch at an actual experiment cut, accepted literal input/root agreement and prior drawn publication derive selector success and a completed instance. Does not establish the branch for every accepted chain.

```lean
theorem matched_selection (H : Bytes → State) (x0 : Public) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round89.HonestRunsClassified code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round56.Collision iv Q z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H T [] [],
      inputRoot f.address = some (committedRoot p kind,kind) →
      (∃ w ∈ f.beforeCalls, committedRoot p kind ∈ (Round47.drawn w.publicInput w.history w.call).roots) →
      ∃ s, selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s ∧
        selector (f.beforeCalls.map Round57.invocationData) f.address = some (s,kind) ∧
        OwnerAt (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) s
```

## indexed_selected_coverage

`AspisRR96MatchedSelector.lean:68`. For a successful selection at an actual paid index: all22 prior clauses and the exact rawChoice legality/subset statement, with paid family cardinality <= Q_H+Q_S+1. Does not prove that every accepted reused candidate reaches one of these selected paid slots.

```lean
theorem indexed_selected_coverage (H : Bytes → State) (iv : State) (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    (eval H (VisitTrace.erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ i f, (Round75.paid H T)[i]? = some f → ∀ s : Selection,
      selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s →
      i ∈ Round75.family H T ∧ (Round75.family H T).card ≤ Q_H + Q_S + 1 ∧
      (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
        (index q kind pos.val)) ∧
      rawChoice q ∈ AspisRR.RootCoverage.choices 22 ∧
        rawChoice q ⊆ Round73.opened f (s.2.1,kind)
```

## ownerAt_calls

`AspisRR96PriorCoverage.lean:19`. Lifts selector data to the exact prior Invocation, preserving completion instance.

```lean
theorem ownerAt_calls (before : List (Invocation SRun)) (root : State) (s : Selection)
    (owner : OwnerAt (before.map Round57.invocationData) root s) :
    ∃ v, before[s.1]? = some v ∧
      root ∈ (Round47.drawn v.publicInput v.history v.call).roots ∧
      Round56.Instance v s.2.1 s.2.2 root
```

## selected_call_unique

`AspisRR96PriorCoverage.lean:38`. The selected INSTANCE has only one carrying call occurrence under InstancePerCall. Does not prove that arbitrary equal roots have equal instances.

```lean
theorem selected_call_unique (before after : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (before ++ after)) (root : State) (s : Selection)
    (owner : OwnerAt (before.map Round57.invocationData) root s) :
    ∀ j w, (before ++ after)[j]? = some w →
      Round95.Carries w.call.privateRun s.2.1 → j = s.1
```

## selected_prior

`AspisRR96PriorCoverage.lean:54`. For a successful selected owner at an actual experiment cut: exact inventory equality, all22 prior Available', legal raw choice and subset of Round73.opened.

```lean
theorem selected_prior (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∀ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v →
    ∀ f ∈ Round72.cuts H T [] [], ∀ s : Selection,
      selectOwner (f.beforeCalls.map Round57.invocationData) (committedRoot p kind) = some s →
      Round69.openedPositions f.beforeCalls f.beforeCalls.length s.2.1 =
        Round69.openedPositions z.2.2.2 z.2.2.2.length s.2.1 ∧
      (∀ pos : Fin 22, Round69.Available' f.beforeCalls f.beforeCalls.length s.2.1
        (index q kind pos.val)) ∧
      Round70.choice q ∈ AspisRR.RootCoverage.choices 22 ∧
        Round70.choice q ⊆ Round73.opened f (s.2.1,kind)
```

## instance_carries

`AspisRR96PriorInventory.lean:16`. A literal completion marker carries its instance.

```lean
theorem instance_carries (v : Invocation SRun) (id : CommitmentId) (t : Tree) (root : State)
    (inst : Round56.Instance v id t root) : Round95.Carries v.call.privateRun id
```

## visible_carries

`AspisRR96PriorInventory.lean:23`. An exact visible opening carries its instance in its own structured call, using visible_save.

```lean
theorem visible_carries (v : Invocation SRun) (l : Leaf)
    (structured : Round68.RunSavesStructured v.call.privateRun)
    (visible : Round56.Visible v l) : Round95.Carries v.call.privateRun l.instanceId
```

## inventory_eq

`AspisRR96PriorInventory.lean:32`. For a carrying occurrence in the prefix, the exact revealed-position inventory equals the terminal inventory under InstancePerCall and structured saves.

```lean
theorem inventory_eq (before after : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (before ++ after))
    (structured : ∀ w ∈ before ++ after, Round68.RunSavesStructured w.call.privateRun)
    (i : Nat) (v : Invocation SRun) (id : CommitmentId)
    (hit : before[i]? = some v) (owner : Round95.Carries v.call.privateRun id) :
    Round69.openedPositions before before.length id =
      Round69.openedPositions (before ++ after) (before ++ after).length id
```

## prior_available

`AspisRR96PriorInventory.lean:58`. Transfers all 22 terminal Available' clauses for that instance to the prefix.

```lean
theorem prior_available (before after : List (Invocation SRun))
    (fresh : Round95.InstancePerCall (before ++ after))
    (structured : ∀ w ∈ before ++ after, Round68.RunSavesStructured w.call.privateRun)
    (i : Nat) (v : Invocation SRun) (id : CommitmentId)
    (hit : before[i]? = some v) (owner : Round95.Carries v.call.privateRun id)
    (q : Fin 22 → Fin 262144) (kind : Nat)
    (terminal : ∀ pos : Fin 22, Round69.Available' (before ++ after) (before ++ after).length id
      (OraclePortSelectedDraft.index q kind pos.val)) :
    ∀ pos : Fin 22, Round69.Available' before before.length id
      (OraclePortSelectedDraft.index q kind pos.val)
```

## selectOwner_spec

`AspisRR96Selector.lean:47`. Extracts the completed owner from a successful selector result. Does not prove success.

```lean
theorem selectOwner_spec (past : Past) (root : State) (s : Selection)
    (selected : selectOwner past root = some s) : OwnerAt past root s
```

## selectOwner_exists

`AspisRR96Selector.lean:57`. A completed prefix owner makes the selector succeed. Does not establish publication.

```lean
theorem selectOwner_exists (past : Past) (root : State)
    (owner : ∃ s, OwnerAt past root s) :
    ∃ s, selectOwner past root = some s ∧ OwnerAt past root s
```

## inputRoot_target

`AspisRR96Selector.lean:64`. Each parsed input root is one of the existing five literal collision targets. Does not connect this parser to the accepted producing chain.

```lean
theorem inputRoot_target (a : Bytes) (root : State) (kind : Nat)
    (parsed : inputRoot a = some (root,kind)) :
    ∃ target : Fin 5, BinRawByteCollisionTargets.pred target a = some root
```

## selector_pre_answer

`AspisRR96Selector.lean:90`. The selector depends only on input bytes and completed-call data, excluding answer, beforeLog and Invocation.after.

```lean
theorem selector_pre_answer (f g : Round72.QueryCut)
    (input : f.address = g.address)
    (past : f.beforeCalls.map Round57.invocationData = g.beforeCalls.map Round57.invocationData) :
    selector (f.beforeCalls.map Round57.invocationData) f.address =
      selector (g.beforeCalls.map Round57.invocationData) g.address
```
