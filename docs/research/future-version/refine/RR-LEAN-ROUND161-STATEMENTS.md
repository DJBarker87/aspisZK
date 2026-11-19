# Round 161 — full new statements

All results are model theorems. No emitted function or real-client attachment is established.
The compiled final `#check` and `#print axioms` output is in RR-LEAN-ROUND161-RECEIPTS.json, attempt rr-r161-audit-1.

## AspisRR161Campaign.lean

SHA256: 41ddf6444205a261b6bd6b99fffef380423192c6511a0d744a74c22ab8f074ad

### zeroC1 — AspisRR161Campaign.lean:19

```lean
abbrev zeroC1 : Nat → MixedLeafEncoding.C1 := fun _ _ => (fun _ => 0,0)
```

### zeroC2 — AspisRR161Campaign.lean:20

```lean
abbrev zeroC2 : Nat → MixedLeafEncoding.C2 := fun _ _ _ => 0
```

### zeroV — AspisRR161Campaign.lean:21

```lean
abbrev zeroV : Nat → FoldedLeafCodec.Folded := fun _ _ => 0
```

### fixtureParsed — AspisRR161Campaign.lean:23

```lean
def fixtureParsed : Parsed := HonestStoredRoots.result 0 0 0
  (HonestSemanticTerminal.payloads HonestSpend.explicitData 0)
  (HonestRestoredFoldChecks.openingData HonestSpend.explicitData HonestRestoredFunctionals.zeroCS 0)
  zeroC1 zeroC2 zeroV (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  (HonestFinalPairs.pairs HonestSpend.explicitData)
```

### fixtureInput — AspisRR161Campaign.lean:29

```lean
def fixtureInput (D : LiteralByteProtocol.Decoder) : Input :=
  {Round158.acceptedInput D with stored := fixtureParsed.wire}
```

### fixture_parse — AspisRR161Campaign.lean:32

```lean
theorem fixture_parse : AspisOneTx.parseSummed fixtureParsed.wire = some fixtureParsed
```

### fixture_root — AspisRR161Campaign.lean:35

```lean
theorem fixture_root : committedRoot fixtureParsed 0 = 0
```

### encoded_repeat — AspisRR161Campaign.lean:38

```lean
theorem encoded_repeat {A : Type} (a : A) (f : A → Bytes) (k : Nat)
    (block : f a = List.replicate k 0) (n : Nat) :
    (List.replicate n a).flatMap f = List.replicate (n*k) 0
```

### zero_m31_bytes — AspisRR161Campaign.lean:48

```lean
theorem zero_m31_bytes : ExactLeafFieldCodec.encodeM31 0 = List.replicate 4 0
```

### zero_qm31_bytes — AspisRR161Campaign.lean:49

```lean
theorem zero_qm31_bytes : ExactLeafFieldCodec.encodeQM31 0 = List.replicate 16 0
```

### zero_slot_bytes — AspisRR161Campaign.lean:51

```lean
theorem zero_slot_bytes : MixedLeafEncoding.encodeC1Slot (fun _ => 0,0) =
    List.replicate 120 0
```

### zero_c1_bytes — AspisRR161Campaign.lean:56

```lean
theorem zero_c1_bytes : MixedLeafEncoding.encodeC1 (zeroC1 0) = List.replicate 480 0
```

### stored_leaf — AspisRR161Campaign.lean:59

```lean
theorem stored_leaf (r0 r2 : State) (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → SemanticCoefficientCodec.LowWide) (b y : Fin 29 → SemanticCoefficientCodec.LowWide)
    (inactive : Fin 8 → AspisWideTower.WideExact) (polys : Fin 71 → AspisWideTower.WideExact)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (pos : Fin 22) (kind : Fin 3) :
    leaf (HonestStoredRun.parsed r0 r2 p a b y inactive polys c1 c2 v s n0 n1 n2 pairs)
      kind.val pos.val = HonestPackedOpenings.preimage c1 c2 v s kind.val
        (index HonestMergedOrder.queries kind.val pos.val)
```

### fixture_leaf — AspisRR161Campaign.lean:79

```lean
theorem fixture_leaf : leaf fixtureParsed 0 0 = Round158.probe
```

### first_indexed_log — AspisRR161Campaign.lean:90

```lean
theorem first_indexed_log (b : Leaf) (H : Bytes → State) (n : Nat) :
    (Round157.indexedLog b H n 0)[0]? = some (Round157.indexedAddress b 0,H (Round157.indexedAddress b 0))
```

### first_indexed_event — AspisRR161Campaign.lean:103

```lean
theorem first_indexed_event (b : Leaf) (H : Bytes → State) (root : State) (n : Nat) :
    (Round157.indexedEvents b H root n 0 0)[0]? = some
      (.commit .C1 (Round157.indexedLeaf b 0 (H (Round157.indexedAddress b 0)) root)
        (H (Round157.indexedAddress b 0)) false false (H (Round157.indexedAddress b 0),[]))
```

## AspisRR161Counterexample.lean

SHA256: c7c6bbfd34c568f0c4000c7b1b8613ef853a56fc08778a8ee9b14daa31f6299c

### fixture_reuse_positive — AspisRR161Counterexample.lean:18

```lean
theorem fixture_reuse_positive (D : LiteralByteProtocol.Decoder) :
    0 < mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D)
```

### fixture_mass_bounds — AspisRR161Counterexample.lean:26

```lean
theorem fixture_mass_bounds (D : LiteralByteProtocol.Decoder) :
    Round158.delta ≤ mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D) ∧
    mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D) ≤
      1 / (Fintype.card State : ℚ)
```

### fixture_fails_inventory — AspisRR161Counterexample.lean:46

```lean
theorem fixture_fails_inventory (D : LiteralByteProtocol.Decoder) :
    ¬ ParsedLeafInventory (Round158.campaign (fixtureInput D) D)
```

### END_counterexample — AspisRR161Counterexample.lean:55

```lean
theorem END_counterexample (D : LiteralByteProtocol.Decoder) :
    let T := Round158.campaign (fixtureInput D) D
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) Round158.callCode ∧
    ConditionalTableLawFixed (Round47.simulator Round157.callRuns) 1 Round158.callCode ∧
    Round71.SourceOpeningBudget Round158.callCode ∧
    (∀ H, Round95.HonestRunsClassified Round158.callCode (run H T).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ 2*Round89.cellCount 18+1264) ∧
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H T = 2) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    mass T Round67.DuplicateHonestLeaf = 0 ∧
    0 < mass T (Round56.Reuse D) ∧ ¬ ReuseTarget T D 0 ∧ ¬ ParsedLeafInventory T
```

### reuse_not_dominated_by_duplicate — AspisRR161Counterexample.lean:78

```lean
theorem reuse_not_dominated_by_duplicate (D : LiteralByteProtocol.Decoder) :
    ¬ mass (Round158.campaign (fixtureInput D) D) (Round56.Reuse D) ≤
      mass (Round158.campaign (fixtureInput D) D) Round67.DuplicateHonestLeaf
```

### round158_END — AspisRR161Counterexample.lean:86

```lean
theorem round158_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 2 +
      Round159.collisionEps Round158.Q +
      Round160.duplicateEps Round160.leafCensus + Round160.duplicateEps Round160.leafCensus
```

## AspisRR161End.lean

SHA256: 568e7e35b0cfc87f2c368ba4c87bd89e619a374a9f7daead0653cb78abf6e5e0

### RR_end_one_collision_duplicate_reuse — AspisRR161End.lean:17

```lean
theorem RR_end_one_collision_duplicate_reuse (x0 : Public) (iv : State) (n c Q Q_H Q_S N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (eps_missing eps_outside : ℚ) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ H, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
    (∀ H, Round75.samplerReads H T = Q_S) →
    MissingTarget T D eps_missing →
    Round160.FreshSaltInventory T N address coord → OutsideTarget T D eps_outside →
    ParsedLeafInventory T →
    weakMass (erase T) ≤
      lazyMean (erase T) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own T))) +
    ((Q_H + Q_S + 1111 : Nat) : ℚ) *
      ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_missing + Round159.collisionEps Q + Round160.duplicateEps N + eps_outside + Round160.duplicateEps N
```

## AspisRR161Nonvacuity.lean

SHA256: e2637300f5d79c42449fdbd6aedf18076bad642bb30f9f2c61bffd239fecbb7c

### fixture_reuse_gate — AspisRR161Nonvacuity.lean:17

```lean
theorem fixture_reuse_gate (input : Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (hit : Round56.Reuse D (run H (Round158.campaign input D))) :
    H Round158.probe = 0
```

### fixture_reuse_bound — AspisRR161Nonvacuity.lean:33

```lean
theorem fixture_reuse_bound (input : Input) (D : LiteralByteProtocol.Decoder) :
    Round154.mass (Round158.campaign input D) (Round56.Reuse D) ≤
      1 / (Fintype.card State : ℚ)
```

### round158_reuse — AspisRR161Nonvacuity.lean:60

```lean
theorem round158_reuse (D : LiteralByteProtocol.Decoder) :
    Round154.ReuseTarget (Round158.T D) D (Round160.duplicateEps Round160.leafCensus)
```

### round158_average — AspisRR161Nonvacuity.lean:67

```lean
theorem round158_average (D : LiteralByteProtocol.Decoder) :
    Round154.AverageReuseTarget (fun _ : Unit => Round158.T D) D
      (Round160.duplicateEps Round160.leafCensus)
```

## AspisRR161Obstruction.lean

SHA256: 0e9351e036a78729a091b8672d1e017e870a658c4b57271568ac7ef17e5595fb

### owner_gap — AspisRR161Obstruction.lean:17

```lean
theorem owner_gap (o : Outcome) (x : Public) (l : Leaf) :
    let z := Round56.testObservation o [(l.address,l.label)] [.simulator] [Round56.hidden x l]
    Round56.ReuseAt z {l.instanceId with attempt := l.instanceId.attempt+1} l.address ∧
    ¬ Round67.DuplicateHonestLeaf z
```

## AspisRR161Positive.lean

SHA256: 55a60f49c5480720c4431bb53d35570908c149872758e5edc2d5a39c22dacdd2

### query_replay — AspisRR161Positive.lean:19

```lean
theorem query_replay (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H Round158.probe = 0) :
    Round56.queries D (run H (Round158.campaign input D)) =
      queries (AspisOneTx.take33 (LiteralTranscript.erasePrefix
        (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H input.statement input.proof 40)))
```

### input_query — AspisRR161Positive.lean:60

```lean
theorem input_query (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : Transport.ModelAccepts D H input) :
    ∃ q, queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done input) H)) = some q
```

### query_stored_eq — AspisRR161Positive.lean:69

```lean
theorem query_stored_eq (input : Input) (stored : Bytes) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) :
    queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done {input with stored := stored}) H)) =
    queries (AspisOneTx.take33 (AspisR33.Run.reached40 D (.done input) H))
```

### fixture_query — AspisRR161Positive.lean:76

```lean
theorem fixture_query (D : LiteralByteProtocol.Decoder) :
    ∃ q, Round56.queries D (run HonestCausalSchedule.H
      (Round158.campaign (fixtureInput D) D)) = some q
```

### fixture_witness — AspisRR161Positive.lean:88

```lean
theorem fixture_witness (D : LiteralByteProtocol.Decoder) :
    Round56.Reuse D (run HonestCausalSchedule.H (Round158.campaign (fixtureInput D) D))
```

## AspisRR161Reuse.lean

SHA256: a9f9c1bf795c0fac7a47a792d61671b67bde899e9ccbb00b4c5f3b6a63adc47f

### ParsedLeafInventory — AspisRR161Reuse.lean:20

```lean
def ParsedLeafInventory (T : Trace SRun (Outcome × Bool)) : Prop :=
  ∀ (H : Bytes → State) (p : Parsed) (kind k : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree),
    AspisOneTx.parseSummed (run H T).2.1.1.forgery.stored = some p →
    kind < 3 → (run H T).2.2.2[k]? = some v →
    Round56.Instance v id t (committedRoot p kind) →
    ∀ pos, pos < 22 → ∃ u l,
      Round67.HonestSave (run H T).2.2.2 u l ∧
      l.instanceId = id ∧ l.address = leaf p kind pos
```

### reuse_included_duplicate — AspisRR161Reuse.lean:32

```lean
theorem reuse_included_duplicate (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (inventory : ParsedLeafInventory T)
    (H : Bytes → State) (reuse : Round56.Reuse D (run H T)) :
    Round67.DuplicateHonestLeaf (run H T)
```

### reuse_mass_le_duplicate — AspisRR161Reuse.lean:46

```lean
theorem reuse_mass_le_duplicate (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (inventory : ParsedLeafInventory T) :
    Round154.mass T (Round56.Reuse D) ≤ Round154.mass T Round67.DuplicateHonestLeaf
```

### reuse_target — AspisRR161Reuse.lean:61

```lean
theorem reuse_target (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat)
    (salts : Round160.FreshSaltInventory T N address coord)
    (inventory : ParsedLeafInventory T) :
    Round154.ReuseTarget T D (Round160.duplicateEps N)
```

### average_reuse_target — AspisRR161Reuse.lean:69

```lean
theorem average_reuse_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder) (N : Nat)
    (address : Tape → Fin N → Bytes) (coord : Tape → Fin N → CommitmentId × Tree × Nat)
    (salts : ∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t))
    (inventory : ∀ t, ParsedLeafInventory (T t)) :
    Round154.AverageReuseTarget T D (Round160.duplicateEps N)
```

## AspisRR161Teeth.lean

SHA256: 6bbb83d9708141a9cacf00d0ba0879efbb658be8df4586165df8da9a2b66d1c4

### firstInvocation — AspisRR161Teeth.lean:18

```lean
def firstInvocation (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) : Invocation SRun :=
  ⟨Round155.fixedPublic,Round158.firstHistory H,(Round158.firstTrack H).2.1,
    ([],H []) :: (Round158.secondTrack H).1 ++ (Round158.probe,H Round158.probe) ::
      (eval H (Round158.terminal input D H)).1⟩
```

### secondInvocation — AspisRR161Teeth.lean:23

```lean
def secondInvocation (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) : Invocation SRun :=
  ⟨Round155.fixedPublic,Round158.nextHistory H,(Round158.secondTrack H).2.1,
    (Round158.probe,H Round158.probe) :: (eval H (Round158.terminal input D H)).1⟩
```

### firstLeaf — AspisRR161Teeth.lean:27

```lean
abbrev firstLeaf (H : Bytes → State) := Round157.indexedLeaf (Round157.base 0) 0
  (H Round158.probe) (Round157.indexedValue (Round157.base 0) H 18 0)
```

### first_receipt — AspisRR161Teeth.lean:30

```lean
theorem first_receipt (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round56.LeafRead (run H (Round158.campaign input D)) (firstInvocation input D H) 0 .C1 (firstLeaf H)
```

### first_definer — AspisRR161Teeth.lean:69

```lean
theorem first_definer (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round56.ReuseAt (run H (Round158.campaign input D)) (Round157.base 1).instanceId Round158.probe
```
