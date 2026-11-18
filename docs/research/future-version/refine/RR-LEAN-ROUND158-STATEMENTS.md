# Round 158 — complete statement inventory

All entries are MODEL theorems in `AspisRR.Round158`, not emitted-source helpers, source refinements or a composed real-program security result. No entry establishes the out-of-scope transports or a security figure. Statements retain their exact source spelling and data binders; the Lean files contain the namespace opens used to resolve names.

Ambient binders for the three Atom theorems: `{I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]`. Every other theorem has its complete binders displayed below. All sections are noncomputable and use the standard Classical proposition decision instance. `T`, `Q` and `delta` are defined data, expanded in the round record.

## execution_atom — AspisRR158Atom.lean:14

Establishes: Every consistent deterministic path has a positive atom with the exact reciprocal-cardinality weight.

```lean
theorem execution_atom (P : Program I A O) (tab : Table I A) (H : I → A)
    (agree : ∀ a v, tab a = some v → H a = v) :
    ∃ w : ℚ, ((eval H P).2,w) ∈ Round155.outputs P tab ∧
      w = (1 / (Fintype.card A : ℚ)) ^ firstReads tab (eval H P).1
```

## atom_bound — AspisRR158Atom.lean:49

Establishes: One satisfying deterministic path lower-bounds the lazy event mass by its atom weight.

```lean
theorem atom_bound (P : Program I A O) (H : I → A) (E : O → Prop)
    (hit : E (eval H P).2) :
    (1 / (Fintype.card A : ℚ)) ^ firstReads emptyTable (eval H P).1 ≤
      lazyMean P emptyTable (fun r => if E r.2 then 1 else 0)
```

## atom_positive — AspisRR158Atom.lean:65

Establishes: One satisfying deterministic path implies positive lazy event mass.

```lean
theorem atom_positive (P : Program I A O) (H : I → A) (E : O → Prop)
    (hit : E (eval H P).2) :
    0 < lazyMean P emptyTable (fun r => if E r.2 then (1:ℚ) else 0)
```

## budget — AspisRR158Budgets.lean:16

Establishes: The complete combined experiment respects the displayed first-read cap.

```lean
theorem budget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign input D))).1 ≤ 2*Round89.cellCount 18+1264
```

## samplerTotal — AspisRR158Budgets.lean:31

Establishes: There are exactly two sampler-origin occurrences.

```lean
theorem samplerTotal (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign input D) = 2
```

## ownerBound — AspisRR158Budgets.lean:45

Establishes: Every selected owner respects the derived k≤1 bound.

```lean
theorem ownerBound (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign input D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1
```

## hashBudget — AspisRR158Budgets.lean:65

Establishes: The one-hash budget is attained on every oracle.

```lean
theorem hashBudget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase (campaign input D))).2.1.hashCalls ∧
    (eval H (erase (campaign input D))).2.1.hashCalls ≤ 1
```

## shape — AspisRR158Campaign.lean:35

Establishes: The extension has the displayed actual sampler/call/hash/verifier trace.

```lean
theorem shape (f : Input) (D : LiteralByteProtocol.Decoder) :
    campaign f D = .ask .sampler [] fun v =>
      seq (lift .simulator (track (callCode 0 Round155.fixedPublic (Round155.sampledHistory v))
        (Round155.sampledHistory v))) fun rh =>
        .visit Round155.fixedPublic (Round155.sampledHistory v) rh.1
          (.ask .sampler [] fun w =>
            seq (lift .simulator (track (callCode 0 Round155.fixedPublic (secondHistory rh w))
              (secondHistory rh w))) fun sh =>
              .visit Round155.fixedPublic (secondHistory rh w) sh.1
                (.ask .adversary probe fun v =>
                  Round154.Toy.finish (outcome f sh.1 v)
                    (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome f sh.1 v).forgery)))
```

## actual — AspisRR158Campaign.lean:52

Establishes: The actual combined log, outcome and both invocation records have the displayed forms.

```lean
theorem actual (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).1 =
      ([],H []) :: (firstTrack H).1 ++ ([],H []) :: (secondTrack H).1 ++
        (probe,H probe) :: (eval H (terminal f D H)).1 ∧
    (run H (campaign f D)).2.1.1 = outcome f (secondTrack H).2.1 (H probe) ∧
    (run H (campaign f D)).2.2.2 =
      [⟨Round155.fixedPublic,firstHistory H,(firstTrack H).2.1,
        ([],H []) :: (secondTrack H).1 ++ (probe,H probe) :: (eval H (terminal f D H)).1⟩,
       ⟨Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,
        (probe,H probe) :: (eval H (terminal f D H)).1⟩]
```

## honest — AspisRR158Campaign.lean:72

Establishes: The complete unchanged universal code classifier and chronological instance clause hold.

```lean
theorem honest (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified callCode (run H (campaign f D)).2.2.2
```

## hash_calls — AspisRR158Campaign.lean:99

Establishes: The actual adversary hash-call count is exactly one.

```lean
theorem hash_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign f D))).2.1.hashCalls = 1
```

## two_calls — AspisRR158Campaign.lean:104

Establishes: The actual completed-call inventory has length two.

```lean
theorem two_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).2.2.2.length = 2
```

## same_statement_replay — AspisRR158End.lean:16

Establishes: A replayed queried statement cannot satisfy the unchanged reused-accept predicate.

```lean
theorem same_statement_replay (r : AspisRR.Run) (coins : HonestIdeal.Coins)
    (produced : AspisRR.Run → List State) (same : r.2.1.forgery.statement ∈ r.2.1.queried) :
    ¬ RootSplit.ReusedAccept produced r coins
```

## mass_nonnegative — AspisRR158End.lean:20

Establishes: Every consumer event mass is nonnegative.

```lean
theorem mass_nonnegative (P : Trace SRun (Outcome × Bool)) (E : Round56.Observation → Prop) :
    0 ≤ mass P E
```

## other_charged_intervals — AspisRR158End.lean:31

Establishes: Missing, Outside and Reuse each have the certified interval[0,1]; no positivity is asserted.

```lean
theorem other_charged_intervals (D : LiteralByteProtocol.Decoder) :
    (0 ≤ mass (T D) (Round64.MissingLabelSHA2 D) ∧ mass (T D) (Round64.MissingLabelSHA2 D) ≤ 1) ∧
    (0 ≤ mass (T D) (Round80.Outside2 D) ∧ mass (T D) (Round80.Outside2 D) ≤ 1) ∧
    (0 ≤ mass (T D) (Round56.Reuse D) ∧ mass (T D) (Round56.Reuse D) ≤ 1)
```

## acceptance_mass_eq — AspisRR158End.lean:38

Establishes: Terminal acceptance and reused-accept have exactly equal masses.

```lean
theorem acceptance_mass_eq (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    mass (T D) (fun z => z.2.1.2 = true) = mass (T D) (reused (T D) coins)
```

## fresh_mass — AspisRR158End.lean:51

Establishes: The endpoint’s fresh-root coin-score mass is zero.

```lean
theorem fresh_mass (D : LiteralByteProtocol.Decoder) :
    lazyMean (erase (T D)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T D)))) = 0
```

## campaign_satisfier — AspisRR158End.lean:72

Establishes: Every unchanged END premise holds jointly on the one extension.

```lean
theorem campaign_satisfier (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode ∧
    ConditionalTableLawFixed (Round47.simulator Round157.callRuns) 1 callCode ∧
    Round71.SourceOpeningBudget callCode ∧
    (∀ H, Round95.HonestRunsClassified callCode (run H (T D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (T D))).1 ≤ Q) ∧
    (∀ H, (eval H (erase (T D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (T D) = 2) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T D) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (T D) D 1 ∧ CollisionTarget (T D) 0 Q (BinCombinedMerkleCollision.kappa Q) ∧
    DuplicateTarget (T D) 0 ∧ OutsideTarget (T D) D 1 ∧ ReuseTarget (T D) D 1
```

## END_instantiated — AspisRR158End.lean:90

Establishes: The unchanged RR_end_one gives the displayed numerical conclusion.

```lean
theorem END_instantiated (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (T D)) ≤ Round157.residualExpression + 3 + BinCombinedMerkleCollision.kappa Q
```

## real_shaped_satisfier — AspisRR158End.lean:108

Establishes: Positive reused-accept/collision masses, zero residual/duplicate masses and a selected k1 verifier cut coexist on the same extension.

```lean
theorem real_shaped_satisfier (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    0 < mass (T D) (reused (T D) coins) ∧
    mass (T D) (Round117.acceptedResidual D 0 Q (T D) coins) = 0 ∧
    0 < mass (T D) (Round56.Collision 0 Q) ∧
    mass (T D) Round67.DuplicateHonestLeaf = 0 ∧
    (∃ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T D) [] [])[j]? = some cut ∧ cut.origin = .verifier ∧
      Round110.selector (Round105.prefixOfCut cut) = some s ∧
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 = 1)
```

## finish_decision — AspisRR158Events.lean:19

Establishes: The terminal trace retains the actual Boolean verifier result.

```lean
theorem finish_decision (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool) :
    (run H (Round154.Toy.finish o P)).2.1.2 = (eval H P).2
```

## decision — AspisRR158Events.lean:23

Establishes: The campaign’s decision is the complete terminal verifier’s decision.

```lean
theorem decision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign f D))).2.2 = (eval H (terminal f D H)).2
```

## off_gate_stored — AspisRR158Events.lean:29

Establishes: The off-gate branch retains the old empty stored bytes.

```lean
theorem off_gate_stored (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (off : H probe ≠ 0) : (eval H (erase (campaign f D))).2.1.forgery.stored = []
```

## accepts_gate — AspisRR158Events.lean:36

Establishes: Every accepted campaign execution has a zero probe answer.

```lean
theorem accepts_gate (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (eval H (erase (campaign f D))).2.2 = true) : H probe = 0
```

## gate_forgery — AspisRR158Events.lean:51

Establishes: On the gate, the submitted input is exactly the fixed guess.

```lean
theorem gate_forgery (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) : (eval H (erase (campaign f D))).2.1.forgery = f
```

## accepts_witness — AspisRR158Events.lean:56

Establishes: The extension actually accepts at the explicit witness oracle.

```lean
theorem accepts_witness (D : LiteralByteProtocol.Decoder) :
    (eval HonestCausalSchedule.H (erase (T D))).2.2 = true
```

## commit_drawn — AspisRR158Events.lean:63

Establishes: A received structured leaf answer occurs in the unchanged drawn observer.

```lean
theorem commit_drawn (x : Public) (h : History) (r : SRun) (j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt j = some (.commit t l v p c o)) :
    Round50.receivedAt x h r j l.address v ∈
      (Round47.drawn x h (Round47.replay x h r)).roots
```

## probe_drawn — AspisRR158Events.lean:76

Establishes: The actual first call draws the probe’s received answer.

```lean
theorem probe_drawn (H : Bytes → State) :
    H probe ∈ (Round47.drawn Round155.fixedPublic (firstHistory H) (firstTrack H).2.1).roots
```

## accepts_reused — AspisRR158Events.lean:101

Establishes: Every accepted extension execution is a new-statement reused-accept execution.

```lean
theorem accepts_reused (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (coins : HonestIdeal.Coins) (ok : (eval H (erase (T D))).2.2 = true) :
    Round154.reused (T D) coins (run H (T D))
```

## numerical_Q — AspisRR158Masses.lean:18

Establishes: The retained global cap is exactly1049838.

```lean
theorem numerical_Q : Q = 1049838
```

## delta_positive — AspisRR158Masses.lean:20

Establishes: The displayed numerical lower bound is strictly positive.

```lean
theorem delta_positive : 0 < delta
```

## probe_read — AspisRR158Masses.lean:23

Establishes: The probe is an actual read in the complete combined log.

```lean
theorem probe_read (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Read (eval H (erase (campaign f D))).1 probe
```

## gate_collision — AspisRR158Masses.lean:30

Establishes: A zero probe is in the original initial-state collision arm, with iv0.

```lean
theorem gate_collision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) : Round56.Collision 0 Q (run H (campaign f D))
```

## accepts_collision — AspisRR158Masses.lean:38

Establishes: Every accepted extension execution is in that unchanged collision event.

```lean
theorem accepts_collision (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (eval H (erase (T D))).2.2 = true) : Round56.Collision 0 Q (run H (T D))
```

## reused_iff_accepts — AspisRR158Masses.lean:42

Establishes: Reused-accept and terminal acceptance agree pointwise on the extension.

```lean
theorem reused_iff_accepts (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (coins : HonestIdeal.Coins) :
    reused (T D) coins (run H (T D)) ↔ (eval H (erase (T D))).2.2 = true
```

## reused_mass_bounds — AspisRR158Masses.lean:52

Establishes: The reused-accept mass lies between the explicit positive atom lower bound and the collision cap.

```lean
theorem reused_mass_bounds (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    delta ≤ mass (T D) (reused (T D) coins) ∧
      mass (T D) (reused (T D) coins) ≤ BinCombinedMerkleCollision.kappa Q
```

## residual_mass — AspisRR158Masses.lean:84

Establishes: The unchanged accepted-residual event has exactly zero mass.

```lean
theorem residual_mass (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    mass (T D) (Round117.acceptedResidual D 0 Q (T D) coins) = 0
```

## collision_mass_bounds — AspisRR158Masses.lean:93

Establishes: The unchanged collision event has an explicit positive lower bound and numerical upper bound.

```lean
theorem collision_mass_bounds (D : LiteralByteProtocol.Decoder) :
    delta ≤ mass (T D) (Round56.Collision 0 Q) ∧
    mass (T D) (Round56.Collision 0 Q) ≤ BinCombinedMerkleCollision.kappa Q
```

## code_zero — AspisRR158Roots.lean:15

Establishes: The chosen oracle code of zero is the zero state.

```lean
theorem code_zero : HonestOracle.code 0 = (0:State)
```

## oracle_zero — AspisRR158Roots.lean:20

Establishes: Length and two specified bytes select the chosen oracle’s zero branch.

```lean
theorem oracle_zero (a : Bytes) (len : a.length ≠ 33)
    (b32 : a.getD 32 1 = 0) (b33 : a.getD 33 0 = 0) : HonestCausalSchedule.H a = 0
```

## zero_leaf — AspisRR158Roots.lean:26

Establishes: Symbolic zero-payload leaves receive zero.

```lean
theorem zero_leaf (tag : Fin 256) (s : State) (n : Nat) (hn : 34 ≤ n) :
    HonestCausalSchedule.H ([16,tag] ++ List.replicate n 0 ++ bytes s) = 0
```

## indexed_leaf_zero — AspisRR158Roots.lean:38

Establishes: The reused indexed leaf address receives zero at the witness oracle.

```lean
theorem indexed_leaf_zero (b : Leaf) (i : Nat) :
    HonestCausalSchedule.H (Round157.indexedAddress b i) = 0
```

## node_zero — AspisRR158Roots.lean:42

Establishes: The literal node of two zero states receives zero.

```lean
theorem node_zero : HonestCausalSchedule.H (Fixed.nodeAddress 0 0) = 0
```

## indexed_zero — AspisRR158Roots.lean:52

Establishes: Every symbolic height of the indexed tree has zero value at that oracle.

```lean
theorem indexed_zero (b : Leaf) (n i : Nat) :
    Round157.indexedValue b HonestCausalSchedule.H n i = 0
```

## qm_tail — AspisRR158Roots.lean:59

Establishes: Two tail bytes of an embedded base-field QM31 value are zero.

```lean
theorem qm_tail (x : AspisV8R15.ExactTowerBase.M31Exact) :
    (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact x)).getD 14 0 = 0 ∧
    (ExactLeafFieldCodec.encodeQM31 (algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact x)).getD 15 0 = 0
```

## c2_slot_tail — AspisRR158Roots.lean:71

Establishes: The first C2 slot inherits those two zero bytes.

```lean
theorem c2_slot_tail (x : Fin 2 → AspisV8R15.ExactTowerBase.M31Exact) :
    (MixedLeafEncoding.encodeC2Slot (fun j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x j))).getD 30 0 = 0 ∧
    (MixedLeafEncoding.encodeC2Slot (fun j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x j))).getD 31 0 = 0
```

## c2_tail — AspisRR158Roots.lean:85

Establishes: The complete C2 payload inherits those two zero bytes.

```lean
theorem c2_tail (x : Fin 4 → Fin 2 → AspisV8R15.ExactTowerBase.M31Exact) :
    (MixedLeafEncoding.encodeC2 (fun k j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x k j))).getD 30 0 = 0 ∧
    (MixedLeafEncoding.encodeC2 (fun k j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x k j))).getD 31 0 = 0
```

## saves_same — AspisRR158Structure.lean:14

Establishes: The changed terminal suffix preserves the actual honest saves.

```lean
theorem saves_same (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (t : Tree) (l : Leaf) :
    Round67.HonestSave (run H (campaign input D)).2.2.2 t l ↔
      Round67.HonestSave (run H (Round157.campaign D)).2.2.2 t l
```

## no_duplicate — AspisRR158Structure.lean:21

Establishes: DuplicateHonestLeaf is false on every actual extension execution.

```lean
theorem no_duplicate (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ Round67.DuplicateHonestLeaf (run H (campaign input D))
```

## zero_mass — AspisRR158Structure.lean:27

Establishes: A pointwise impossible event has zero mass in the same materialized experiment.

```lean
theorem zero_mass (P : Trace SRun (Outcome × Bool)) (E : Round56.Observation → Prop)
    (never : ∀ H, ¬ E (run H P)) : Round154.mass P E = 0
```

## duplicate_mass — AspisRR158Structure.lean:38

Establishes: The extension’s duplicate-honest-leaf mass is exactly zero.

```lean
theorem duplicate_mass (input : Input) (D : LiteralByteProtocol.Decoder) :
    Round154.mass (campaign input D) Round67.DuplicateHonestLeaf = 0
```

## off_gate_cuts — AspisRR158Structure.lean:42

Establishes: Off the gate, the entire actual cut list equals round157’s list.

```lean
theorem off_gate_cuts (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (off : H probe ≠ 0) :
    Round72.cuts H (campaign input D) [] [] = Round72.cuts H (Round157.campaign D) [] []
```

## selected_cut — AspisRR158Structure.lean:50

Establishes: The extension has an actual verifier cut selecting an owner with k=1.

```lean
theorem selected_cut (input : Input) (D : LiteralByteProtocol.Decoder) :
    ∃ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign input D) [] [])[j]? = some cut ∧
      cut.origin = .verifier ∧ Round110.selector (Round105.prefixOfCut cut) = some s ∧
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 = 1
```

## payload_zero — AspisRR158Witness.lean:16

Establishes: An abstract payload with the stated length and two zero bytes receives zero.

```lean
theorem payload_zero (payload : Bytes) (s : State) (len : payload.length = 128)
    (tail : payload.getD 30 0 = 0 ∧ payload.getD 31 0 = 0) :
    HonestCausalSchedule.H (BinMerkle32Leaf.leafInput 0xf1 payload (bytes s)) = 0
```

## c2_generic_zero — AspisRR158Witness.lean:32

Establishes: An embedded-base-field C2 leaf receives zero.

```lean
theorem c2_generic_zero (x : Fin 4 → Fin 2 → AspisV8R15.ExactTowerBase.M31Exact) (s : State) :
    HonestCausalSchedule.H (BinMerkle32Leaf.leafInput 0xf1
      (MixedLeafEncoding.encodeC2 (fun k j => algebraMap _ AspisV8R15.ExactTowerBase.QM31Exact (x k j))) (bytes s)) = 0
```

## c2_leaf_zero — AspisRR158Witness.lean:38

Establishes: The constructed accepted witness’s C2 leaves receive zero.

```lean
theorem c2_leaf_zero (d : HonestSpend.Data) (i : Nat) :
    HonestCausalSchedule.H (HonestPackedOpenings.preimage
      (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
      (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts 1 i) = 0
```

## c2_layer_zero — AspisRR158Witness.lean:47

Establishes: All symbolic C2 tree layers of that witness have zero values.

```lean
theorem c2_layer_zero (d : HonestSpend.Data) (n i : Nat) :
    HonestSparseTree.layer HonestCausalSchedule.H
      (fun j => HonestCausalSchedule.H (HonestPackedOpenings.preimage
        (HonestAcceptedWitnessData.c1 d) (HonestAcceptedWitnessData.c2 d)
        (HonestAcceptedWitnessData.folded d) HonestAcceptedWitnessData.salts 1 j)) n i = 0
```

## stored_root_one — AspisRR158Witness.lean:59

Establishes: The constructed stored proof’s root at kind1 is zero.

```lean
theorem stored_root_one (d : HonestSpend.Data)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256) :
    OraclePortBatchDraft.committedRoot (HonestAcceptedWitnessData.stored d n0 n1 n2) 1 = 0
```

## acceptedInput_accepts — AspisRR158Witness.lean:79

Establishes: The fixed chosen stored input passes the complete terminal verifier at the explicit oracle.

```lean
theorem acceptedInput_accepts (D : LiteralByteProtocol.Decoder) :
    Transport.ModelAccepts D HonestCausalSchedule.H (acceptedInput D)
```

## acceptedInput_parse — AspisRR158Witness.lean:84

Establishes: That same stored input parses and its kind1 root is zero.

```lean
theorem acceptedInput_parse (D : LiteralByteProtocol.Decoder) :
    ∃ p, AspisOneTx.parseSummed (acceptedInput D).stored = some p ∧
      OraclePortBatchDraft.committedRoot p 1 = 0
```

## acceptedInput_new — AspisRR158Witness.lean:93

Establishes: That input’s public statement differs from the sampled statement.

```lean
theorem acceptedInput_new (D : LiteralByteProtocol.Decoder) :
    (acceptedInput D).statement ≠ Round155.fixedPublic
```
