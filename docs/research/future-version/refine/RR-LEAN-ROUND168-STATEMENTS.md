# Round 168 theorem statements

All statements are MODEL results. The generic source helpers are not a refinement of the real program.

## AspisRR.Round168.average_END

`lean/refine/AspisRR168Average.lean:19`

```lean
theorem average_END (D : LiteralByteProtocol.Decoder) (extractorCoins : HonestIdeal.Coins)
    (eps_outside : ℚ)
    (outside : AverageOutsideTarget (fun coins => T coins D) D eps_outside) :
    mean (fun coins : Fin coinCount => weakMass (erase (T coins D))) ≤
      mean (fun coins : Fin coinCount => lazyMean (erase (T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T coins D))))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Fixed.N 0 1 Fixed.Q + 6*1574126^2/(256^32:ℚ) +
      (Nat.choose 524288 2:ℚ)/(256^32:ℚ) + eps_outside
```

## AspisRR.Round168.Fixed.numerical_Q

`lean/refine/AspisRR168Budgets.lean:20`

```lean
theorem numerical_Q : Q = 1574126
```

## AspisRR.Round168.Fixed.sampleLog_length

`lean/refine/AspisRR168Budgets.lean:22`

```lean
theorem sampleLog_length (seedTape : Nat → State) (H : Bytes → State) (a : Nat) : ((sampleLog seedTape) H a).length = L+1
```

## AspisRR.Round168.Fixed.budget

`lean/refine/AspisRR168Budgets.lean:25`

```lean
theorem budget (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase ((campaign seedTape) input D))).1 ≤ Q
```

## AspisRR.Round168.Fixed.samplerTotal

`lean/refine/AspisRR168Budgets.lean:41`

```lean
theorem samplerTotal (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H ((campaign seedTape) input D) = Q_S
```

## AspisRR.Round168.Fixed.actual_structured

`lean/refine/AspisRR168Budgets.lean:54`

```lean
theorem actual_structured (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun) (mem : v ∈ (run H ((campaign seedTape) input D)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun
```

## AspisRR.Round168.Fixed.ownerBound

`lean/refine/AspisRR168Budgets.lean:67`

```lean
theorem ownerBound (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H ((campaign seedTape) input D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1
```

## AspisRR.Round168.Fixed.hashBudget

`lean/refine/AspisRR168Budgets.lean:76`

```lean
theorem hashBudget (seedTape : Nat → State) (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase ((campaign seedTape) input D))).2.1.hashCalls ∧
    (eval H (erase ((campaign seedTape) input D))).2.1.hashCalls ≤ 1
```

## AspisRR.Round168.Fixed.sampled_eval

`lean/refine/AspisRR168Campaign.lean:27`

```lean
theorem sampled_eval (seedTape : Nat → State) (H : Bytes → State) (a : Nat) (h : History) :
    eval H (track ((sample seedTape) a 0) h) = ((sampleLog seedTape) H a,(Round155.fixedPublic,(sampled seedTape) H a h))
```

## AspisRR.Round168.Fixed.shape

`lean/refine/AspisRR168Campaign.lean:51`

```lean
theorem shape (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) :
    (campaign seedTape) f D =
      seq (lift .sampler (track ((sample seedTape) 0 0) initial)) fun xh =>
        seq (lift .simulator (track ((callCode seedTape) 0 xh.1 xh.2) xh.2)) fun rh =>
          .visit xh.1 xh.2 rh.1
            (seq (lift .sampler (track ((sample seedTape) 1 0)
              ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩)) fun yh =>
              seq (lift .simulator (track ((callCode seedTape) 0 yh.1 yh.2) yh.2)) fun sh =>
                .visit yh.1 yh.2 sh.1
                  (.ask .adversary probe fun v =>
                    Round154.Toy.finish
                      ⟨if v = 0 then f else sh.1.reply.getD (Round155.fallback Round155.fixedPublic),
                        [yh.1,xh.1],[yh.1,xh.1],1,2⟩
                      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
                        (if v = 0 then f else sh.1.reply.getD (Round155.fallback Round155.fixedPublic)))))
```

## AspisRR.Round168.Fixed.actual

`lean/refine/AspisRR168Campaign.lean:69`

```lean
theorem actual (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H ((campaign seedTape) f D)).1 =
      (sampleLog seedTape) H 0 ++ ((firstTrack seedTape) H).1 ++ (sampleLog seedTape) H 1 ++ ((secondTrack seedTape) H).1 ++
        (probe,H probe) :: (eval H ((terminal seedTape) f D H)).1 ∧
    (run H ((campaign seedTape) f D)).2.1.1 = outcome f ((secondTrack seedTape) H).2.1 (H probe) ∧
    (run H ((campaign seedTape) f D)).2.2.2 =
      [⟨Round155.fixedPublic,(firstHistory seedTape) H,((firstTrack seedTape) H).2.1,
        (sampleLog seedTape) H 1 ++ ((secondTrack seedTape) H).1 ++ (probe,H probe) :: (eval H ((terminal seedTape) f D H)).1⟩,
       ⟨Round155.fixedPublic,(nextHistory seedTape) H,((secondTrack seedTape) H).2.1,
        (probe,H probe) :: (eval H ((terminal seedTape) f D H)).1⟩]
```

## AspisRR.Round168.Fixed.ledger_lengths

`lean/refine/AspisRR168Campaign.lean:85`

```lean
theorem ledger_lengths (seedTape : Nat → State) (H : Bytes → State) :
    ((firstHistory seedTape) H).replies.length = 0 ∧ ((nextHistory seedTape) H).replies.length = 1
```

## AspisRR.Round168.Fixed.call_ids

`lean/refine/AspisRR168Campaign.lean:90`

```lean
theorem call_ids (seedTape : Nat → State) (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length
```

## AspisRR.Round168.Fixed.honest

`lean/refine/AspisRR168Campaign.lean:98`

```lean
theorem honest (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified (callCode seedTape) (run H ((campaign seedTape) f D)).2.2.2
```

## AspisRR.Round168.Fixed.outcome_hash

`lean/refine/AspisRR168Campaign.lean:125`

```lean
theorem outcome_hash (f : Input) (c : JointCall SRun) (v : State) :
    (outcome f c v).hashCalls = 1
```

## AspisRR.Round168.Fixed.hash_calls

`lean/refine/AspisRR168Campaign.lean:128`

```lean
theorem hash_calls (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase ((campaign seedTape) f D))).2.1.hashCalls = 1
```

## AspisRR.Round168.Fixed.two_calls

`lean/refine/AspisRR168Campaign.lean:133`

```lean
theorem two_calls (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H ((campaign seedTape) f D)).2.2.2.length = 2
```

## AspisRR.Round168.provider

`lean/refine/AspisRR168Coins.lean:24`

```lean
theorem provider : ChronologicalProviderFixed coinCount (Round89.cellCount 18+75) code
```

## AspisRR.Round168.sourceBudget

`lean/refine/AspisRR168Coins.lean:27`

```lean
theorem sourceBudget : Round71.SourceOpeningBudget code
```

## AspisRR.Round168.classified

`lean/refine/AspisRR168Coins.lean:30`

```lean
theorem classified : Round89.HonestRunsClassified code
```

## AspisRR.Round168.mix_score

`lean/refine/AspisRR168Coins.lean:48`

```lean
theorem mix_score {O : Type} (family : Fin coinCount → Law O) (f : O → ℚ) :
    ((mix family).map (fun ow => ow.2*f ow.1)).sum =
      mean (fun coins => ((family coins).map (fun ow => ow.2*f ow.1)).sum)
```

## AspisRR.Round168.mix_law

`lean/refine/AspisRR168Coins.lean:56`

```lean
theorem mix_law {O : Type} (family : Fin coinCount → Law O)
    (law : ∀ coins, IsLaw (family coins)) : IsLaw (mix family)
```

## AspisRR.Round168.simulator_mix

`lean/refine/AspisRR168Coins.lean:70`

```lean
theorem simulator_mix (x : Public) (h : History) :
    Round47.simulator runs x h =
      mix (fun coins => Round47.simulator (Fixed.callRuns (expand (decodeCoins coins))) x h)
```

## AspisRR.Round168.conditionalLaw

`lean/refine/AspisRR168Coins.lean:75`

```lean
theorem conditionalLaw : ConditionalTableLawFixed (Round47.simulator runs) coinCount code
```

## AspisRR.Round168.coins_law

`lean/refine/AspisRR168Coins.lean:87`

```lean
theorem coins_law (f : SeedTape → ℚ) :
    mean (fun coins : Fin coinCount => f (decodeCoins coins)) = mean f
```

## AspisRR.Round168.seed_uniform

`lean/refine/AspisRR168Coins.lean:92`

```lean
theorem seed_uniform (i : Fin 2) (f : State → ℚ) :
    mean (fun t : SeedTape => f (t i)) = mean f
```

## AspisRR.Round168.seed_card

`lean/refine/AspisRR168Coins.lean:95`

```lean
theorem seed_card : Fintype.card State = 2^256
```

## AspisRR.Round168.Fixed.derive_frame

`lean/refine/AspisRR168Derivation.lean:32`

```lean
theorem derive_frame (seedTape : Nat → State) (x : Public) (a i : Nat) : Round84.Frame x .tagged ((derive seedTape) a i)
```

## AspisRR.Round168.Fixed.derive_injective

`lean/refine/AspisRR168Derivation.lean:36`

```lean
theorem derive_injective (seedTape : Nat → State) (a b i j : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hi : i < L) (hj : j < L) (eq : (derive seedTape) a i = (derive seedTape) b j) : a = b ∧ i = j
```

## AspisRR.Round168.Fixed.address_injective

`lean/refine/AspisRR168Derivation.lean:48`

```lean
theorem address_injective (seedTape : Nat → State) : Function.Injective (address seedTape)
```

## AspisRR.Round168.Fixed.readAll_eval

`lean/refine/AspisRR168Derivation.lean:68`

```lean
theorem readAll_eval (H : Bytes → State) (rest : List Bytes) :
    eval H (readAll rest) = (rest.map (fun a => (a,H a)),())
```

## AspisRR.Round168.Fixed.sample_eval

`lean/refine/AspisRR168Derivation.lean:74`

```lean
theorem sample_eval (seedTape : Nat → State) (H : Bytes → State) (a : Nat) :
    eval H ((sample seedTape) a 0) = (((inputs seedTape) a).map (fun z => (z,H z)) ++ [([],H [])],Round155.fixedPublic)
```

## AspisRR.Round168.Fixed.sample_length

`lean/refine/AspisRR168Derivation.lean:78`

```lean
theorem sample_length (seedTape : Nat → State) (H : Bytes → State) (a : Nat) : (eval H ((sample seedTape) a 0)).1.length = L+1
```

## AspisRR.Round168.Fixed.call_provider

`lean/refine/AspisRR168Derivation.lean:92`

```lean
theorem call_provider (seedTape : Nat → State) : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (callCode seedTape)
```

## AspisRR.Round168.Fixed.call_law

`lean/refine/AspisRR168Derivation.lean:95`

```lean
theorem call_law (seedTape : Nat → State) : ConditionalTableLawFixed (Round47.simulator (callRuns seedTape)) 1 (callCode seedTape)
```

## AspisRR.Round168.Fixed.call_sourceBudget

`lean/refine/AspisRR168Derivation.lean:104`

```lean
theorem call_sourceBudget (seedTape : Nat → State) : Round71.SourceOpeningBudget (callCode seedTape)
```

## AspisRR.Round168.Fixed.call_classified

`lean/refine/AspisRR168Derivation.lean:107`

```lean
theorem call_classified (seedTape : Nat → State) : Round89.HonestRunsClassified (callCode seedTape)
```

## AspisRR.Round168.Fixed.delta_positive

`lean/refine/AspisRR168End.lean:19`

```lean
theorem delta_positive : 0 < delta
```

## AspisRR.Round168.Fixed.atom_lower

`lean/refine/AspisRR168End.lean:22`

```lean
theorem atom_lower (P : Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (E : Round56.Observation → Prop) (hit : E (run H P))
    (cap : firstReads emptyTable (eval H (erase P)).1 ≤ Q) : delta ≤ mass P E
```

## AspisRR.Round168.Fixed.positive_acceptance

`lean/refine/AspisRR168End.lean:38`

```lean
theorem positive_acceptance (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    delta ≤ mass ((T seedTape) D) (fun z => z.2.1.2 = true) ∧
    delta ≤ mass ((T seedTape) D) (reused ((T seedTape) D) coins)
```

## AspisRR.Round168.Fixed.probe_read

`lean/refine/AspisRR168End.lean:44`

```lean
theorem probe_read (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    probe ∈ (eval H (erase ((campaign seedTape) f D))).1.map Prod.fst
```

## AspisRR.Round168.Fixed.gate_collision

`lean/refine/AspisRR168End.lean:51`

```lean
theorem gate_collision (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) : Round56.Collision 0 Q (run H ((campaign seedTape) f D))
```

## AspisRR.Round168.Fixed.collision_bounds

`lean/refine/AspisRR168End.lean:59`

```lean
theorem collision_bounds (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    delta ≤ mass ((T seedTape) D) (Round56.Collision 0 Q) ∧
      mass ((T seedTape) D) (Round56.Collision 0 Q) ≤ 6*1574126^2/(256^32 : ℚ)
```

## AspisRR.Round168.Fixed.duplicate_bounds

`lean/refine/AspisRR168End.lean:68`

```lean
theorem duplicate_bounds (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass ((T seedTape) D) Round67.DuplicateHonestLeaf ∧
      mass ((T seedTape) D) Round67.DuplicateHonestLeaf ≤ (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ)
```

## AspisRR.Round168.Fixed.accepted_reuse_bounds

`lean/refine/AspisRR168End.lean:76`

```lean
theorem accepted_reuse_bounds (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass ((T seedTape) D) (Round162.AcceptedReuse D) ∧
      mass ((T seedTape) D) (Round162.AcceptedReuse D) ≤
        (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 6*1574126^2/(256^32 : ℚ)
```

## AspisRR.Round168.Fixed.campaign_satisfier

`lean/refine/AspisRR168End.lean:89`

```lean
theorem campaign_satisfier (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (callCode seedTape) ∧
    ConditionalTableLawFixed (Round47.simulator (callRuns seedTape)) 1 (callCode seedTape) ∧
    Round71.SourceOpeningBudget (callCode seedTape) ∧
    (∀ H, Round95.HonestRunsClassified (callCode seedTape) (run H ((T seedTape) D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase ((T seedTape) D))).1 ≤ Q) ∧
    (∀ H, (eval H (erase ((T seedTape) D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H ((T seedTape) D) = Q_S) ∧
    MissingTarget ((T seedTape) D) D 1 ∧
    Round160.FreshSaltInventory ((T seedTape) D) N (address seedTape) coord ∧ OutsideTarget ((T seedTape) D) D 1
```

## AspisRR.Round168.Fixed.END_instantiated

`lean/refine/AspisRR168End.lean:103`

```lean
theorem END_instantiated (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase ((T seedTape) D)) ≤
      lazyMean (erase ((T seedTape) D)) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own ((T seedTape) D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      1 + 6*1574126^2/(256^32 : ℚ) + (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 1
```

## AspisRR.Round168.Fixed.fold_cached

`lean/refine/AspisRR168Inventory.lean:17`

```lean
theorem fold_cached (H : Bytes → State) (log : List (Bytes × State))
    (tab : Table Bytes State) (a : Bytes)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (cached : tab a = some (H a) ∨ (a,H a) ∈ log) :
    (log.foldl (fun t av => put t av.1 av.2) tab) a = some (H a)
```

## AspisRR.Round168.Fixed.sample_read

`lean/refine/AspisRR168Inventory.lean:37`

```lean
theorem sample_read (seedTape : Nat → State) (H : Bytes → State) (a i : Nat) (bound : i < L) :
    ((derive seedTape) a i,H ((derive seedTape) a i)) ∈ (sampleLog seedTape) H a
```

## AspisRR.Round168.Fixed.sampled_salt

`lean/refine/AspisRR168Inventory.lean:44`

```lean
theorem sampled_salt (seedTape : Nat → State) (H : Bytes → State) (a i : Nat) (h : History) (bound : i < L) :
    (salts seedTape) ((sampled seedTape) H a h) (Round156.base a) i = H ((derive seedTape) a i)
```

## AspisRR.Round168.Fixed.sampled_agrees

`lean/refine/AspisRR168Inventory.lean:56`

```lean
theorem sampled_agrees (seedTape : Nat → State) (H : Bytes → State) (a : Nat) (h : History)
    (agree : TableAgrees H h.table) : TableAgrees H ((sampled seedTape) H a h).table
```

## AspisRR.Round168.Fixed.histories_agree

`lean/refine/AspisRR168Inventory.lean:62`

```lean
theorem histories_agree (seedTape : Nat → State) (H : Bytes → State) :
    TableAgrees H ((firstHistory seedTape) H).table ∧ TableAgrees H ((nextHistory seedTape) H).table
```

## AspisRR.Round168.Fixed.call_saved_meta

`lean/refine/AspisRR168Inventory.lean:68`

```lean
theorem call_saved_meta (seedTape : Nat → State) (H : Bytes → State) (h : History) (t : Tree) (l : Leaf)
    (saved : Round49.Saved (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun t l) :
    t = .C1 ∧ l.instanceId = (Round156.base h.replies.length).instanceId ∧
      l.salt = (salts seedTape) h (Round156.base h.replies.length) l.position ∧ l.position < L
```

## AspisRR.Round168.Fixed.actual_saved_meta

`lean/refine/AspisRR168Inventory.lean:76`

```lean
theorem actual_saved_meta (seedTape : Nat → State) (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H ((campaign seedTape) f D)).2.2.2 t l) :
    ∃ a, a ≤ 1 ∧ t = .C1 ∧ l.instanceId = (Round156.base a).instanceId ∧
      l.salt = H ((derive seedTape) a l.position) ∧ l.position < L
```

## AspisRR.Round168.Fixed.fresh_inventory

`lean/refine/AspisRR168Inventory.lean:94`

```lean
theorem fresh_inventory (seedTape : Nat → State) (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory ((campaign seedTape) f D) N (address seedTape) coord
```

## AspisRR.Round168.Fixed.reuse_join

`lean/refine/AspisRR168Join.lean:14`

```lean
theorem reuse_join (P : Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (coins : HonestIdeal.Coins) (f : Input) (c : JointCall SRun) (v : State)
    (gate : v = 0) (out : (run H P).2.1.1 = outcome f c v)
    (ok : (run H P).2.1.2 = true) (new : f.statement ≠ Round155.fixedPublic)
    (p : OraclePortCompactDraft.Parsed) (parsed : AspisOneTx.parseSummed f.stored = some p)
    (root : OraclePortBatchDraft.committedRoot p 1 ∈
      Round37.produced P Round47.drawn (eval H (erase P))) :
    Round154.reused P coins (run H P)
```

## AspisRR.Round168.actual_leaf_address

`lean/refine/AspisRR168LeafMap.lean:17`

```lean
theorem actual_leaf_address (coins : Fin coinCount) (salt labels : Fin Fixed.N → State)
    (distinct : Function.Injective salt) (H : Bytes → State) (i : Fin Fixed.N) :
    let K := complete (Round102.install (leafAddress salt) labels
      (Round102.install (address coins) salt emptyTable)) H
    Fixed.indexedAddress (expand (decodeCoins coins)) (Round156.base (i.val / Fixed.L)) K
      (i.val % Fixed.L) = leafAddress salt i
```

## AspisRR.Round168.Fixed.verifier_nonempty

`lean/refine/AspisRR168Masses.lean:17`

```lean
theorem verifier_nonempty (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (f : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f)).2 = true)
    (empty : f.stored = []) : False
```

## AspisRR.Round168.Fixed.off_gate_stored

`lean/refine/AspisRR168Masses.lean:30`

```lean
theorem off_gate_stored (seedTape : Nat → State) (f : Input) (H : Bytes → State) (off : H probe ≠ 0) :
    (outcome f ((secondTrack seedTape) H).2.1 (H probe)).forgery.stored = []
```

## AspisRR.Round168.Fixed.accepts_gate

`lean/refine/AspisRR168Masses.lean:37`

```lean
theorem accepts_gate (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (run H ((campaign seedTape) f D)).2.1.2 = true) : H probe = 0
```

## AspisRR.Round168.Fixed.acceptance_collision

`lean/refine/AspisRR168Masses.lean:44`

```lean
theorem acceptance_collision (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (run H ((T seedTape) D)).2.1.2 = true) : Round56.Collision 0 Q (run H ((T seedTape) D))
```

## AspisRR.Round168.Fixed.mass_inclusion

`lean/refine/AspisRR168Masses.lean:48`

```lean
theorem mass_inclusion (P : Trace SRun (Outcome × Bool)) (E F : Round56.Observation → Prop)
    (subset : ∀ H, E (run H P) → F (run H P)) : mass P E ≤ mass P F
```

## AspisRR.Round168.Fixed.reused_accepts

`lean/refine/AspisRR168Masses.lean:59`

```lean
theorem reused_accepts (P : Trace SRun (Outcome × Bool)) (z : Round56.Observation)
    (coins : HonestIdeal.Coins) (h : reused P coins z) : z.2.1.2 = true
```

## AspisRR.Round168.Fixed.residual_zero

`lean/refine/AspisRR168Masses.lean:62`

```lean
theorem residual_zero (P : Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder)
    (iv : State) (q : Nat) (coins : HonestIdeal.Coins)
    (subset : ∀ H, (run H P).2.1.2 = true → Round56.Collision iv q (run H P)) :
    mass P (Round117.acceptedResidual D iv q P coins) = 0
```

## AspisRR.Round168.Fixed.numerical_masses

`lean/refine/AspisRR168Masses.lean:70`

```lean
theorem numerical_masses (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    (delta ≤ mass ((T seedTape) D) (fun z => z.2.1.2 = true) ∧
      mass ((T seedTape) D) (fun z => z.2.1.2 = true) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (delta ≤ mass ((T seedTape) D) (reused ((T seedTape) D) coins) ∧
      mass ((T seedTape) D) (reused ((T seedTape) D) coins) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (delta ≤ mass ((T seedTape) D) (Round56.Collision 0 Q) ∧
      mass ((T seedTape) D) (Round56.Collision 0 Q) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (0 ≤ mass ((T seedTape) D) Round67.DuplicateHonestLeaf ∧
      mass ((T seedTape) D) Round67.DuplicateHonestLeaf ≤ (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ)) ∧
    (0 ≤ mass ((T seedTape) D) (Round162.AcceptedReuse D) ∧
      mass ((T seedTape) D) (Round162.AcceptedReuse D) ≤
        (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 6*1574126^2/(256^32 : ℚ))
```

## AspisRR.Round168.Fixed.residual_mass

`lean/refine/AspisRR168Masses.lean:89`

```lean
theorem residual_mass (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    mass ((T seedTape) D) (Round117.acceptedResidual D 0 Q ((T seedTape) D) coins) = 0
```

## AspisRR.Round168.campaign_eq

`lean/refine/AspisRR168Operational.lean:30`

```lean
theorem campaign_eq (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) :
    campaign coins f D = Fixed.campaign (expand (decodeCoins coins)) f D
```

## AspisRR.Round168.honest

`lean/refine/AspisRR168Operational.lean:35`

```lean
theorem honest (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified code (run H (campaign coins f D)).2.2.2
```

## AspisRR.Round168.budget

`lean/refine/AspisRR168Operational.lean:40`

```lean
theorem budget (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign coins f D))).1 ≤ Fixed.Q
```

## AspisRR.Round168.hashBudget

`lean/refine/AspisRR168Operational.lean:45`

```lean
theorem hashBudget (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign coins f D))).2.1.hashCalls ≤ 1
```

## AspisRR.Round168.samplerTotal

`lean/refine/AspisRR168Operational.lean:50`

```lean
theorem samplerTotal (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign coins f D) = Fixed.Q_S
```

## AspisRR.Round168.fresh_inventory

`lean/refine/AspisRR168Operational.lean:55`

```lean
theorem fresh_inventory (coins : Fin coinCount) (f : Input) (D : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory (campaign coins f D) Fixed.N (address coins) Fixed.coord
```

## AspisRR.Round168.current_premises

`lean/refine/AspisRR168Operational.lean:61`

```lean
theorem current_premises (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed coinCount (Round89.cellCount 18+75) code ∧
    ConditionalTableLawFixed (Round47.simulator runs) coinCount code ∧
    Round71.SourceOpeningBudget code ∧
    (∀ H, Round95.HonestRunsClassified code (run H (T coins D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (T coins D))).1 ≤ Fixed.Q) ∧
    (∀ H, (eval H (erase (T coins D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (T coins D) = Fixed.Q_S) ∧
    Round165.TerminalOnly.TerminalMissingTarget (T coins D) D 1 ∧
    Round160.FreshSaltInventory (T coins D) Fixed.N (address coins) Fixed.coord ∧
    OutsideTarget (T coins D) D 1
```

## AspisRR.Round168.Fixed.call_nonempty

`lean/refine/AspisRR168Satisfier.lean:17`

```lean
theorem call_nonempty (seedTape : Nat → State) (H : Bytes → State) (h : History) (agree : TableAgrees H h.table) :
    ∃ (l : Leaf) (e : Nat) (root : State),
      Round49.Saved (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun .C1 l ∧
      l.instanceId.attempt = h.replies.length ∧
      (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun.eventAt (Round89.cellCount 18) =
        some (.treeBuilt l.instanceId .C1 18 e root) ∧
      (Round71.openings (eval H ((callCode seedTape) 0 Round155.fixedPublic h)).2.privateRun).length = 2
```

## AspisRR.Round168.Fixed.two_source_calls

`lean/refine/AspisRR168Satisfier.lean:35`

```lean
theorem two_source_calls (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ (v w : Invocation SRun) (l m : Leaf) (e d : Nat) (root other : State),
      (run H ((campaign seedTape) f D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1 ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt l.instanceId .C1 18 e root) ∧
      w.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt m.instanceId .C1 18 d other) ∧
      (Round71.openings v.call.privateRun).length = 2 ∧
      (Round71.openings w.call.privateRun).length = 2
```

## AspisRR.Round168.positive_acceptance

`lean/refine/AspisRR168Satisfier.lean:70`

```lean
theorem positive_acceptance (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) :
    Fixed.delta ≤ mass (T coins D) (fun z => z.2.1.2 = true) ∧
    Fixed.delta ≤ mass (T coins D) (reused (T coins D) extractorCoins)
```

## AspisRR.Round168.average_positive_acceptance

`lean/refine/AspisRR168Satisfier.lean:77`

```lean
theorem average_positive_acceptance (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) :
    0 < averageMass (fun coins => T coins D) (fun _ z => z.2.1.2 = true) ∧
    0 < averageMass (fun coins => T coins D) (fun coins => reused (T coins D) extractorCoins)
```

## AspisRR.Round168.source_calls

`lean/refine/AspisRR168Satisfier.lean:88`

```lean
theorem source_calls (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ (v w : Invocation SRun) (l m : Leaf) (e d : Nat) (root other : State),
      (run H (T coins D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1 ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt l.instanceId .C1 18 e root) ∧
      w.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt m.instanceId .C1 18 d other) ∧
      (Round71.openings v.call.privateRun).length = 2 ∧
      (Round71.openings w.call.privateRun).length = 2
```

## AspisRR.Round168.terminal_gate

`lean/refine/AspisRR168Terminal.lean:19`

```lean
theorem terminal_gate (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (arm : Round164.TerminalArm D (run H (T coins D))) :
    H Fixed.probe = 0
```

## AspisRR.Round168.terminal_mass

`lean/refine/AspisRR168Terminal.lean:28`

```lean
theorem terminal_mass (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) :
    mass (T coins D) (Round164.TerminalArm D) ≤ 1/(2:ℚ)^256
```

## AspisRR.Round168.terminalEps_formula

`lean/refine/AspisRR168Terminal.lean:64`

```lean
theorem terminalEps_formula (B C_H k Q : Nat) :
    terminalEps B C_H k Q =
      64*((C_H:ℚ)+k*Round133.C_V)*B/(2:ℚ)^256 +
      (Q:ℚ)*2/(2:ℚ)^256 + (Nat.choose 524288 2:ℚ)/(2:ℚ)^256
```

## AspisRR.Round168.terminal_target

`lean/refine/AspisRR168Terminal.lean:73`

```lean
theorem terminal_target (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) :
    Round165.TerminalOnly.TerminalMissingTarget (T coins D) D
      (terminalEps Fixed.N 0 1 Fixed.Q)
```

## AspisRR.Round168.terminal_eps_lt_one

`lean/refine/AspisRR168Terminal.lean:81`

```lean
theorem terminal_eps_lt_one : terminalEps Fixed.N 0 1 Fixed.Q < 1
```

## AspisRR.Round168.average_terminal_target

`lean/refine/AspisRR168Terminal.lean:85`

```lean
theorem average_terminal_target (D : LiteralByteProtocol.Decoder) :
    Round165.TerminalOnly.AverageTerminalMissingTarget (fun coins => T coins D) D
      (terminalEps Fixed.N 0 1 Fixed.Q)
```

## AspisRR.Round168.END

`lean/refine/AspisRR168Terminal.lean:92`

```lean
theorem END (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : OutsideTarget (T coins D) D eps_outside) :
    weakMass (erase (T coins D)) ≤
      lazyMean (erase (T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T coins D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Fixed.N 0 1 Fixed.Q + 6*1574126^2/(256^32:ℚ) +
      (Nat.choose 524288 2:ℚ)/(256^32:ℚ) + eps_outside
```

## AspisRR.Round168.derivation_length

`lean/refine/AspisRR168Transport.lean:21`

```lean
theorem derivation_length (coins : Fin coinCount) (i : Fin Fixed.N) :
    (address coins i).length = 138
```

## AspisRR.Round168.derivation_leaf_separate

`lean/refine/AspisRR168Transport.lean:25`

```lean
theorem derivation_leaf_separate (coins : Fin coinCount) (salt : Fin Fixed.N → State)
    (i j : Fin Fixed.N) : address coins i ≠ leafAddress salt j
```

## AspisRR.Round168.adaptive_law

`lean/refine/AspisRR168Transport.lean:33`

```lean
theorem adaptive_law (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (E : Round56.Observation → Prop) :
    Round154.mass (T coins D) E = mean (fun salt : Fin Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin Fixed.N → State =>
        lazyMean (Round104.materialize (T coins D))
          (Round102.install (leafAddress salt) labels
            (Round102.install (address coins) salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize (T coins D))
        (Round102.install (address coins) salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0))
```

## AspisRR.Round168.salt_tape_law

`lean/refine/AspisRR168Transport.lean:58`

```lean
theorem salt_tape_law (D : LiteralByteProtocol.Decoder) (E : Round56.Observation → Prop) :
    mean (fun coins : Fin coinCount => Round154.mass (T coins D) E) =
    mean (fun salt : Fin Fixed.N → State => mean (fun coins : Fin coinCount =>
      if Function.Injective salt then mean (fun labels : Fin Fixed.N → State =>
        lazyMean (Round104.materialize (T coins D))
          (Round102.install (leafAddress salt) labels
            (Round102.install (address coins) salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize (T coins D))
        (Round102.install (address coins) salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0)))
```

## AspisRR.Round168.derive_seed

`lean/refine/AspisRR168Transport.lean:76`

```lean
theorem derive_seed (t : SeedTape) (a i : Nat) :
    seedCandidate (Fixed.derive (expand t) a i) = bytes (expand t a)
```

## AspisRR.Round168.derivation_is_seed_guess

`lean/refine/AspisRR168Transport.lean:88`

```lean
theorem derivation_is_seed_guess (t : SeedTape) (a i : Nat) :
    Round167.secretInput t seedCandidate (Fixed.derive (expand t) a i)
```

## AspisRR.Round168.reference_derivation_bound

`lean/refine/AspisRR168Transport.lean:96`

```lean
theorem reference_derivation_bound {O : Type} (Q : Nat) (p : Program Bytes State O)
    (base : Table Bytes State)
    (budget : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun t : SeedTape => lazyMean p base (fun r =>
      if ∃ a i answer, (Fixed.derive (expand t) a i,answer) ∈ r.1
        then (1:ℚ) else 0)) ≤ (Q:ℚ)*2/(2:ℚ)^256
```

## AspisRR.Round168.honest_boundary_blindness

`lean/refine/AspisRR168Transport.lean:125`

```lean
theorem honest_boundary_blindness {O : Type} (danger : Bytes → Prop)
    (entries : List (Bytes × State)) (base : Table Bytes State)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program Bytes State O)
    (score : View Bytes State (Option O) → ℚ) :
    lazyMean (Round167.stopBefore danger p) (Round167.cacheWrites entries base) score =
      lazyMean (Round167.stopBefore danger p) base score
```

## AspisRR.Round168.Fixed.tracked_source

`lean/refine/AspisRR168Views.lean:28`

```lean
theorem tracked_source (seedTape : Nat → State) (H : Bytes → State) :
    ((firstTrack seedTape) H).1 = (jointLog seedTape) (base 0) 18 H Round155.fixedPublic ∧
    ((secondTrack seedTape) H).1 = (jointLog seedTape) (base 1) 18 H Round155.fixedPublic ∧
    ((firstTrack seedTape) H).2.1 = Round47.replay Round155.fixedPublic ((firstHistory seedTape) H)
      {(jointRun seedTape) (base 0) 18 H Round155.fixedPublic with
        result := some (Round155.proofInput Round155.fixedPublic ((indexedValue seedTape) (base 0) H 18 0))} ∧
    ((secondTrack seedTape) H).2.1 = Round47.replay Round155.fixedPublic ((nextHistory seedTape) H)
      {(jointRun seedTape) (base 1) 18 H Round155.fixedPublic with
        result := some (Round155.proofInput Round155.fixedPublic ((indexedValue seedTape) (base 1) H 18 0))}
```

## AspisRR.Round168.Fixed.root_drawn

`lean/refine/AspisRR168Views.lean:46`

```lean
theorem root_drawn (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    (Round163Core.indexedValue σ) b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {(Round163Core.jointRun σ) b (n+1) K x with result := result})).roots
```

## AspisRR.Round168.Fixed.joint_root_drawn

`lean/refine/AspisRR168Views.lean:65`

```lean
theorem joint_root_drawn (seedTape : Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    (indexedValue seedTape) b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {(jointRun seedTape) b (n+1) K x with result := result})).roots
```

## AspisRR.Round168.Fixed.joint_marker

`lean/refine/AspisRR168Views.lean:71`

```lean
theorem joint_marker (seedTape : Nat → State) (b : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    ((jointRun seedTape) b n K x).eventAt (Round89.cellCount n) = some (.treeBuilt b.instanceId .C1 n
      ((indexedBuild seedTape) b K ((indexedValue seedTape) b K n 0) n 0 0).event ((indexedValue seedTape) b K n 0))
```

## AspisRR.Round168.Fixed.indexed_no_challenge

`lean/refine/AspisRR168Views.lean:76`

```lean
theorem indexed_no_challenge (seedTape : Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ (indexedLog seedTape) b K n 0
```

## AspisRR.Round168.Fixed.address_length

`lean/refine/AspisRR168Views.lean:80`

```lean
theorem address_length (seedTape : Nat → State) (b : Leaf) (H : Bytes → State) (i : Nat) : ((indexedAddress seedTape) b H i).length = 514
```

## AspisRR.Round168.Fixed.run_decision

`lean/refine/AspisRR168Witness.lean:19`

```lean
theorem run_decision (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H ((campaign seedTape) f D)).2.1.2 = (eval H ((terminal seedTape) f D H)).2
```

## AspisRR.Round168.Fixed.terminal_at_gate

`lean/refine/AspisRR168Witness.lean:25`

```lean
theorem terminal_at_gate (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) :
    (terminal seedTape) f D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f
```

## AspisRR.Round168.Fixed.accepts_witness

`lean/refine/AspisRR168Witness.lean:30`

```lean
theorem accepts_witness (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    (run HonestCausalSchedule.H ((T seedTape) D)).2.1.2 = true
```

## AspisRR.Round168.Fixed.core_zero

`lean/refine/AspisRR168Witness.lean:36`

```lean
theorem core_zero (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    Round163Core.indexedValue σ b HonestCausalSchedule.H n i = 0
```

## AspisRR.Round168.Fixed.indexed_zero

`lean/refine/AspisRR168Witness.lean:44`

```lean
theorem indexed_zero (seedTape : Nat → State) (b : Leaf) (n i : Nat) : (indexedValue seedTape) b HonestCausalSchedule.H n i = 0
```

## AspisRR.Round168.Fixed.produced_zero

`lean/refine/AspisRR168Witness.lean:48`

```lean
theorem produced_zero (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) :
    0 ∈ Round37.produced ((T seedTape) D) Round47.drawn (eval HonestCausalSchedule.H (erase ((T seedTape) D)))
```

## AspisRR.Round168.Fixed.reused_witness

`lean/refine/AspisRR168Witness.lean:57`

```lean
theorem reused_witness (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    Round154.reused ((T seedTape) D) coins (run HonestCausalSchedule.H ((T seedTape) D))
```

