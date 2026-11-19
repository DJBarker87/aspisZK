# Round 163 theorem statements

All statements are model mathematics. The enclosing sections are noncomputable; autoImplicit is false. No ambient Prop hypotheses or typeclass premises are hidden. D, coins, programs, tables, salt functions and coordinates are data. The explicit helper preconditions are retained below; all END premises are discharged in campaign_satisfier and END_instantiated.

## AspisRR.Round163.numerical_Q

`lean/refine/AspisRR163Budgets.lean:19`; source sha256 `acd8386a1e8181ad4c62ae8e631031974ce954d1ea959e4c55fd9079ba863216`.

```lean
theorem numerical_Q : Q = 1574126
```

## AspisRR.Round163.sampleLog_length

`lean/refine/AspisRR163Budgets.lean:21`; source sha256 `acd8386a1e8181ad4c62ae8e631031974ce954d1ea959e4c55fd9079ba863216`.

```lean
theorem sampleLog_length (H : Bytes → State) (a : Nat) : (sampleLog H a).length = L+1
```

## AspisRR.Round163.budget

`lean/refine/AspisRR163Budgets.lean:24`; source sha256 `acd8386a1e8181ad4c62ae8e631031974ce954d1ea959e4c55fd9079ba863216`.

```lean
theorem budget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign input D))).1 ≤ Q
```

## AspisRR.Round163.samplerTotal

`lean/refine/AspisRR163Budgets.lean:40`; source sha256 `acd8386a1e8181ad4c62ae8e631031974ce954d1ea959e4c55fd9079ba863216`.

```lean
theorem samplerTotal (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign input D) = Q_S
```

## AspisRR.Round163.actual_structured

`lean/refine/AspisRR163Budgets.lean:53`; source sha256 `acd8386a1e8181ad4c62ae8e631031974ce954d1ea959e4c55fd9079ba863216`.

```lean
theorem actual_structured (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun) (mem : v ∈ (run H (campaign input D)).2.2.2) :
    Round68.RunSavesStructured v.call.privateRun
```

## AspisRR.Round163.ownerBound

`lean/refine/AspisRR163Budgets.lean:66`; source sha256 `acd8386a1e8181ad4c62ae8e631031974ce954d1ea959e4c55fd9079ba863216`.

```lean
theorem ownerBound (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign input D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1
```

## AspisRR.Round163.hashBudget

`lean/refine/AspisRR163Budgets.lean:75`; source sha256 `acd8386a1e8181ad4c62ae8e631031974ce954d1ea959e4c55fd9079ba863216`.

```lean
theorem hashBudget (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase (campaign input D))).2.1.hashCalls ∧
    (eval H (erase (campaign input D))).2.1.hashCalls ≤ 1
```

## AspisRR.Round163.sampled_eval

`lean/refine/AspisRR163Campaign.lean:25`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem sampled_eval (H : Bytes → State) (a : Nat) (h : History) :
    eval H (track (sample a 0) h) = (sampleLog H a,(Round155.fixedPublic,sampled H a h))
```

## AspisRR.Round163.shape

`lean/refine/AspisRR163Campaign.lean:49`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem shape (f : Input) (D : LiteralByteProtocol.Decoder) :
    campaign f D =
      seq (lift .sampler (track (sample 0 0) initial)) fun xh =>
        seq (lift .simulator (track (callCode 0 xh.1 xh.2) xh.2)) fun rh =>
          .visit xh.1 xh.2 rh.1
            (seq (lift .sampler (track (sample 1 0)
              ⟨rh.2.table,rh.2.log,rh.2.replies ++ [rh.1.reply]⟩)) fun yh =>
              seq (lift .simulator (track (callCode 0 yh.1 yh.2) yh.2)) fun sh =>
                .visit yh.1 yh.2 sh.1
                  (.ask .adversary probe fun v =>
                    Round154.Toy.finish
                      ⟨if v = 0 then f else sh.1.reply.getD (Round155.fallback Round155.fixedPublic),
                        [yh.1,xh.1],[yh.1,xh.1],1,2⟩
                      (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
                        (if v = 0 then f else sh.1.reply.getD (Round155.fallback Round155.fixedPublic)))))
```

## AspisRR.Round163.actual

`lean/refine/AspisRR163Campaign.lean:67`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem actual (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).1 =
      sampleLog H 0 ++ (firstTrack H).1 ++ sampleLog H 1 ++ (secondTrack H).1 ++
        (probe,H probe) :: (eval H (terminal f D H)).1 ∧
    (run H (campaign f D)).2.1.1 = outcome f (secondTrack H).2.1 (H probe) ∧
    (run H (campaign f D)).2.2.2 =
      [⟨Round155.fixedPublic,firstHistory H,(firstTrack H).2.1,
        sampleLog H 1 ++ (secondTrack H).1 ++ (probe,H probe) :: (eval H (terminal f D H)).1⟩,
       ⟨Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,
        (probe,H probe) :: (eval H (terminal f D H)).1⟩]
```

## AspisRR.Round163.ledger_lengths

`lean/refine/AspisRR163Campaign.lean:83`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem ledger_lengths (H : Bytes → State) :
    (firstHistory H).replies.length = 0 ∧ (nextHistory H).replies.length = 1
```

## AspisRR.Round163.call_ids

`lean/refine/AspisRR163Campaign.lean:88`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem call_ids (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length
```

## AspisRR.Round163.honest

`lean/refine/AspisRR163Campaign.lean:96`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem honest (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified callCode (run H (campaign f D)).2.2.2
```

## AspisRR.Round163.outcome_hash

`lean/refine/AspisRR163Campaign.lean:123`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem outcome_hash (f : Input) (c : JointCall SRun) (v : State) :
    (outcome f c v).hashCalls = 1
```

## AspisRR.Round163.hash_calls

`lean/refine/AspisRR163Campaign.lean:126`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem hash_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign f D))).2.1.hashCalls = 1
```

## AspisRR.Round163.two_calls

`lean/refine/AspisRR163Campaign.lean:131`; source sha256 `7f3075659b2b9dbac1721bc5458e57cd5facf9401db1785a37b9805c408d2480`.

```lean
theorem two_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).2.2.2.length = 2
```

## AspisRR.Round163Core.indexed_leaf_mem

`lean/refine/AspisRR163Chain.lean:15`; source sha256 `2aaaec1c22497fc8d0fc586606084b9b2da7881e96ed2793ca95a8d38ee2fe9c`.

```lean
theorem indexed_leaf_mem (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedAddress σ) base 0,K ((indexedAddress σ) base 0)) ∈ (indexedLog σ) base K n 0
```

## AspisRR.Round163Core.indexed_second_mem

`lean/refine/AspisRR163Chain.lean:21`; source sha256 `2aaaec1c22497fc8d0fc586606084b9b2da7881e96ed2793ca95a8d38ee2fe9c`.

```lean
theorem indexed_second_mem (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedAddress σ) base 1,K ((indexedAddress σ) base 1)) ∈ (indexedLog σ) base K (n+1) 0
```

## AspisRR.Round163Core.joint_marker

`lean/refine/AspisRR163Chain.lean:27`; source sha256 `2aaaec1c22497fc8d0fc586606084b9b2da7881e96ed2793ca95a8d38ee2fe9c`.

```lean
theorem joint_marker (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    ((jointRun σ) base n K x).eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
      ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event ((indexedValue σ) base K n 0))
```

## AspisRR.Round163Core.joint_chain_read

`lean/refine/AspisRR163Chain.lean:33`; source sha256 `2aaaec1c22497fc8d0fc586606084b9b2da7881e96ed2793ca95a8d38ee2fe9c`.

```lean
theorem joint_chain_read (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (K : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x ((indexedValue σ) base K n 0) Round87.payload 71)[i]? = some (a,v)) :
    ∃ k, Round89.ReadOfKind x h (Round47.replay x h ((jointRun σ) base n K x))
      ((jointLog σ) base n K x) (cellCount n+i) a v k
```

## AspisRR.Round163Core.joint_log_classified

`lean/refine/AspisRR163Chain.lean:55`; source sha256 `2aaaec1c22497fc8d0fc586606084b9b2da7881e96ed2793ca95a8d38ee2fe9c`.

```lean
theorem joint_log_classified (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : ((jointLog σ) base n (complete h.table H) x)[i]? = some (a,v)) :
    ∃ k, Round89.ReadOfKind x h (Round47.replay x h ((jointRun σ) base n (complete h.table H) x))
      ((jointLog σ) base n (complete h.table H) x) i a v k
```

## AspisRR.Round163Core.joint_log_chained

`lean/refine/AspisRR163Chain.lean:109`; source sha256 `2aaaec1c22497fc8d0fc586606084b9b2da7881e96ed2793ca95a8d38ee2fe9c`.

```lean
theorem joint_log_chained (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round77.LogTranscriptChained x ((jointLog σ) base n K x)
```

## AspisRR.Round163Core.joint_wellformed

`lean/refine/AspisRR163Classified.lean:15`; source sha256 `6b570cf58292e5fc05e14e449bb8f27168f580226b2c838a61b84b2c8fd1ab9d`.

```lean
theorem joint_wellformed (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    WellFormedTree x h ((jointRun σ) base n (complete h.table H) x)
```

## AspisRR.Round163Core.joint_structured

`lean/refine/AspisRR163Classified.lean:22`; source sha256 `6b570cf58292e5fc05e14e449bb8f27168f580226b2c838a61b84b2c8fd1ab9d`.

```lean
theorem joint_structured (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round68.RunSavesStructured ((jointRun σ) base n K x)
```

## AspisRR.Round163Core.joint_satisfier

`lean/refine/AspisRR163Classified.lean:35`; source sha256 `6b570cf58292e5fc05e14e449bb8f27168f580226b2c838a61b84b2c8fd1ab9d`.

```lean
theorem joint_satisfier (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18) :
    Round89.HonestRunsClassified ((jointCode σ) base n)
```

## AspisRR.Round163Core.query_events_reads

`lean/refine/AspisRR163Classified.lean:64`; source sha256 `6b570cf58292e5fc05e14e449bb8f27168f580226b2c838a61b84b2c8fd1ab9d`.

```lean
theorem query_events_reads (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State))
    (frameable : ∀ av ∈ log, ∃ f : OwnFrame, frameAddress x f = av.1) :
    allReads x (log.map (Round87.queryEvent x)) = log
```

## AspisRR.Round163Core.joint_raw_log

`lean/refine/AspisRR163Classified.lean:75`; source sha256 `6b570cf58292e5fc05e14e449bb8f27168f580226b2c838a61b84b2c8fd1ab9d`.

```lean
theorem joint_raw_log (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads x ((jointRun σ) base n K x).erase.events = (jointLog σ) base n K x
```

## AspisRR.Round163Core.joint_replay_log

`lean/refine/AspisRR163Classified.lean:102`; source sha256 `6b570cf58292e5fc05e14e449bb8f27168f580226b2c838a61b84b2c8fd1ab9d`.

```lean
theorem joint_replay_log (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    (eval (complete h.table H) ((jointCode σ) base n () x h)).2.log =
      (eval (complete h.table H) ((jointCode σ) base n () x h)).1
```

## AspisRR.Round163Core.indexed_marker

`lean/refine/AspisRR163Completed.lean:20`; source sha256 `c53cabd2a2f8aa23e8e014c1b00ba4a6b5d7c155ef5d121327152792c52f67b2`.

```lean
theorem indexed_marker (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedRun σ) base K n).eventAt (cellCount n) =
      some (.treeBuilt base.instanceId .C1 n
        ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event ((indexedValue σ) base K n 0))
```

## AspisRR.Round163Core.indexed_run_lookup

`lean/refine/AspisRR163Completed.lean:26`; source sha256 `c53cabd2a2f8aa23e8e014c1b00ba4a6b5d7c155ef5d121327152792c52f67b2`.

```lean
theorem indexed_run_lookup (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n j : Nat) (e : SEvent)
    (hit : ((indexedRun σ) base K n).eventAt j = some e) :
    (IndexedReceipt σ) base K ((indexedValue σ) base K n 0) n 0 0 j e ∨
      j = cellCount n ∧ e = .treeBuilt base.instanceId .C1 n
        ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event ((indexedValue σ) base K n 0)
```

## AspisRR.Round163Core.indexed_run_reads

`lean/refine/AspisRR163Completed.lean:41`; source sha256 `c53cabd2a2f8aa23e8e014c1b00ba4a6b5d7c155ef5d121327152792c52f67b2`.

```lean
theorem indexed_run_reads (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    allReads x ((indexedRun σ) base K n).erase.events = (indexedLog σ) base K n 0
```

## AspisRR.Round163Core.indexed_run_wellformed

`lean/refine/AspisRR163Completed.lean:47`; source sha256 `c53cabd2a2f8aa23e8e014c1b00ba4a6b5d7c155ef5d121327152792c52f67b2`.

```lean
theorem indexed_run_wellformed (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat)
    (x : Public) (h : History) (agree : TableAgrees K h.table) :
    WellFormedTree x h ((indexedRun σ) base K n)
```

## AspisRR.Round163Core.indexed_lookup

`lean/refine/AspisRR163Coverage.lean:26`; source sha256 `520bc261aa179d4d9c234a8646e831c4de054f961e68c1c1ffd8ac5dc6732429`.

```lean
theorem indexed_lookup (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off j : Nat) (e : SEvent)
    (hit : ((indexedEvents σ) base K root n i off)[j]? = some e) :
    (IndexedReceipt σ) base K root n i off j e
```

## AspisRR.Round163.terminal_cut

`lean/refine/AspisRR163Cuts.lean:22`; source sha256 `eecc7db6672b29040bdc2846cd9f77533b3e9289bcbeba3adbd3019272c037ab`.

```lean
theorem terminal_cut (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace input D H) (prefixLog H)
      (run H (campaign input D)).2.2.2) :
    f ∈ Round72.cuts H (campaign input D) [] [] ∧ f.origin = .verifier ∧
      f.beforeCalls = (run H (campaign input D)).2.2.2 ∧
      ∀ av ∈ (secondTrack H).1, av ∈ f.beforeLog
```

## AspisRR.Round163.source_sub

`lean/refine/AspisRR163Cuts.lean:57`; source sha256 `eecc7db6672b29040bdc2846cd9f77533b3e9289bcbeba3adbd3019272c037ab`.

```lean
theorem source_sub (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : ∀ av ∈ jointLog (base b) 18 H Round155.fixedPublic,
      av ∈ (run H (campaign input D)).1
```

## AspisRR.Round163.derive_length

`lean/refine/AspisRR163Cuts.lean:68`; source sha256 `eecc7db6672b29040bdc2846cd9f77533b3e9289bcbeba3adbd3019272c037ab`.

```lean
theorem derive_length (a i : Nat) : (derive a i).length = 138
```

## AspisRR.Round163.sample_no_challenge

`lean/refine/AspisRR163Cuts.lean:72`; source sha256 `eecc7db6672b29040bdc2846cd9f77533b3e9289bcbeba3adbd3019272c037ab`.

```lean
theorem sample_no_challenge (H : Bytes → State) (a : Nat) (s v : State) :
    (Fixed.challengeInput s,v) ∉ sampleLog H a
```

## AspisRR.Round163.chain_sub

`lean/refine/AspisRR163Cuts.lean:84`; source sha256 `eecc7db6672b29040bdc2846cd9f77533b3e9289bcbeba3adbd3019272c037ab`.

```lean
theorem chain_sub (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : BuildRecorded H (run H (campaign input D)).1 Round155.fixedPublic
      (indexedValue (base b) H 18 0) Round87.payload 71
```

## AspisRR.Round163.prefix_fresh

`lean/refine/AspisRR163Cuts.lean:94`; source sha256 `eecc7db6672b29040bdc2846cd9f77533b3e9289bcbeba3adbd3019272c037ab`.

```lean
theorem prefix_fresh (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign input D)))) : ∀ v, (queryAddress H,v) ∉ prefixLog H
```

## AspisRR.Round163.eligible_cut

`lean/refine/AspisRR163Cuts.lean:148`; source sha256 `eecc7db6672b29040bdc2846cd9f77533b3e9289bcbeba3adbd3019272c037ab`.

```lean
theorem eligible_cut (input : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign input D))))
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace input D H) (prefixLog H) (run H (campaign input D)).2.2.2)
    (addr : f.address = queryAddress H) (fresh : ∀ v, (f.address,v) ∉ f.beforeLog) :
    ∃ s, Round110.selector (Round105.prefixOfCut f) = some s
```

## AspisRR.Round163.derive_frame

`lean/refine/AspisRR163Derivation.lean:26`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem derive_frame (x : Public) (a i : Nat) : Round84.Frame x .tagged (derive a i)
```

## AspisRR.Round163.derive_injective

`lean/refine/AspisRR163Derivation.lean:30`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem derive_injective (a b i j : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hi : i < L) (hj : j < L) (eq : derive a i = derive b j) : a = b ∧ i = j
```

## AspisRR.Round163.address_injective

`lean/refine/AspisRR163Derivation.lean:42`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem address_injective : Function.Injective address
```

## AspisRR.Round163.readAll_eval

`lean/refine/AspisRR163Derivation.lean:62`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem readAll_eval (H : Bytes → State) (rest : List Bytes) :
    eval H (readAll rest) = (rest.map (fun a => (a,H a)),())
```

## AspisRR.Round163.sample_eval

`lean/refine/AspisRR163Derivation.lean:68`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem sample_eval (H : Bytes → State) (a : Nat) :
    eval H (sample a 0) = ((inputs a).map (fun z => (z,H z)) ++ [([],H [])],Round155.fixedPublic)
```

## AspisRR.Round163.sample_length

`lean/refine/AspisRR163Derivation.lean:72`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem sample_length (H : Bytes → State) (a : Nat) : (eval H (sample a 0)).1.length = L+1
```

## AspisRR.Round163.call_provider

`lean/refine/AspisRR163Derivation.lean:86`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem call_provider : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode
```

## AspisRR.Round163.call_law

`lean/refine/AspisRR163Derivation.lean:89`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem call_law : ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode
```

## AspisRR.Round163.call_sourceBudget

`lean/refine/AspisRR163Derivation.lean:98`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem call_sourceBudget : Round71.SourceOpeningBudget callCode
```

## AspisRR.Round163.call_classified

`lean/refine/AspisRR163Derivation.lean:101`; source sha256 `8183f7494303824dc98c71f1a99fc8067c7c0aaaf9ce75118c7a69a6aae2951a`.

```lean
theorem call_classified : Round89.HonestRunsClassified callCode
```

## AspisRR.Round163.delta_positive

`lean/refine/AspisRR163End.lean:18`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem delta_positive : 0 < delta
```

## AspisRR.Round163.atom_lower

`lean/refine/AspisRR163End.lean:21`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem atom_lower (P : Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (E : Round56.Observation → Prop) (hit : E (run H P))
    (cap : firstReads emptyTable (eval H (erase P)).1 ≤ Q) : delta ≤ mass P E
```

## AspisRR.Round163.positive_acceptance

`lean/refine/AspisRR163End.lean:37`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem positive_acceptance (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    delta ≤ mass (T D) (fun z => z.2.1.2 = true) ∧
    delta ≤ mass (T D) (reused (T D) coins)
```

## AspisRR.Round163.probe_read

`lean/refine/AspisRR163End.lean:43`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem probe_read (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    probe ∈ (eval H (erase (campaign f D))).1.map Prod.fst
```

## AspisRR.Round163.gate_collision

`lean/refine/AspisRR163End.lean:50`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem gate_collision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) : Round56.Collision 0 Q (run H (campaign f D))
```

## AspisRR.Round163.collision_bounds

`lean/refine/AspisRR163End.lean:58`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem collision_bounds (D : LiteralByteProtocol.Decoder) :
    delta ≤ mass (T D) (Round56.Collision 0 Q) ∧
      mass (T D) (Round56.Collision 0 Q) ≤ 6*1574126^2/(256^32 : ℚ)
```

## AspisRR.Round163.duplicate_bounds

`lean/refine/AspisRR163End.lean:67`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem duplicate_bounds (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (T D) Round67.DuplicateHonestLeaf ∧
      mass (T D) Round67.DuplicateHonestLeaf ≤ (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ)
```

## AspisRR.Round163.accepted_reuse_bounds

`lean/refine/AspisRR163End.lean:75`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem accepted_reuse_bounds (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (T D) (Round162.AcceptedReuse D) ∧
      mass (T D) (Round162.AcceptedReuse D) ≤
        (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 6*1574126^2/(256^32 : ℚ)
```

## AspisRR.Round163.campaign_satisfier

`lean/refine/AspisRR163End.lean:88`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem campaign_satisfier (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode ∧
    ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode ∧
    Round71.SourceOpeningBudget callCode ∧
    (∀ H, Round95.HonestRunsClassified callCode (run H (T D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (T D))).1 ≤ Q) ∧
    (∀ H, (eval H (erase (T D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (T D) = Q_S) ∧
    MissingTarget (T D) D 1 ∧
    Round160.FreshSaltInventory (T D) N address coord ∧ OutsideTarget (T D) D 1
```

## AspisRR.Round163.END_instantiated

`lean/refine/AspisRR163End.lean:102`; source sha256 `615cbb46fe793a5d65d41d381376a52ac7651f7ad2b89fab1ebab22c23f68c6c`.

```lean
theorem END_instantiated (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (T D)) ≤
      lazyMean (erase (T D)) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      1 + 6*1574126^2/(256^32 : ℚ) + (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 1
```

## AspisRR.Round163.fold_cached

`lean/refine/AspisRR163Inventory.lean:16`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem fold_cached (H : Bytes → State) (log : List (Bytes × State))
    (tab : Table Bytes State) (a : Bytes)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (cached : tab a = some (H a) ∨ (a,H a) ∈ log) :
    (log.foldl (fun t av => put t av.1 av.2) tab) a = some (H a)
```

## AspisRR.Round163.sample_read

`lean/refine/AspisRR163Inventory.lean:36`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem sample_read (H : Bytes → State) (a i : Nat) (bound : i < L) :
    (derive a i,H (derive a i)) ∈ sampleLog H a
```

## AspisRR.Round163.sampled_salt

`lean/refine/AspisRR163Inventory.lean:43`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem sampled_salt (H : Bytes → State) (a i : Nat) (h : History) (bound : i < L) :
    salts (sampled H a h) (Round156.base a) i = H (derive a i)
```

## AspisRR.Round163.sampled_agrees

`lean/refine/AspisRR163Inventory.lean:55`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem sampled_agrees (H : Bytes → State) (a : Nat) (h : History)
    (agree : TableAgrees H h.table) : TableAgrees H (sampled H a h).table
```

## AspisRR.Round163.histories_agree

`lean/refine/AspisRR163Inventory.lean:61`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem histories_agree (H : Bytes → State) :
    TableAgrees H (firstHistory H).table ∧ TableAgrees H (nextHistory H).table
```

## AspisRR.Round163.call_saved_meta

`lean/refine/AspisRR163Inventory.lean:67`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem call_saved_meta (H : Bytes → State) (h : History) (t : Tree) (l : Leaf)
    (saved : Round49.Saved (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun t l) :
    t = .C1 ∧ l.instanceId = (Round156.base h.replies.length).instanceId ∧
      l.salt = salts h (Round156.base h.replies.length) l.position ∧ l.position < L
```

## AspisRR.Round163.actual_saved_meta

`lean/refine/AspisRR163Inventory.lean:75`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem actual_saved_meta (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (campaign f D)).2.2.2 t l) :
    ∃ a, a ≤ 1 ∧ t = .C1 ∧ l.instanceId = (Round156.base a).instanceId ∧
      l.salt = H (derive a l.position) ∧ l.position < L
```

## AspisRR.Round163.fresh_inventory

`lean/refine/AspisRR163Inventory.lean:93`; source sha256 `253386227a270da20a01196fe241b030dc3b1a0b8b90efb635489937f0d25520`.

```lean
theorem fresh_inventory (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) :
    Round160.FreshSaltInventory (campaign f D) N address coord
```

## AspisRR.Round163.reuse_join

`lean/refine/AspisRR163Join.lean:13`; source sha256 `43383a32fefa78d0e057a5388ee330bdc7b2d6cadaed30c2de6c780102f839eb`.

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

## AspisRR.Round163Core.indexed_recover

`lean/refine/AspisRR163Joint.lean:15`; source sha256 `750a3b55c187dae8bc4e76354a2c14abb09ad061e77944f598a7f76c3702c162`.

```lean
theorem indexed_recover (σ : Leaf → Nat → State) (base : Leaf) (K J : Bytes → State) (n i : Nat)
    (agree : ∀ a v, (a,v) ∈ (indexedLog σ) base K n i → J a = K a) :
    (indexedValue σ) base J n i = (indexedValue σ) base K n i ∧
    ∀ root off,
      (indexedBuild σ) base J root n i off = (indexedBuild σ) base K root n i off ∧
      (indexedEvents σ) base J root n i off = (indexedEvents σ) base K root n i off
```

## AspisRR.Round163Core.joint_eval

`lean/refine/AspisRR163Joint.lean:73`; source sha256 `750a3b55c187dae8bc4e76354a2c14abb09ad061e77944f598a7f76c3702c162`.

```lean
theorem joint_eval (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
    eval K ((jointProgram σ) base n x h) = ((jointLog σ) base n K x,Round47.replay x h ((jointRun σ) base n K x))
```

## AspisRR.Round163Core.replay_output

`lean/refine/AspisRR163Law.lean:19`; source sha256 `5b651fda524b0c3d15108f0a1da3ffbe95cabad3dd07afe04ceaf82728e51d00`.

```lean
theorem replay_output (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    (eval H ((codeAt σ) base n 0 x h)).2 =
      Round47.replay x h (eval H ((codeAt σ) base n 0 x h)).2.privateRun
```

## AspisRR.Round163Core.lawAt

`lean/refine/AspisRR163Law.lean:29`; source sha256 `5b651fda524b0c3d15108f0a1da3ffbe95cabad3dd07afe04ceaf82728e51d00`.

```lean
theorem lawAt (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    ConditionalTableLawFixed (Round47.simulator ((runsAt σ) base n)) 1 ((codeAt σ) base n)
```

## AspisRR.Round163Core.providerAt

`lean/refine/AspisRR163Law.lean:48`; source sha256 `5b651fda524b0c3d15108f0a1da3ffbe95cabad3dd07afe04ceaf82728e51d00`.

```lean
theorem providerAt (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    ChronologicalProviderFixed 1 (cellCount n+75) ((codeAt σ) base n)
```

## AspisRR.Round163Core.law

`lean/refine/AspisRR163Law.lean:73`; source sha256 `5b651fda524b0c3d15108f0a1da3ffbe95cabad3dd07afe04ceaf82728e51d00`.

```lean
theorem law (σ : Leaf → Nat → State) (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator ((runs σ) base)) 1 ((code σ) base)
```

## AspisRR.Round163Core.provider

`lean/refine/AspisRR163Law.lean:76`; source sha256 `5b651fda524b0c3d15108f0a1da3ffbe95cabad3dd07afe04ceaf82728e51d00`.

```lean
theorem provider (σ : Leaf → Nat → State) (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) ((code σ) base)
```

## AspisRR.Round163.verifier_nonempty

`lean/refine/AspisRR163Masses.lean:16`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem verifier_nonempty (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (f : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f)).2 = true)
    (empty : f.stored = []) : False
```

## AspisRR.Round163.off_gate_stored

`lean/refine/AspisRR163Masses.lean:29`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem off_gate_stored (f : Input) (H : Bytes → State) (off : H probe ≠ 0) :
    (outcome f (secondTrack H).2.1 (H probe)).forgery.stored = []
```

## AspisRR.Round163.accepts_gate

`lean/refine/AspisRR163Masses.lean:36`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem accepts_gate (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (run H (campaign f D)).2.1.2 = true) : H probe = 0
```

## AspisRR.Round163.acceptance_collision

`lean/refine/AspisRR163Masses.lean:43`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem acceptance_collision (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (run H (T D)).2.1.2 = true) : Round56.Collision 0 Q (run H (T D))
```

## AspisRR.Round163.mass_inclusion

`lean/refine/AspisRR163Masses.lean:47`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem mass_inclusion (P : Trace SRun (Outcome × Bool)) (E F : Round56.Observation → Prop)
    (subset : ∀ H, E (run H P) → F (run H P)) : mass P E ≤ mass P F
```

## AspisRR.Round163.reused_accepts

`lean/refine/AspisRR163Masses.lean:58`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem reused_accepts (P : Trace SRun (Outcome × Bool)) (z : Round56.Observation)
    (coins : HonestIdeal.Coins) (h : reused P coins z) : z.2.1.2 = true
```

## AspisRR.Round163.residual_zero

`lean/refine/AspisRR163Masses.lean:61`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem residual_zero (P : Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder)
    (iv : State) (q : Nat) (coins : HonestIdeal.Coins)
    (subset : ∀ H, (run H P).2.1.2 = true → Round56.Collision iv q (run H P)) :
    mass P (Round117.acceptedResidual D iv q P coins) = 0
```

## AspisRR.Round163.numerical_masses

`lean/refine/AspisRR163Masses.lean:69`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem numerical_masses (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    (delta ≤ mass (T D) (fun z => z.2.1.2 = true) ∧
      mass (T D) (fun z => z.2.1.2 = true) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (delta ≤ mass (T D) (reused (T D) coins) ∧
      mass (T D) (reused (T D) coins) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (delta ≤ mass (T D) (Round56.Collision 0 Q) ∧
      mass (T D) (Round56.Collision 0 Q) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (0 ≤ mass (T D) Round67.DuplicateHonestLeaf ∧
      mass (T D) Round67.DuplicateHonestLeaf ≤ (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ)) ∧
    (0 ≤ mass (T D) (Round162.AcceptedReuse D) ∧
      mass (T D) (Round162.AcceptedReuse D) ≤
        (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 6*1574126^2/(256^32 : ℚ))
```

## AspisRR.Round163.residual_mass

`lean/refine/AspisRR163Masses.lean:88`; source sha256 `1904214f282ec762e0a3796371559b2887c133d7daf6eb9b9ecec37a73fe965a`.

```lean
theorem residual_mass (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    mass (T D) (Round117.acceptedResidual D 0 Q (T D) coins) = 0
```

## AspisRR.Round163Core.indexed_ids

`lean/refine/AspisRR163Meta.lean:15`; source sha256 `bda4a1b4436dfdf7f30b21fb865ee8843d8ac3972742181e0faa7fb3c5e71408`.

```lean
theorem indexed_ids (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ (indexedEvents σ) b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId
```

## AspisRR.Round163Core.joint_ids

`lean/refine/AspisRR163Meta.lean:32`; source sha256 `bda4a1b4436dfdf7f30b21fb865ee8843d8ac3972742181e0faa7fb3c5e71408`.

```lean
theorem joint_ids (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries ((jointRun σ) b n H x) id) :
    id = b.instanceId
```

## AspisRR.Round163Core.indexed_saved_meta

`lean/refine/AspisRR163Meta.lean:45`; source sha256 `bda4a1b4436dfdf7f30b21fb865ee8843d8ac3972742181e0faa7fb3c5e71408`.

```lean
theorem indexed_saved_meta (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (mem : .commit t l v p c o ∈ (indexedEvents σ) b K root n i off) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = σ b l.position ∧
      l.position < (i+1)*2^n
```

## AspisRR.Round163Core.joint_saved_meta

`lean/refine/AspisRR163Meta.lean:71`; source sha256 `bda4a1b4436dfdf7f30b21fb865ee8843d8ac3972742181e0faa7fb3c5e71408`.

```lean
theorem joint_saved_meta (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (t : Tree) (l : Leaf) (saved : Round49.Saved ((jointRun σ) b n K x) t l) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = σ b l.position ∧ l.position < 2^n
```

## AspisRR.Round163Core.openings_eq

`lean/refine/AspisRR163Openings.lean:17`; source sha256 `76030b8f0dc1720de20efff2598617d1d6df1cbf640613c99dd7bb3bce369a74`.

```lean
theorem openings_eq (σ : Leaf → Nat → State) (r : SRun) : Round71.openings r = (explicitOpenings σ) r.events
```

## AspisRR.Round163Core.explicit_append

`lean/refine/AspisRR163Openings.lean:33`; source sha256 `76030b8f0dc1720de20efff2598617d1d6df1cbf640613c99dd7bb3bce369a74`.

```lean
theorem explicit_append (σ : Leaf → Nat → State) (es fs : List SEvent) :
    (explicitOpenings σ) (es ++ fs) = (explicitOpenings σ) es ++ (explicitOpenings σ) fs
```

## AspisRR.Round163Core.indexed_no_openings

`lean/refine/AspisRR163Openings.lean:37`; source sha256 `76030b8f0dc1720de20efff2598617d1d6df1cbf640613c99dd7bb3bce369a74`.

```lean
theorem indexed_no_openings (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    (explicitOpenings σ) ((indexedEvents σ) base K root n i off) = []
```

## AspisRR.Round163Core.query_no_openings

`lean/refine/AspisRR163Openings.lean:45`; source sha256 `76030b8f0dc1720de20efff2598617d1d6df1cbf640613c99dd7bb3bce369a74`.

```lean
theorem query_no_openings (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State)) :
    (explicitOpenings σ) ((log.map (Round87.queryEvent x)).map SEvent.ordinary) = []
```

## AspisRR.Round163Core.joint_openings

`lean/refine/AspisRR163Openings.lean:51`; source sha256 `76030b8f0dc1720de20efff2598617d1d6df1cbf640613c99dd7bb3bce369a74`.

```lean
theorem joint_openings (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round71.openings ((jointRun σ) base n K x) =
      [(indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) ((indexedValue σ) base K n 0),
       (indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) ((indexedValue σ) base K n 0)]
```

## AspisRR.Round163Core.sourceBudget

`lean/refine/AspisRR163Openings.lean:60`; source sha256 `76030b8f0dc1720de20efff2598617d1d6df1cbf640613c99dd7bb3bce369a74`.

```lean
theorem sourceBudget (σ : Leaf → Nat → State) (base : Leaf) : Round71.SourceOpeningBudget ((code σ) base)
```

## AspisRR.Round163Core.classified

`lean/refine/AspisRR163Openings.lean:72`; source sha256 `76030b8f0dc1720de20efff2598617d1d6df1cbf640613c99dd7bb3bce369a74`.

```lean
theorem classified (σ : Leaf → Nat → State) (base : Leaf) : Round89.HonestRunsClassified ((code σ) base)
```

## AspisRR.Round163.prefix_owner_bound

`lean/refine/AspisRR163Owner.lean:10`; source sha256 `f1976aa36c2bb4e5be7f80d7f9e137f368a5f6b6229777e751e638c91f780357`.

```lean
theorem prefix_owner_bound (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (fresh : Round95.InstancePerCall calls)
    (structured : ∀ v ∈ calls, Round68.RunSavesStructured v.call.privateRun)
    (tail : List (Invocation SRun)) (split : calls = f.beforeCalls ++ tail)
    (id : CommitmentId) : Round71.k f.beforeCalls f.beforeCalls.length id ≤ 1
```

## AspisRR.Round163.trace_owner_bound

`lean/refine/AspisRR163Owner.lean:21`; source sha256 `f1976aa36c2bb4e5be7f80d7f9e137f368a5f6b6229777e751e638c91f780357`.

```lean
theorem trace_owner_bound {O : Type} (H : Bytes → State) (P : Trace SRun O)
    (fresh : Round95.InstancePerCall (run H P).2.2.2)
    (structured : ∀ v ∈ (run H P).2.2.2, Round68.RunSavesStructured v.call.privateRun)
    (f : Round72.QueryCut) (mem : f ∈ Round72.cuts H P [] []) (id : CommitmentId) :
    Round71.k f.beforeCalls f.beforeCalls.length id ≤ 1
```

## AspisRR.Round163.counter

`lean/refine/AspisRR163Projection.lean:11`; source sha256 `8bfbf1595ea61db01abf2845df646cf2d0d8a9a34aea6a4924f99bf7497b862d`.

```lean
theorem counter {Tape : Type} (H : Bytes → State) (P : Trace Tape (Outcome × Bool))
    (o : Outcome) (out : (run H P).2.1.1 = o) (cnt : o.hashCalls = 1) :
    (eval H (erase P)).2.1.hashCalls = 1
```

## AspisRR.Round163Core.publish_replay

`lean/refine/AspisRR163Published.lean:24`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem publish_replay (σ : Leaf → Nat → State) (n : Nat) (x : Public) (h : History) (r : SRun) :
    (publish σ) n x (Round47.replay x h r) =
      Round47.replay x h {r with result
```

## AspisRR.Round163Core.published_eval

`lean/refine/AspisRR163Published.lean:32`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem published_eval (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (seed : Fin 1) (x : Public) (h : History)
    (H : Bytes → State) :
    eval H ((publishedCodeAt σ) base n seed x h) =
      ((eval H ((codeAt σ) base n seed x h)).1,(publish σ) n x (eval H ((codeAt σ) base n seed x h)).2)
```

## AspisRR.Round163Core.published_law

`lean/refine/AspisRR163Published.lean:41`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem published_law (σ : Leaf → Nat → State) (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator ((publishedRuns σ) base)) 1 ((publishedCode σ) base)
```

## AspisRR.Round163Core.published_provider

`lean/refine/AspisRR163Published.lean:66`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem published_provider (σ : Leaf → Nat → State) (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) ((publishedCode σ) base)
```

## AspisRR.Round163Core.published_sourceBudget

`lean/refine/AspisRR163Published.lean:74`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem published_sourceBudget (σ : Leaf → Nat → State) (base : Leaf) : Round71.SourceOpeningBudget ((publishedCode σ) base)
```

## AspisRR.Round163Core.valid_result

`lean/refine/AspisRR163Published.lean:80`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem valid_result (σ : Leaf → Nat → State) (x : Public) (h : History) (r : SRun) (result : Reply)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : Round50.TreeBuild n) (i : Nat) :
    b.valid x h {r with result
```

## AspisRR.Round163Core.wellformed_result

`lean/refine/AspisRR163Published.lean:89`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem wellformed_result (σ : Leaf → Nat → State) (x : Public) (h : History) (r : SRun) (result : Reply) :
    Round50.WellFormedTree x h {r with result
```

## AspisRR.Round163Core.published_classified

`lean/refine/AspisRR163Published.lean:95`; source sha256 `8d7d9860acfd489a6ea0b64507cfa0e868c7991ca69d8142582a097907ce8dd7`.

```lean
theorem published_classified (σ : Leaf → Nat → State) (base : Leaf) : Round89.HonestRunsClassified ((publishedCode σ) base)
```

## AspisRR.Round163Core.indexed_first

`lean/refine/AspisRR163Reads.lean:15`; source sha256 `d7304dc551fddad9177b2317124c65913bb69b7a88fa339ddb49ce1739b1c5b7`.

```lean
theorem indexed_first (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (0,(indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) root) ∈
      ((indexedBuild σ) base K root n 0 0).leaves
```

## AspisRR.Round163Core.indexed_second

`lean/refine/AspisRR163Reads.lean:22`; source sha256 `d7304dc551fddad9177b2317124c65913bb69b7a88fa339ddb49ce1739b1c5b7`.

```lean
theorem indexed_second (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (1,(indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) root) ∈
      ((indexedBuild σ) base K root (n+1) 0 0).leaves
```

## AspisRR.Round163Core.indexed_log_receipts

`lean/refine/AspisRR163Reads.lean:29`; source sha256 `d7304dc551fddad9177b2317124c65913bb69b7a88fa339ddb49ce1739b1c5b7`.

```lean
theorem indexed_log_receipts (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) (a : Bytes) (v : State) (mem : (a,v) ∈ (indexedLog σ) base K n i) :
    (∃ j l, (j,l) ∈ ((indexedBuild σ) base K root n i off).leaves ∧
      SourceLeaf .C1 l ∧ a = l.address ∧ v = l.label) ∨
      ∃ q : NodeReceipt, q ∈ ((indexedBuild σ) base K root n i off).nodes 0 base.instanceId .C1 i ∧
        a = q.address x ∧ v = K a
```

## AspisRR.Round163Core.indexed_no_challenge

`lean/refine/AspisRR163Reads.lean:60`; source sha256 `d7304dc551fddad9177b2317124c65913bb69b7a88fa339ddb49ce1739b1c5b7`.

```lean
theorem indexed_no_challenge (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ (indexedLog σ) base K n 0
```

## AspisRR.Round163Core.joint_heights

`lean/refine/AspisRR163Reads.lean:74`; source sha256 `d7304dc551fddad9177b2317124c65913bb69b7a88fa339ddb49ce1739b1c5b7`.

```lean
theorem joint_heights (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (x : Public) (n : Nat) (eq : n = 18) :
    SourceHeights ((jointRun σ) base n K x)
```

## AspisRR.Round163Core.joint_tree_read

`lean/refine/AspisRR163Reads.lean:84`; source sha256 `d7304dc551fddad9177b2317124c65913bb69b7a88fa339ddb49ce1739b1c5b7`.

```lean
theorem joint_tree_read (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (mem : (a,v) ∈ (indexedLog σ) base (complete h.table H) n 0) :
    ∃ k, Round89.ReadOfKind x h (Round47.replay x h ((jointRun σ) base n (complete h.table H) x))
      ((jointLog σ) base n (complete h.table H) x) i a v k
```

## AspisRR.Round163.call_nonempty

`lean/refine/AspisRR163Satisfier.lean:17`; source sha256 `c756ec044fd87f437189fa4cb807c634aa16f3a00cbe599ff886b01cba4526d6`.

```lean
theorem call_nonempty (H : Bytes → State) (h : History) (agree : TableAgrees H h.table) :
    ∃ (l : Leaf) (e : Nat) (root : State),
      Round49.Saved (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun .C1 l ∧
      l.instanceId.attempt = h.replies.length ∧
      (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun.eventAt (Round89.cellCount 18) =
        some (.treeBuilt l.instanceId .C1 18 e root) ∧
      (Round71.openings (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun).length = 2
```

## AspisRR.Round163.two_source_calls

`lean/refine/AspisRR163Satisfier.lean:35`; source sha256 `c756ec044fd87f437189fa4cb807c634aa16f3a00cbe599ff886b01cba4526d6`.

```lean
theorem two_source_calls (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ (v w : Invocation SRun) (l m : Leaf) (e d : Nat) (root other : State),
      (run H (campaign f D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1 ∧
      v.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt l.instanceId .C1 18 e root) ∧
      w.call.privateRun.eventAt (Round89.cellCount 18) = some (.treeBuilt m.instanceId .C1 18 d other) ∧
      (Round71.openings v.call.privateRun).length = 2 ∧
      (Round71.openings w.call.privateRun).length = 2
```

## AspisRR.Round163.real_shaped_satisfier

`lean/refine/AspisRR163Satisfier.lean:59`; source sha256 `c756ec044fd87f437189fa4cb807c634aa16f3a00cbe599ff886b01cba4526d6`.

```lean
theorem real_shaped_satisfier (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    Round160.FreshSaltInventory (T D) N address coord ∧
    (∀ H, ∃ (v w : Invocation SRun) (l m : Leaf),
      (run H (T D)).2.2.2 = [v,w] ∧
      Round49.Saved v.call.privateRun .C1 l ∧ Round49.Saved w.call.privateRun .C1 m ∧
      l.instanceId.attempt = 0 ∧ m.instanceId.attempt = 1) ∧
    (∃ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (T D) [] [])[j]? = some cut ∧ cut.origin = .verifier ∧
      Round110.selector (Round105.prefixOfCut cut) = some s ∧
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 = 1) ∧
    0 < mass (T D) (fun z => z.2.1.2 = true) ∧ 0 < mass (T D) (reused (T D) coins)
```

## AspisRR.Round163.carries_result

`lean/refine/AspisRR163Saves.lean:13`; source sha256 `2adee3377f3e1c174fc09296cd86b2853e8801bbced4c4a8c04bf0278b14145b`.

```lean
theorem carries_result (r : SRun) (result : Reply) (id : CommitmentId) :
    Round95.Carries {r with result
```

## AspisRR.Round163.saved_result

`lean/refine/AspisRR163Saves.lean:16`; source sha256 `2adee3377f3e1c174fc09296cd86b2853e8801bbced4c4a8c04bf0278b14145b`.

```lean
theorem saved_result (r : SRun) (result : Reply) (t : Tree) (l : Leaf) :
    Round49.Saved {r with result
```

## AspisRR.Round163.carried_save

`lean/refine/AspisRR163Saves.lean:19`; source sha256 `2adee3377f3e1c174fc09296cd86b2853e8801bbced4c4a8c04bf0278b14145b`.

```lean
theorem carried_save (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (h : History) (agree : TableAgrees H h.table) (result : Reply) (id : CommitmentId)
    (carry : Round95.Carries {Round163Core.jointRun σ b 18 H Round155.fixedPublic with result
```

## AspisRR.Round163.terminal_input

`lean/refine/AspisRR163Selected.lean:18`; source sha256 `7412ea2251b2a23d987c753db73c651f5c7c375d4625454948748cde458f7e98`.

```lean
theorem terminal_input (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (off : H probe ≠ 0) :
    terminal input D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
      (Round155.proofInput Round155.fixedPublic (indexedValue (base 1) H 18 0))
```

## AspisRR.Round163.query_read

`lean/refine/AspisRR163Selected.lean:25`; source sha256 `7412ea2251b2a23d987c753db73c651f5c7c375d4625454948748cde458f7e98`.

```lean
theorem query_read (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (off : H probe ≠ 0) :
    queryAddress H ∈ (eval H (terminal input D H)).1.map Prod.fst
```

## AspisRR.Round163.actual_carries_saves

`lean/refine/AspisRR163Selected.lean:53`; source sha256 `7412ea2251b2a23d987c753db73c651f5c7c375d4625454948748cde458f7e98`.

```lean
theorem actual_carries_saves (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun) (mem : v ∈ (run H (campaign input D)).2.2.2) (id : CommitmentId)
    (carried : Round95.Carries v.call.privateRun id) :
    ∃ root pos label, .save id root pos label ∈ Round47.trace v.publicInput v.history v.call
```

## AspisRR.Round163.selected_k_one

`lean/refine/AspisRR163Selected.lean:71`; source sha256 `7412ea2251b2a23d987c753db73c651f5c7c375d4625454948748cde458f7e98`.

```lean
theorem selected_k_one (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (atCut : f ∈ Round72.cuts H (campaign input D) [] [])
    (past : f.beforeCalls = (run H (campaign input D)).2.2.2)
    (chosen : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1
```

## AspisRR.Round163.selected_cut

`lean/refine/AspisRR163Selected.lean:103`; source sha256 `7412ea2251b2a23d987c753db73c651f5c7c375d4625454948748cde458f7e98`.

```lean
theorem selected_cut (input : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)  :
    ∃ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign input D) [] [])[j]? = some f ∧
      f.origin = .verifier ∧ f.address = queryAddress H ∧
      Round110.selector (Round105.prefixOfCut f) = some s ∧
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1 ∧
      (∀ v, (f.address,v) ∉ f.beforeLog)
```

## AspisRR.Round163Core.rootOf_joint

`lean/refine/AspisRR163Shape.lean:15`; source sha256 `665c82c6b2e90f53d7db3314b060793641f864f0fd1343ec2eb2f0c301f58071`.

```lean
theorem rootOf_joint (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public) :
    (rootOf σ) n ((jointRun σ) base n H x) = (indexedValue σ) base H n 0
```

## AspisRR.Round163Core.source_eval

`lean/refine/AspisRR163Shape.lean:19`; source sha256 `665c82c6b2e90f53d7db3314b060793641f864f0fd1343ec2eb2f0c301f58071`.

```lean
theorem source_eval (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (seed : Fin 1) (H : Bytes → State)
    (x : Public) (pub : Round84.SourcePublic x) (h : History) :
    eval H ((publishedCodeAt σ) base n seed x h) =
      ((jointLog σ) base n H x,
       Round47.replay x h {(jointRun σ) base n H x with
         result
```

## AspisRR.Round163Core.published_fields

`lean/refine/AspisRR163Shape.lean:29`; source sha256 `665c82c6b2e90f53d7db3314b060793641f864f0fd1343ec2eb2f0c301f58071`.

```lean
theorem published_fields (σ : Leaf → Nat → State) (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    let call
```

## AspisRR.Round163Core.joint_saved

`lean/refine/AspisRR163Shape.lean:39`; source sha256 `665c82c6b2e90f53d7db3314b060793641f864f0fd1343ec2eb2f0c301f58071`.

```lean
theorem joint_saved (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (h : History)
    (agree : TableAgrees K h.table) (j : Nat) (l : Leaf)
    (mem : (j,l) ∈ ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).leaves) :
    Round49.Saved ((jointRun σ) base n K x) .C1 l
```

## AspisRR.Round163Core.source_shape

`lean/refine/AspisRR163Shape.lean:49`; source sha256 `665c82c6b2e90f53d7db3314b060793641f864f0fd1343ec2eb2f0c301f58071`.

```lean
theorem source_shape (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public)
    (pub : Round84.SourcePublic x) (h : History) (agree : TableAgrees H h.table) :
    let call
```

## AspisRR.Round163.prelude_actual

`lean/refine/AspisRR163Tail.lean:19`; source sha256 `3e39b09871aaaefb239802db5c32e8780c1229313a1811f2ccff61737c48a9b1`.

```lean
theorem prelude_actual (f : Input) (H : Bytes → State) :
    (run H (prelude f)).1 = prefixLog H ∧
      (run H (prelude f)).2.1 = outcome f (secondTrack H).2.1 (H probe)
```

## AspisRR.Round163.suffix_cut

`lean/refine/AspisRR163Tail.lean:28`; source sha256 `3e39b09871aaaefb239802db5c32e8780c1229313a1811f2ccff61737c48a9b1`.

```lean
theorem suffix_cut (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder) (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H
      (Round154.Toy.finish (run H G).2.1
        (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (run H G).2.1.forgery))
      (run H G).1 (run H (VisitTrace.experiment D AspisR33.dV_aspisR33 G)).2.2.2) :
    f ∈ Round72.cuts H (VisitTrace.experiment D AspisR33.dV_aspisR33 G) [] []
```

## AspisRR.Round163Core.indexed_leaf_source

`lean/refine/AspisRR163Tree.lean:53`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_leaf_source (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    SourceLeaf .C1 ((indexedLeaf σ) base i label root)
```

## AspisRR.Round163Core.indexed_leaf_address

`lean/refine/AspisRR163Tree.lean:56`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_leaf_address (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    ((indexedLeaf σ) base i label root).address = (indexedAddress σ) base i
```

## AspisRR.Round163Core.indexed_eval

`lean/refine/AspisRR163Tree.lean:59`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_eval (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    eval K ((indexedProgram σ) base n i) = ((indexedLog σ) base K n i,(indexedValue σ) base K n i)
```

## AspisRR.Round163Core.indexed_log_length

`lean/refine/AspisRR163Tree.lean:65`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_log_length (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ((indexedLog σ) base K n i).length = cellCount n
```

## AspisRR.Round163Core.indexed_events_length

`lean/refine/AspisRR163Tree.lean:71`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_events_length (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedEvents σ) base K root n i off).length = cellCount n
```

## AspisRR.Round163Core.indexed_build_root

`lean/refine/AspisRR163Tree.lean:77`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_build_root (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild σ) base K root n i off).root = (indexedValue σ) base K n i
```

## AspisRR.Round163Core.indexed_build_event

`lean/refine/AspisRR163Tree.lean:81`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_build_event (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild σ) base K root n i off).event + 1 = off+cellCount n
```

## AspisRR.Round163Core.indexed_raw_reads

`lean/refine/AspisRR163Tree.lean:85`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_raw_reads (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) :
    allReads x (((indexedEvents σ) base K root n i off).flatMap SEvent.erase) = (indexedLog σ) base K n i
```

## AspisRR.Round163Core.indexed_log_consistent

`lean/refine/AspisRR163Tree.lean:95`; source sha256 `aab3d86e149e8ff818f55c011c7ff2fb44a93ffe93dbb9f54390ba323c92e4af`.

```lean
theorem indexed_log_consistent (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ∀ av ∈ (indexedLog σ) base K n i, av.2 = K av.1
```

## AspisRR.Round163Core.raw_received

`lean/refine/AspisRR163Validity.lean:15`; source sha256 `e7b3f85b7ccd3e4f7feed1d93a840a68dc9d6fd64c8b8540ea05f430b112ece9`.

```lean
theorem raw_received (σ : Leaf → Nat → State) (K : Bytes → State) (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
    (j : Nat) (a : Bytes) : receivedAt x h r j a (K a) = K a
```

## AspisRR.Round163Core.slice_event

`lean/refine/AspisRR163Validity.lean:32`; source sha256 `e7b3f85b7ccd3e4f7feed1d93a840a68dc9d6fd64c8b8540ea05f430b112ece9`.

```lean
theorem slice_event (σ : Leaf → Nat → State) (r : SRun) (before after : List SEvent) (e : SEvent)
    (eq : r.events = before ++ e :: after) : r.eventAt before.length = some e
```

## AspisRR.Round163Core.indexed_valid

`lean/refine/AspisRR163Validity.lean:36`; source sha256 `e7b3f85b7ccd3e4f7feed1d93a840a68dc9d6fd64c8b8540ea05f430b112ece9`.

```lean
theorem indexed_valid (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
    (n i off : Nat) (before after : List SEvent) (offset : before.length = off)
    (eq : r.events = before ++ (indexedEvents σ) base K root n i off ++ after) :
    ((indexedBuild σ) base K root n i off).valid x h r base.instanceId .C1 root i
```

## AspisRR.Round163.tracked_source

`lean/refine/AspisRR163Views.lean:27`; source sha256 `b35252d07285a80236aea031537692f7de795ddfaa1051a84b4ec1165e3c5375`.

```lean
theorem tracked_source (H : Bytes → State) :
    (firstTrack H).1 = jointLog (base 0) 18 H Round155.fixedPublic ∧
    (secondTrack H).1 = jointLog (base 1) 18 H Round155.fixedPublic ∧
    (firstTrack H).2.1 = Round47.replay Round155.fixedPublic (firstHistory H)
      {jointRun (base 0) 18 H Round155.fixedPublic with
        result
```

## AspisRR.Round163.root_drawn

`lean/refine/AspisRR163Views.lean:45`; source sha256 `b35252d07285a80236aea031537692f7de795ddfaa1051a84b4ec1165e3c5375`.

```lean
theorem root_drawn (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    (Round163Core.indexedValue σ) b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {(Round163Core.jointRun σ) b (n+1) K x with result
```

## AspisRR.Round163.joint_root_drawn

`lean/refine/AspisRR163Views.lean:64`; source sha256 `b35252d07285a80236aea031537692f7de795ddfaa1051a84b4ec1165e3c5375`.

```lean
theorem joint_root_drawn (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    indexedValue b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {jointRun b (n+1) K x with result
```

## AspisRR.Round163.joint_marker

`lean/refine/AspisRR163Views.lean:70`; source sha256 `b35252d07285a80236aea031537692f7de795ddfaa1051a84b4ec1165e3c5375`.

```lean
theorem joint_marker (b : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    (jointRun b n K x).eventAt (Round89.cellCount n) = some (.treeBuilt b.instanceId .C1 n
      (indexedBuild b K (indexedValue b K n 0) n 0 0).event (indexedValue b K n 0))
```

## AspisRR.Round163.indexed_no_challenge

`lean/refine/AspisRR163Views.lean:75`; source sha256 `b35252d07285a80236aea031537692f7de795ddfaa1051a84b4ec1165e3c5375`.

```lean
theorem indexed_no_challenge (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ indexedLog b K n 0
```

## AspisRR.Round163.address_length

`lean/refine/AspisRR163Views.lean:79`; source sha256 `b35252d07285a80236aea031537692f7de795ddfaa1051a84b4ec1165e3c5375`.

```lean
theorem address_length (b : Leaf) (H : Bytes → State) (i : Nat) : (indexedAddress b H i).length = 514
```

## AspisRR.Round163.run_decision

`lean/refine/AspisRR163Witness.lean:18`; source sha256 `c0b3b150eb16ad02387053a2ea18f3a42a08153d1631eaa980b718f5ed8ff5bd`.

```lean
theorem run_decision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign f D)).2.1.2 = (eval H (terminal f D H)).2
```

## AspisRR.Round163.terminal_at_gate

`lean/refine/AspisRR163Witness.lean:24`; source sha256 `c0b3b150eb16ad02387053a2ea18f3a42a08153d1631eaa980b718f5ed8ff5bd`.

```lean
theorem terminal_at_gate (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) :
    terminal f D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f
```

## AspisRR.Round163.accepts_witness

`lean/refine/AspisRR163Witness.lean:29`; source sha256 `c0b3b150eb16ad02387053a2ea18f3a42a08153d1631eaa980b718f5ed8ff5bd`.

```lean
theorem accepts_witness (D : LiteralByteProtocol.Decoder) :
    (run HonestCausalSchedule.H (T D)).2.1.2 = true
```

## AspisRR.Round163.core_zero

`lean/refine/AspisRR163Witness.lean:35`; source sha256 `c0b3b150eb16ad02387053a2ea18f3a42a08153d1631eaa980b718f5ed8ff5bd`.

```lean
theorem core_zero (σ : Leaf → Nat → State) (b : Leaf) (n i : Nat) :
    Round163Core.indexedValue σ b HonestCausalSchedule.H n i = 0
```

## AspisRR.Round163.indexed_zero

`lean/refine/AspisRR163Witness.lean:43`; source sha256 `c0b3b150eb16ad02387053a2ea18f3a42a08153d1631eaa980b718f5ed8ff5bd`.

```lean
theorem indexed_zero (b : Leaf) (n i : Nat) : indexedValue b HonestCausalSchedule.H n i = 0
```

## AspisRR.Round163.produced_zero

`lean/refine/AspisRR163Witness.lean:47`; source sha256 `c0b3b150eb16ad02387053a2ea18f3a42a08153d1631eaa980b718f5ed8ff5bd`.

```lean
theorem produced_zero (D : LiteralByteProtocol.Decoder) :
    0 ∈ Round37.produced (T D) Round47.drawn (eval HonestCausalSchedule.H (erase (T D)))
```

## AspisRR.Round163.reused_witness

`lean/refine/AspisRR163Witness.lean:56`; source sha256 `c0b3b150eb16ad02387053a2ea18f3a42a08153d1631eaa980b718f5ed8ff5bd`.

```lean
theorem reused_witness (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    Round154.reused (T D) coins (run HonestCausalSchedule.H (T D))
```

