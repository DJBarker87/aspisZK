# Round 157 theorem statements

All statements below are in `AspisRR.Round157`, under `noncomputable section` and classical propositional decidability. The ambient program types, observers and event definitions are the unchanged imported model definitions. `CutCore` additionally has `{O R : Type}`. Every theorem is model mathematics; none is a source-helper refinement, implementation refinement, composed real-program security result, or frozen-artifact attachment. No theorem establishes positive acceptance-event mass.

## AspisRR157Budgets.lean

Proves actual history agreement, global read budget, exact sampler count, selected-owner upper bound, and attained hash budget.

### `histories_agree` — `AspisRR157Budgets.lean:13`

```lean
theorem histories_agree (H : Bytes → State) :
    TableAgrees H (firstHistory H).table ∧ TableAgrees H (nextHistory H).table
```

### `budget` — `AspisRR157Budgets.lean:19`

```lean
theorem budget (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    firstReads emptyTable (eval H (erase (campaign D))).1 ≤ 2*Round89.cellCount 18+1264
```

### `samplerTotal` — `AspisRR157Budgets.lean:33`

```lean
theorem samplerTotal (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (campaign D) = 2
```

### `ownerBound` — `AspisRR157Budgets.lean:47`

```lean
theorem ownerBound (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (j : Nat)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (hit : (Round72.cuts H (campaign D) [] [])[j]? = some f)
    (_selected : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ 1
```

### `hashBudget` — `AspisRR157Budgets.lean:67`

```lean
theorem hashBudget (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    1 ≤ (eval H (erase (campaign D))).2.1.hashCalls ∧
    (eval H (erase (campaign D))).2.1.hashCalls ≤ 1
```

## AspisRR157Calls.lean

Uses the reused completed-reply allocator and proves all carried identities, provider, law, source budget, and classifier.

### `call_provider` — `AspisRR157Calls.lean:22`

```lean
theorem call_provider : ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode
```

### `call_law` — `AspisRR157Calls.lean:25`

```lean
theorem call_law : ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode
```

### `call_sourceBudget` — `AspisRR157Calls.lean:32`

```lean
theorem call_sourceBudget : Round71.SourceOpeningBudget callCode
```

### `call_classified` — `AspisRR157Calls.lean:35`

```lean
theorem call_classified : Round89.HonestRunsClassified callCode
```

### `indexed_ids` — `AspisRR157Calls.lean:49`

```lean
theorem indexed_ids (b : Leaf) (H : Bytes → State) (root : State) (n i off : Nat)
    (e : SEvent) (mem : e ∈ indexedEvents b H root n i off)
    (id : CommitmentId) (carried : id ∈ Round95.eventIds e) : id = b.instanceId
```

### `joint_ids` — `AspisRR157Calls.lean:66`

```lean
theorem joint_ids (b : Leaf) (H : Bytes → State) (n : Nat) (x : Public)
    (id : CommitmentId) (carried : Round95.Carries (jointRun b n H x) id) :
    id = b.instanceId
```

### `call_ids` — `AspisRR157Calls.lean:79`

```lean
theorem call_ids (H : Bytes → State) (h : History) (id : CommitmentId)
    (carried : Round95.Carries (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun id) :
    id.attempt = h.replies.length
```

### `call_base_salts_distinct` — `AspisRR157Calls.lean:89`

```lean
theorem call_base_salts_distinct : (base 0).salt ≠ (base 1).salt
```

## AspisRR157Campaign.lean

Proves the actual two-call operational trace, invocation suffixes, ledger allocation, nonvacuous InstancePerCall, and exact adversary hash count.

### `shape` — `AspisRR157Campaign.lean:32`

```lean
theorem shape (D : LiteralByteProtocol.Decoder) :
    campaign D = .ask .sampler [] fun v =>
      seq (lift .simulator (track (callCode 0 Round155.fixedPublic (Round155.sampledHistory v))
        (Round155.sampledHistory v))) fun rh =>
        .visit Round155.fixedPublic (Round155.sampledHistory v) rh.1
          (.ask .sampler [] fun w =>
            seq (lift .simulator (track (callCode 0 Round155.fixedPublic (secondHistory rh w))
              (secondHistory rh w))) fun sh =>
              .visit Round155.fixedPublic (secondHistory rh w) sh.1
                (.ask .adversary probe fun _ =>
                  Round154.Toy.finish (outcome sh.1)
                    (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (outcome sh.1).forgery)))
```

### `actual` — `AspisRR157Campaign.lean:49`

```lean
theorem actual (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign D)).1 =
      ([],H []) :: (firstTrack H).1 ++ ([],H []) :: (secondTrack H).1 ++
        (probe,H probe) :: (eval H (terminal D H)).1 ∧
    (run H (campaign D)).2.1.1 = outcome (secondTrack H).2.1 ∧
    (run H (campaign D)).2.2.2 =
      [⟨Round155.fixedPublic,firstHistory H,(firstTrack H).2.1,
        ([],H []) :: (secondTrack H).1 ++ (probe,H probe) :: (eval H (terminal D H)).1⟩,
       ⟨Round155.fixedPublic,nextHistory H,(secondTrack H).2.1,
        (probe,H probe) :: (eval H (terminal D H)).1⟩]
```

### `ledger_lengths` — `AspisRR157Campaign.lean:67`

```lean
theorem ledger_lengths (H : Bytes → State) :
    (firstHistory H).replies.length = 0 ∧ (nextHistory H).replies.length = 1
```

### `honest` — `AspisRR157Campaign.lean:72`

```lean
theorem honest (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round95.HonestRunsClassified callCode (run H (campaign D)).2.2.2
```

### `hash_calls` — `AspisRR157Campaign.lean:99`

```lean
theorem hash_calls (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign D))).2.1.hashCalls = 1
```

### `two_calls` — `AspisRR157Campaign.lean:104`

```lean
theorem two_calls (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (campaign D)).2.2.2.length = 2
```

## AspisRR157Chain.lean

Connects transcript reads, source height, and the unchanged transcript-chain predicate.

### `indexed_leaf_mem` — `AspisRR157Chain.lean:15`

```lean
theorem indexed_leaf_mem (base : Leaf) (K : Bytes → State) (n : Nat) :
    (indexedAddress base 0,K (indexedAddress base 0)) ∈ indexedLog base K n 0
```

### `indexed_second_mem` — `AspisRR157Chain.lean:21`

```lean
theorem indexed_second_mem (base : Leaf) (K : Bytes → State) (n : Nat) :
    (indexedAddress base 1,K (indexedAddress base 1)) ∈ indexedLog base K (n+1) 0
```

### `joint_marker` — `AspisRR157Chain.lean:27`

```lean
theorem joint_marker (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    (jointRun base n K x).eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
      (indexedBuild base K (indexedValue base K n 0) n 0 0).event (indexedValue base K n 0))
```

### `joint_chain_read` — `AspisRR157Chain.lean:33`

```lean
theorem joint_chain_read (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (K : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x (indexedValue base K n 0) Round87.payload 71)[i]? = some (a,v)) :
    ∃ k, Round89.ReadOfKind x h (Round47.replay x h (jointRun base n K x))
      (jointLog base n K x) (cellCount n+i) a v k
```

### `joint_log_classified` — `AspisRR157Chain.lean:55`

```lean
theorem joint_log_classified (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : (jointLog base n (complete h.table H) x)[i]? = some (a,v)) :
    ∃ k, Round89.ReadOfKind x h (Round47.replay x h (jointRun base n (complete h.table H) x))
      (jointLog base n (complete h.table H) x) i a v k
```

### `joint_log_chained` — `AspisRR157Chain.lean:109`

```lean
theorem joint_log_chained (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round77.LogTranscriptChained x (jointLog base n K x)
```

## AspisRR157Classified.lean

Proves the entire retained universal honest-code classifier and exact replay log.

### `joint_wellformed` — `AspisRR157Classified.lean:15`

```lean
theorem joint_wellformed (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    WellFormedTree x h (jointRun base n (complete h.table H) x)
```

### `joint_structured` — `AspisRR157Classified.lean:22`

```lean
theorem joint_structured (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round68.RunSavesStructured (jointRun base n K x)
```

### `joint_satisfier` — `AspisRR157Classified.lean:35`

```lean
theorem joint_satisfier (base : Leaf) (n : Nat) (height : n = 18) :
    Round89.HonestRunsClassified (jointCode base n)
```

### `query_events_reads` — `AspisRR157Classified.lean:64`

```lean
theorem query_events_reads (x : Public) (log : List (Bytes × State))
    (frameable : ∀ av ∈ log, ∃ f : OwnFrame, frameAddress x f = av.1) :
    allReads x (log.map (Round87.queryEvent x)) = log
```

### `joint_raw_log` — `AspisRR157Classified.lean:75`

```lean
theorem joint_raw_log (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads x (jointRun base n K x).erase.events = jointLog base n K x
```

### `joint_replay_log` — `AspisRR157Classified.lean:102`

```lean
theorem joint_replay_log (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    (eval (complete h.table H) (jointCode base n () x h)).2.log =
      (eval (complete h.table H) (jointCode base n () x h)).1
```

## AspisRR157Completed.lean

Proves the completion marker, exact tree reads, and full tree well-formedness.

### `indexed_marker` — `AspisRR157Completed.lean:20`

```lean
theorem indexed_marker (base : Leaf) (K : Bytes → State) (n : Nat) :
    (indexedRun base K n).eventAt (cellCount n) =
      some (.treeBuilt base.instanceId .C1 n
        (indexedBuild base K (indexedValue base K n 0) n 0 0).event (indexedValue base K n 0))
```

### `indexed_run_lookup` — `AspisRR157Completed.lean:26`

```lean
theorem indexed_run_lookup (base : Leaf) (K : Bytes → State) (n j : Nat) (e : SEvent)
    (hit : (indexedRun base K n).eventAt j = some e) :
    IndexedReceipt base K (indexedValue base K n 0) n 0 0 j e ∨
      j = cellCount n ∧ e = .treeBuilt base.instanceId .C1 n
        (indexedBuild base K (indexedValue base K n 0) n 0 0).event (indexedValue base K n 0)
```

### `indexed_run_reads` — `AspisRR157Completed.lean:41`

```lean
theorem indexed_run_reads (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    allReads x (indexedRun base K n).erase.events = indexedLog base K n 0
```

### `indexed_run_wellformed` — `AspisRR157Completed.lean:47`

```lean
theorem indexed_run_wellformed (base : Leaf) (K : Bytes → State) (n : Nat)
    (x : Public) (h : History) (agree : TableAgrees K h.table) :
    WellFormedTree x h (indexedRun base K n)
```

## AspisRR157Coverage.lean

Connects every indexed structured event lookup to its leaf or node receipt.

### `indexed_lookup` — `AspisRR157Coverage.lean:26`

```lean
theorem indexed_lookup (base : Leaf) (K : Bytes → State) (root : State)
    (n i off j : Nat) (e : SEvent)
    (hit : (indexedEvents base K root n i off)[j]? = some e) :
    IndexedReceipt base K root n i off j e
```

## AspisRR157CutCore.lean

Embeds actual terminal cuts in the campaign, preserves completed calls and strict prior logs, and connects received node answers to the unchanged drawn observer.

### `cuts_lift_seq` — `AspisRR157CutCore.lean:15`

```lean
theorem cuts_lift_seq (H : Bytes → State) (origin : VisitTrace.Origin)
    (P : Program Bytes State O) (k : O → Trace SRun R)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) :
    Round72.cuts H (seq (lift origin P) k) log calls =
      Round72.cuts H (lift origin P) log calls ++
        Round72.cuts H (k (eval H P).2) (log ++ (eval H P).1) calls
```

### `terminal_cut` — `AspisRR157CutCore.lean:34`

```lean
theorem terminal_cut (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace D H) (prefixLog H)
      (run H (campaign D)).2.2.2) :
    f ∈ Round72.cuts H (campaign D) [] [] ∧ f.origin = .verifier ∧
      f.beforeCalls = (run H (campaign D)).2.2.2 ∧
      ∀ av ∈ (secondTrack H).1, av ∈ f.beforeLog
```

### `received_query_mem` — `AspisRR157CutCore.lean:68`

```lean
theorem received_query_mem (x : Public) (s : Acc) (before after : List Event)
    (frame : OwnFrame) (v : State) (p c : Bool) (o : State × List Bytes) :
    ((before.foldl (PVSim.Round23.step x) s).table (frameAddress x frame)).getD v ∈
      receivedRoots x s (before ++ .query frame v p c o :: after)
```

### `node_drawn` — `AspisRR157CutCore.lean:79`

```lean
theorem node_drawn (x : Public) (h : History) (r : SRun) (j : Nat)
    (id : CommitmentId) (t : Tree) (level index le re : Nat) (a b v : State)
    (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt j = some (.buildNode id t level index le re a b v p c o)) :
    Round50.receivedAt x h r j (Fixed.nodeAddress a b) v ∈
      (Round47.drawn x h (Round47.replay x h r)).roots
```

## AspisRR157CutPrefix.lean

Proves freshness against the entire pre-verifier prefix and derives actual root decoding, completing ownership, and selector existence in that strict prefix.

### `source_sub` — `AspisRR157CutPrefix.lean:19`

```lean
theorem source_sub (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : ∀ av ∈ jointLog (base b) 18 H Round155.fixedPublic,
      av ∈ (run H (campaign D)).1
```

### `chain_sub` — `AspisRR157CutPrefix.lean:33`

```lean
theorem chain_sub (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (b : Nat) (hb : b ≤ 1) : BuildRecorded H (run H (campaign D)).1 Round155.fixedPublic
      (indexedValue (base b) H 18 0) Round87.payload 71
```

### `prefix_fresh` — `AspisRR157CutPrefix.lean:41`

```lean
theorem prefix_fresh (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv (2*Round89.cellCount 18+1264)
      (eval H (erase (campaign D)))) : ∀ v, (queryAddress H,v) ∉ prefixLog H
```

### `eligible_cut` — `AspisRR157CutPrefix.lean:92`

```lean
theorem eligible_cut (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv (2*Round89.cellCount 18+1264)
      (eval H (erase (campaign D))))
    (f : Round72.QueryCut)
    (mem : f ∈ Round72.cuts H (terminalTrace D H) (prefixLog H) (run H (campaign D)).2.2.2)
    (addr : f.address = queryAddress H) (fresh : ∀ v, (f.address,v) ∉ f.beforeLog) :
    ∃ s, Round110.selector (Round105.prefixOfCut f) = some s
```

## AspisRR157CutShape.lean

Builds logged Q22 prefix chains, actual drawn root witnesses, exact tracked source calls, and a fresh-cut construction from a read.

### `build_mono` — `AspisRR157CutShape.lean:16`

```lean
theorem build_mono (H : Bytes → State) (x : Public) (root : State) (p : Nat → Bytes)
    (n N : Nat) (le : n ≤ N) :
    ∀ av ∈ buildLog H x root p n, av ∈ buildLog H x root p N
```

### `block_chain` — `AspisRR157CutShape.lean:29`

```lean
theorem block_chain (H : Bytes → State) (x : Public) (root : State)
    (log : List (Bytes × State))
    (recorded : BuildRecorded H log x root Round87.payload 71) (d : Nat) (hd : d ≤ 7) :
    Round110.PrefixChain log
      (Fixed.challengeInput (buildState H x root Round87.payload (64+d))) d
```

### `joint_root_drawn` — `AspisRR157CutShape.lean:56`

```lean
theorem joint_root_drawn (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (h : History) (agree : TableAgrees K h.table) (result : Reply) :
    indexedValue b K (n+1) 0 ∈ (Round47.drawn x h
      (Round47.replay x h {jointRun b (n+1) K x with result
```

### `tracked_source` — `AspisRR157CutShape.lean:74`

```lean
theorem tracked_source (H : Bytes → State) :
    (firstTrack H).1 = jointLog (base 0) 18 H Round155.fixedPublic ∧
    (secondTrack H).1 = jointLog (base 1) 18 H Round155.fixedPublic ∧
    (firstTrack H).2.1 = Round47.replay Round155.fixedPublic (firstHistory H)
      {jointRun (base 0) 18 H Round155.fixedPublic with
        result
```

### `fresh_cut` — `AspisRR157CutShape.lean:88`

```lean
theorem fresh_cut (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool)
    (log : List (Bytes × State)) (calls : List (Invocation SRun)) (a : Bytes)
    (read : a ∈ (eval H P).1.map Prod.fst) (fresh : ∀ v, (a,v) ∉ log) :
    ∃ f, f ∈ Round72.cuts H (Round154.Toy.finish o P) log calls ∧ f.address = a ∧
      ∀ v, (f.address,v) ∉ f.beforeLog
```

## AspisRR157Duplicate.lean

Connects actual structured saved leaves to bounded indexed salts and proves pointwise duplicate exclusion, exact mass zero, and DuplicateTarget zero.

### `indexed_saved_meta` — `AspisRR157Duplicate.lean:13`

```lean
theorem indexed_saved_meta (b : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (mem : .commit t l v p c o ∈ indexedEvents b K root n i off) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = salt b l.position ∧
      l.position < (i+1)*2^n
```

### `joint_saved_meta` — `AspisRR157Duplicate.lean:39`

```lean
theorem joint_saved_meta (b : Leaf) (K : Bytes → State) (n : Nat) (x : Public)
    (t : Tree) (l : Leaf) (saved : Round49.Saved (jointRun b n K x) t l) :
    t = .C1 ∧ l.instanceId = b.instanceId ∧ l.salt = salt b l.position ∧ l.position < 2^n
```

### `call_saved_meta` — `AspisRR157Duplicate.lean:52`

```lean
theorem call_saved_meta (H : Bytes → State) (h : History) (t : Tree) (l : Leaf)
    (saved : Round49.Saved (eval H (callCode 0 Round155.fixedPublic h)).2.privateRun t l) :
    t = .C1 ∧ l.instanceId = (base h.replies.length).instanceId ∧
      l.salt = salt (base h.replies.length) l.position ∧ l.position < 262144
```

### `actual_saved_meta` — `AspisRR157Duplicate.lean:61`

```lean
theorem actual_saved_meta (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (t : Tree) (l : Leaf) (saved : Round67.HonestSave (run H (campaign D)).2.2.2 t l) :
    ∃ a, a ≤ 1 ∧ t = .C1 ∧ l.instanceId = (base a).instanceId ∧
      l.salt = salt (base a) l.position ∧ l.position < 262144
```

### `no_duplicate` — `AspisRR157Duplicate.lean:76`

```lean
theorem no_duplicate (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ Round67.DuplicateHonestLeaf (run H (campaign D))
```

### `duplicate_mass` — `AspisRR157Duplicate.lean:89`

```lean
theorem duplicate_mass (D : LiteralByteProtocol.Decoder) :
    Round154.mass (campaign D) Round67.DuplicateHonestLeaf = 0
```

### `duplicate_target` — `AspisRR157Duplicate.lean:100`

```lean
theorem duplicate_target (D : LiteralByteProtocol.Decoder) :
    Round154.DuplicateTarget (campaign D) 0
```

## AspisRR157Joint.lean

Executes the indexed tree followed by the reused transcript and opening reads; reconstructs the same private run from the actual issued log.

### `indexed_recover` — `AspisRR157Joint.lean:15`

```lean
theorem indexed_recover (base : Leaf) (K J : Bytes → State) (n i : Nat)
    (agree : ∀ a v, (a,v) ∈ indexedLog base K n i → J a = K a) :
    indexedValue base J n i = indexedValue base K n i ∧
    ∀ root off,
      indexedBuild base J root n i off = indexedBuild base K root n i off ∧
      indexedEvents base J root n i off = indexedEvents base K root n i off
```

### `joint_eval` — `AspisRR157Joint.lean:73`

```lean
theorem joint_eval (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
    eval K (jointProgram base n x h) = (jointLog base n K x,Round47.replay x h (jointRun base n K x))
```

## AspisRR157Law.lean

Derives the same-program joint output law and chronological provider, including planted cache histories.

### `replay_output` — `AspisRR157Law.lean:19`

```lean
theorem replay_output (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (codeAt base n 0 x h)).2 =
      Round47.replay x h (eval H (codeAt base n 0 x h)).2.privateRun
```

### `lawAt` — `AspisRR157Law.lean:29`

```lean
theorem lawAt (base : Leaf) (n : Nat) :
    ConditionalTableLawFixed (Round47.simulator (runsAt base n)) 1 (codeAt base n)
```

### `providerAt` — `AspisRR157Law.lean:48`

```lean
theorem providerAt (base : Leaf) (n : Nat) :
    ChronologicalProviderFixed 1 (cellCount n+75) (codeAt base n)
```

### `law` — `AspisRR157Law.lean:73`

```lean
theorem law (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (runs base)) 1 (code base)
```

### `provider` — `AspisRR157Law.lean:76`

```lean
theorem provider (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) (code base)
```

## AspisRR157Openings.lean

Proves the exact two opening occurrences, source opening budget, and finite-tape classification.

### `openings_eq` — `AspisRR157Openings.lean:17`

```lean
theorem openings_eq (r : SRun) : Round71.openings r = explicitOpenings r.events
```

### `explicit_append` — `AspisRR157Openings.lean:33`

```lean
theorem explicit_append (es fs : List SEvent) :
    explicitOpenings (es ++ fs) = explicitOpenings es ++ explicitOpenings fs
```

### `indexed_no_openings` — `AspisRR157Openings.lean:37`

```lean
theorem indexed_no_openings (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    explicitOpenings (indexedEvents base K root n i off) = []
```

### `query_no_openings` — `AspisRR157Openings.lean:45`

```lean
theorem query_no_openings (x : Public) (log : List (Bytes × State)) :
    explicitOpenings ((log.map (Round87.queryEvent x)).map SEvent.ordinary) = []
```

### `joint_openings` — `AspisRR157Openings.lean:51`

```lean
theorem joint_openings (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round71.openings (jointRun base n K x) =
      [indexedLeaf base 0 (K (indexedAddress base 0)) (indexedValue base K n 0),
       indexedLeaf base 1 (K (indexedAddress base 1)) (indexedValue base K n 0)]
```

### `sourceBudget` — `AspisRR157Openings.lean:60`

```lean
theorem sourceBudget (base : Leaf) : Round71.SourceOpeningBudget (code base)
```

### `classified` — `AspisRR157Openings.lean:72`

```lean
theorem classified (base : Leaf) : Round89.HonestRunsClassified (code base)
```

## AspisRR157Published.lean

Retains publication while proving exact joint law, provider, budget, and classifier preservation.

### `publish_replay` — `AspisRR157Published.lean:24`

```lean
theorem publish_replay (n : Nat) (x : Public) (h : History) (r : SRun) :
    publish n x (Round47.replay x h r) =
      Round47.replay x h {r with result
```

### `published_eval` — `AspisRR157Published.lean:32`

```lean
theorem published_eval (base : Leaf) (n : Nat) (seed : Fin 1) (x : Public) (h : History)
    (H : Bytes → State) :
    eval H (publishedCodeAt base n seed x h) =
      ((eval H (codeAt base n seed x h)).1,publish n x (eval H (codeAt base n seed x h)).2)
```

### `published_law` — `AspisRR157Published.lean:41`

```lean
theorem published_law (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (publishedRuns base)) 1 (publishedCode base)
```

### `published_provider` — `AspisRR157Published.lean:66`

```lean
theorem published_provider (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) (publishedCode base)
```

### `published_sourceBudget` — `AspisRR157Published.lean:74`

```lean
theorem published_sourceBudget (base : Leaf) : Round71.SourceOpeningBudget (publishedCode base)
```

### `valid_result` — `AspisRR157Published.lean:80`

```lean
theorem valid_result (x : Public) (h : History) (r : SRun) (result : Reply)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : Round50.TreeBuild n) (i : Nat) :
    b.valid x h {r with result
```

### `wellformed_result` — `AspisRR157Published.lean:89`

```lean
theorem wellformed_result (x : Public) (h : History) (r : SRun) (result : Reply) :
    Round50.WellFormedTree x h {r with result
```

### `published_classified` — `AspisRR157Published.lean:95`

```lean
theorem published_classified (base : Leaf) : Round89.HonestRunsClassified (publishedCode base)
```

## AspisRR157Reads.lean

Classifies indexed tree reads and identifies saved leaf positions and source height.

### `indexed_first` — `AspisRR157Reads.lean:15`

```lean
theorem indexed_first (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (0,indexedLeaf base 0 (K (indexedAddress base 0)) root) ∈
      (indexedBuild base K root n 0 0).leaves
```

### `indexed_second` — `AspisRR157Reads.lean:22`

```lean
theorem indexed_second (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (1,indexedLeaf base 1 (K (indexedAddress base 1)) root) ∈
      (indexedBuild base K root (n+1) 0 0).leaves
```

### `indexed_log_receipts` — `AspisRR157Reads.lean:29`

```lean
theorem indexed_log_receipts (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) (a : Bytes) (v : State) (mem : (a,v) ∈ indexedLog base K n i) :
    (∃ j l, (j,l) ∈ (indexedBuild base K root n i off).leaves ∧
      SourceLeaf .C1 l ∧ a = l.address ∧ v = l.label) ∨
      ∃ q : NodeReceipt, q ∈ (indexedBuild base K root n i off).nodes 0 base.instanceId .C1 i ∧
        a = q.address x ∧ v = K a
```

### `indexed_no_challenge` — `AspisRR157Reads.lean:60`

```lean
theorem indexed_no_challenge (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ indexedLog base K n 0
```

### `joint_heights` — `AspisRR157Reads.lean:74`

```lean
theorem joint_heights (base : Leaf) (K : Bytes → State) (x : Public) (n : Nat) (eq : n = 18) :
    SourceHeights (jointRun base n K x)
```

### `joint_tree_read` — `AspisRR157Reads.lean:84`

```lean
theorem joint_tree_read (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (mem : (a,v) ∈ indexedLog base (complete h.table H) n 0) :
    ∃ k, Round89.ReadOfKind x h (Round47.replay x h (jointRun base n (complete h.table H) x))
      (jointLog base n (complete h.table H) x) i a v k
```

## AspisRR157Result.lean

Joins actual salt separation, duplicate exclusion, selected saving-owner existence, and exact zero acceptance-event masses.

### `distinct_saved_salts` — `AspisRR157Result.lean:14`

```lean
theorem distinct_saved_salts (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (t u : Tree) (l m : Leaf)
    (sl : Round67.HonestSave (run H (campaign D)).2.2.2 t l)
    (sm : Round67.HonestSave (run H (campaign D)).2.2.2 u m)
    (different : Round67.coordinate t l ≠ Round67.coordinate u m) : l.salt ≠ m.salt
```

### `indexed_selected_rejecting_satisfier` — `AspisRR157Result.lean:31`

```lean
theorem indexed_selected_rejecting_satisfier (D : LiteralByteProtocol.Decoder) (iv : State)
    (coins : HonestIdeal.Coins) :
    Round154.DuplicateTarget (campaign D) 0 ∧
    (∀ H, ¬ Round67.DuplicateHonestLeaf (run H (campaign D))) ∧
    (∃ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign D) [] [])[j]? = some f ∧
      f.origin = .verifier ∧ f.address = queryAddress H ∧
      Round110.selector (Round105.prefixOfCut f) = some s ∧
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1 ∧
      (∀ v, (f.address,v) ∉ f.beforeLog)) ∧
    Round154.mass (campaign D) (Round154.reused (campaign D) coins) = 0 ∧
    Round154.mass (campaign D) (Round117.acceptedResidual D iv
      (2*Round89.cellCount 18+1264) (campaign D) coins) = 0
```

## AspisRR157Salts.lean

Proves position injectivity below the explicit three-byte range, actual call-byte separation, and recovery of salts from equal leaf addresses.

### `salt_position` — `AspisRR157Salts.lean:15`

```lean
theorem salt_position (b c : Leaf) (i j : Nat) (hi : i < 16777216) (hj : j < 16777216)
    (eq : salt b i = salt c j) : i = j
```

### `salt_call` — `AspisRR157Salts.lean:23`

```lean
theorem salt_call (a b i j : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (eq : salt (Round156.base a) i = salt (Round156.base b) j) : a = b
```

### `address_salt` — `AspisRR157Salts.lean:29`

```lean
theorem address_salt (l m : Leaf) (eq : l.address = m.address) : l.salt = m.salt
```

## AspisRR157Satisfier.lean

Proves every END premise jointly on the same campaign and applies RR_end_one with zero duplicate charge.

### `campaign_satisfier` — `AspisRR157Satisfier.lean:14`

```lean
theorem campaign_satisfier (D : LiteralByteProtocol.Decoder) (iv : State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode ∧
    ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode ∧
    Round71.SourceOpeningBudget callCode ∧
    (∀ H, Round95.HonestRunsClassified callCode (run H (campaign D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (campaign D))).1 ≤ 2*Round89.cellCount 18+1264) ∧
    (∀ H, (eval H (erase (campaign D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (campaign D) = 2) ∧
    (∀ (H : Bytes → State) (j : Nat) (cut : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign D) [] [])[j]? = some cut →
      Round110.selector (Round105.prefixOfCut cut) = some s →
      Round71.k cut.beforeCalls cut.beforeCalls.length s.owner.2.1 ≤ 1) ∧
    MissingTarget (campaign D) D 1 ∧ CollisionTarget (campaign D) iv (2*Round89.cellCount 18+1264) 1 ∧
    DuplicateTarget (campaign D) 0 ∧ OutsideTarget (campaign D) D 1 ∧ ReuseTarget (campaign D) D 1
```

### `residual_positive` — `AspisRR157Satisfier.lean:35`

```lean
theorem residual_positive : 0 < residualExpression
```

### `END_instantiated` — `AspisRR157Satisfier.lean:41`

```lean
theorem END_instantiated (D : LiteralByteProtocol.Decoder) (iv : State) (coins : HonestIdeal.Coins) :
    weakMass (erase (campaign D)) ≤
      lazyMean (erase (campaign D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (campaign D)))) + residualExpression + 4
```

## AspisRR157Selected.lean

Proves the query is actually issued by the terminal verifier; every selected owner at the resulting completed inventory has one saving call; derives an unconditional existential cut using a clean-oracle existence theorem.

### `terminal_input` — `AspisRR157Selected.lean:16`

```lean
theorem terminal_input (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    terminal D H = AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
      (Round155.proofInput Round155.fixedPublic (indexedValue (base 1) H 18 0))
```

### `query_read` — `AspisRR157Selected.lean:23`

```lean
theorem query_read (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    queryAddress H ∈ (eval H (terminal D H)).1.map Prod.fst
```

### `actual_carries_saves` — `AspisRR157Selected.lean:51`

```lean
theorem actual_carries_saves (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (v : Invocation SRun) (mem : v ∈ (run H (campaign D)).2.2.2) (id : CommitmentId)
    (carried : Round95.Carries v.call.privateRun id) :
    ∃ root pos label, .save id root pos label ∈ Round47.trace v.publicInput v.history v.call
```

### `selected_k_one` — `AspisRR157Selected.lean:75`

```lean
theorem selected_k_one (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Round72.QueryCut) (s : Round105.Selection)
    (atCut : f ∈ Round72.cuts H (campaign D) [] [])
    (past : f.beforeCalls = (run H (campaign D)).2.2.2)
    (chosen : Round110.selector (Round105.prefixOfCut f) = some s) :
    Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1
```

### `selected_cut` — `AspisRR157Selected.lean:107`

```lean
theorem selected_cut (D : LiteralByteProtocol.Decoder) (iv : State) :
    ∃ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H (campaign D) [] [])[j]? = some f ∧
      f.origin = .verifier ∧ f.address = queryAddress H ∧
      Round110.selector (Round105.prefixOfCut f) = some s ∧
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 = 1 ∧
      (∀ v, (f.address,v) ∉ f.beforeLog)
```

## AspisRR157Shape.lean

Connects the returned call to its actual source-height marker, saved leaf, openings, reply, and replay log.

### `rootOf_joint` — `AspisRR157Shape.lean:15`

```lean
theorem rootOf_joint (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public) :
    rootOf n (jointRun base n H x) = indexedValue base H n 0
```

### `source_eval` — `AspisRR157Shape.lean:19`

```lean
theorem source_eval (base : Leaf) (n : Nat) (seed : Fin 1) (H : Bytes → State)
    (x : Public) (pub : Round84.SourcePublic x) (h : History) :
    eval H (publishedCodeAt base n seed x h) =
      (jointLog base n H x,
       Round47.replay x h {jointRun base n H x with
         result
```

### `published_fields` — `AspisRR157Shape.lean:29`

```lean
theorem published_fields (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    let call
```

### `joint_saved` — `AspisRR157Shape.lean:39`

```lean
theorem joint_saved (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (h : History)
    (agree : TableAgrees K h.table) (j : Nat) (l : Leaf)
    (mem : (j,l) ∈ (indexedBuild base K (indexedValue base K n 0) n 0 0).leaves) :
    Round49.Saved (jointRun base n K x) .C1 l
```

### `source_shape` — `AspisRR157Shape.lean:49`

```lean
theorem source_shape (base : Leaf) (n : Nat) (H : Bytes → State) (x : Public)
    (pub : Round84.SourcePublic x) (h : History) (agree : TableAgrees H h.table) :
    let call
```

## AspisRR157Submission.lean

Proves the actual submission statement and stored bytes, rejection, and exact zero reused-accept and accepted-residual masses; refutes positive masses for the unchanged submission shape.

### `forgery_fields` — `AspisRR157Submission.lean:13`

```lean
theorem forgery_fields (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign D))).2.1.forgery.statement = Round155.fixedPublic ∧
    (eval H (erase (campaign D))).2.1.forgery.stored = []
```

### `not_new` — `AspisRR157Submission.lean:26`

```lean
theorem not_new (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ NewStatement (eval H (erase (campaign D)))
```

### `rejected` — `AspisRR157Submission.lean:37`

```lean
theorem rejected (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign D))).2.2 ≠ true
```

### `zero_mass` — `AspisRR157Submission.lean:52`

```lean
theorem zero_mass (D : LiteralByteProtocol.Decoder) (E : Round56.Observation → Prop)
    (never : ∀ H, ¬ E (run H (campaign D))) : Round154.mass (campaign D) E = 0
```

### `reused_residual_masses` — `AspisRR157Submission.lean:63`

```lean
theorem reused_residual_masses (D : LiteralByteProtocol.Decoder) (iv : State)
    (coins : HonestIdeal.Coins) :
    Round154.mass (campaign D) (Round154.reused (campaign D) coins) = 0 ∧
    Round154.mass (campaign D) (Round117.acceptedResidual D iv
      (2*Round89.cellCount 18+1264) (campaign D) coins) = 0
```

### `unchanged_submission_obstruction` — `AspisRR157Submission.lean:74`

```lean
theorem unchanged_submission_obstruction (D : LiteralByteProtocol.Decoder) (iv : State)
    (coins : HonestIdeal.Coins) :
    ¬ (0 < Round154.mass (campaign D) (Round154.reused (campaign D) coins) ∨
      0 < Round154.mass (campaign D) (Round117.acceptedResidual D iv
        (2*Round89.cellCount 18+1264) (campaign D) coins))
```

## AspisRR157Tree.lean

Defines the position-indexed leaf salt, actual recursive oracle program, log, build, and structured events; proves their symbolic execution equations and lengths.

### `indexed_leaf_source` — `AspisRR157Tree.lean:60`

```lean
theorem indexed_leaf_source (base : Leaf) (i : Nat) (label root : State) :
    SourceLeaf .C1 (indexedLeaf base i label root)
```

### `indexed_leaf_address` — `AspisRR157Tree.lean:63`

```lean
theorem indexed_leaf_address (base : Leaf) (i : Nat) (label root : State) :
    (indexedLeaf base i label root).address = indexedAddress base i
```

### `indexed_eval` — `AspisRR157Tree.lean:66`

```lean
theorem indexed_eval (base : Leaf) (K : Bytes → State) (n i : Nat) :
    eval K (indexedProgram base n i) = (indexedLog base K n i,indexedValue base K n i)
```

### `indexed_log_length` — `AspisRR157Tree.lean:72`

```lean
theorem indexed_log_length (base : Leaf) (K : Bytes → State) (n i : Nat) :
    (indexedLog base K n i).length = cellCount n
```

### `indexed_events_length` — `AspisRR157Tree.lean:78`

```lean
theorem indexed_events_length (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (indexedEvents base K root n i off).length = cellCount n
```

### `indexed_build_root` — `AspisRR157Tree.lean:84`

```lean
theorem indexed_build_root (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (indexedBuild base K root n i off).root = indexedValue base K n i
```

### `indexed_build_event` — `AspisRR157Tree.lean:88`

```lean
theorem indexed_build_event (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (indexedBuild base K root n i off).event + 1 = off+cellCount n
```

### `indexed_raw_reads` — `AspisRR157Tree.lean:92`

```lean
theorem indexed_raw_reads (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) :
    allReads x ((indexedEvents base K root n i off).flatMap SEvent.erase) = indexedLog base K n i
```

### `indexed_log_consistent` — `AspisRR157Tree.lean:102`

```lean
theorem indexed_log_consistent (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ∀ av ∈ indexedLog base K n i, av.2 = K av.1
```

## AspisRR157Validity.lean

Proves received-answer correctness and complete indexed build validity in an agreeing history.

### `raw_received` — `AspisRR157Validity.lean:15`

```lean
theorem raw_received (K : Bytes → State) (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
    (j : Nat) (a : Bytes) : receivedAt x h r j a (K a) = K a
```

### `slice_event` — `AspisRR157Validity.lean:32`

```lean
theorem slice_event (r : SRun) (before after : List SEvent) (e : SEvent)
    (eq : r.events = before ++ e :: after) : r.eventAt before.length = some e
```

### `indexed_valid` — `AspisRR157Validity.lean:36`

```lean
theorem indexed_valid (base : Leaf) (K : Bytes → State) (root : State)
    (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
    (n i off : Nat) (before after : List SEvent) (offset : before.length = off)
    (eq : r.events = before ++ indexedEvents base K root n i off ++ after) :
    (indexedBuild base K root n i off).valid x h r base.instanceId .C1 root i
```
