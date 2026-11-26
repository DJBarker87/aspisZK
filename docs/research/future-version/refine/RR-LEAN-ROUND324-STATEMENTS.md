Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; terminal-arm target not proved.

All declarations below are model theorems or proof-local model helpers. No source refinement or terminal probability bound is claimed. Parameters and proof-local hypotheses are classified in `RR-LEAN-ROUND324-RECORD.md`.

`AspisRR324Blocks.lean:44` — `AspisRR.Round324.blocksAt_run`.

```lean
theorem blocksAt_run {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History)
    (xs hs : List Public) (q : Nat) (acc : List (Input × Bool)) :
    let bs
```

`AspisRR324Blocks.lean:83` — `AspisRR.Round324.blocks_run`.

```lean
theorem blocks_run (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    (run H (genNK node tape C D d)).1 = (blocks node tape C D d H).flatMap KBlk.log ∧
    (run H (genNK node tape C D d)).2.2.2 = (blocks node tape C D d H).flatMap KBlk.vis ∧
    (run H (genNK node tape C D d)).2.1.subs = (blocks node tape C D d H).filterMap KBlk.subRec ∧
    ((blocks node tape C D d H).filter KBlk.isSub).length = k
```

`AspisRR324Boundary.lean:17` — `AspisRR.Round324.blocksAt_boundary`.

```lean
theorem blocksAt_boundary {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (inp : Input)
    (hi : (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    blockBoundary (blocksAt sample code nc pc D d H C j h) i =
      some ((eval H (countedSegmentAt sample code nc pc D d C j h i)).1 ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1,
        (inp,(eval H (AspisR33.HitMass.verifier D d inp)).2))
```

`AspisRR324Boundary.lean:50` — `AspisRR.Round324.campaign_entry_blocks`.

```lean
theorem campaign_entry_blocks (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (i : Nat) (hi : i < k) :
    (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[i]? =
      blockBoundary (blocks node tape C D d H) i
```

`AspisRR324Entries.lean:24` — `AspisRR.Round324.entries_length`.

```lean
theorem entries_length (pre bs : List KBlk) :
    (entries pre bs).length = (bs.filter KBlk.isSub).length
```

`AspisRR324Entries.lean:31` — `AspisRR.Round324.entries_get_view`.

```lean
theorem entries_get_view (pre bs : List KBlk) (i : Nat) :
    ((entries pre bs).map Prod.snd)[i]? =
      (blockBoundary bs i).map (fun r => (pre.flatMap KBlk.log ++ r.1,r.2))
```

`AspisRR324Entries.lean:61` — `AspisRR.Round324.entries_selected`.

```lean
theorem entries_selected (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    (entries [] (pre ++ KBlk.sub L inp ok V :: post))[(pre.filter KBlk.isSub).length]? =
      some (pre.flatMap KBlk.vis,(pre.flatMap KBlk.log ++ L ++ V,(inp,ok)))
```

`AspisRR324Entries.lean:79` — `AspisRR.Round324.campaign_entries`.

```lean
theorem campaign_entries (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) :
    (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 =
      (entries [] (blocks node tape C D d H)).map Prod.snd
```

`AspisRR324Fresh.lean:29` — `AspisRR.Round324.blockFreshScore_raw`.

```lean
theorem blockFreshScore_raw (bs : List KBlk) (coins : HonestIdeal.Coins) :
    blockFreshScore Round47.drawn rawFails bs coins = Round281.selectedFreshScore bs coins
```

`AspisRR324Fresh.lean:42` — `AspisRR.Round324.campaign_indexed_fresh`.

```lean
theorem campaign_indexed_fresh {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (i : Nat) (hi : i < k) (coins : Coins) :
    ∃ pre post L V inp ok,
      blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post ∧
      (pre.filter KBlk.isSub).length = i ∧
      (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[i]? =
        some (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) ∧
      (blockFresh roots fails pre (KBlk.sub L inp ok V) coins ↔
        freshEntry roots fails (pre.flatMap KBlk.vis)
          (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) coins)
```

`AspisRR324Fresh.lean:62` — `AspisRR.Round324.campaign_indexed_selectedFresh`.

```lean
theorem campaign_indexed_selectedFresh (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (i : Nat) (hi : i < k) (coins : HonestIdeal.Coins) :
    ∃ pre post L V inp ok,
      blocks node tape C D d H = pre ++ KBlk.sub L inp ok V :: post ∧
      (pre.filter KBlk.isSub).length = i ∧
      (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2[i]? =
        some (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) ∧
      (Round281.selectedFresh pre (KBlk.sub L inp ok V) coins ↔
        freshEntry Round47.drawn rawFails (pre.flatMap KBlk.vis)
          (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) coins)
```

`AspisRR324NodeFresh.lean:22` — `AspisRR.Round324.nodeFailsAt_item29`.

```lean
theorem nodeFailsAt_item29 (D : LiteralByteProtocol.Decoder) (r : RunView)
    (coins : HonestIdeal.Coins) :
    nodeFailsAt item29Node D r coins ↔ RoundKSC2.nodeFails D r coins
```

`AspisRR324NodeFresh.lean:27` — `AspisRR.Round324.nodeFreshScore_campaign`.

```lean
theorem nodeFreshScore_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    blockFreshScore (Round321.drawn node) (nodeFailsAt node D)
      (Round272.cut (blocks node tape C D d H)) coins =
      campaignFreshCount (Round321.drawn node) (nodeFailsAt node D)
        ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins
```

`AspisRR324NodeFresh.lean:42` — `AspisRR.Round324.campaignFreshCount_pos`.

```lean
theorem campaignFreshCount_pos {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (contexts : List (List (Invocation SRun)))
    (runs : List RunView) (coins : Coins)
    (hp : 0 < campaignFreshCount roots fails contexts runs coins) :
    ∃ r ∈ runs, fails r coins
```

`AspisRR324NodeFresh.lean:62` — `AspisRR.Round324.item29_freshScore_event`.

```lean
theorem item29_freshScore_event {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (coins : HonestIdeal.Coins)
    (hp : 0 < blockFreshScore (Round321.drawn item29Node) (nodeFailsAt item29Node D)
      (Round272.cut (blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H)) coins) :
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
      (prodNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2,
      RoundKSC2.nodeFails D r coins
```

`AspisRR324Reuse.lean:16` — `AspisRR.Round324.submission_prefix_unique`.

```lean
theorem submission_prefix_unique (pre post pre' post' : List KBlk)
    (L V L' V' : List (Bytes × State)) (inp inp' : Input) (ok ok' : Bool)
    (he : pre ++ KBlk.sub L inp ok V :: post = pre' ++ KBlk.sub L' inp' ok' V' :: post')
    (hi : (pre.filter KBlk.isSub).length = (pre'.filter KBlk.isSub).length) :
    pre = pre' ∧ inp = inp'
```

`AspisRR324Reuse.lean:56` — `AspisRR.Round324.reusedK_selected`.

```lean
theorem reusedK_selected (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    Round243.ReusedK (pre ++ KBlk.sub L inp ok V :: post) (pre.filter KBlk.isSub).length ↔
      reused Round47.drawn (pre.flatMap KBlk.vis) inp
```

`AspisRR324Reuse.lean:79` — `AspisRR.Round324.selectedFresh_iff_entry`.

```lean
theorem selectedFresh_iff_entry (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (coins : HonestIdeal.Coins) :
    Round281.selectedFresh pre (KBlk.sub L inp ok V) coins ↔
      freshEntry Round47.drawn rawFails (pre.flatMap KBlk.vis)
        (pre.flatMap KBlk.log ++ L ++ V,(inp,ok)) coins
```

`AspisRR324Sum.lean:22` — `AspisRR.Round324.prefixScore_entries`.

```lean
theorem prefixScore_entries {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (pre bs : List KBlk) (coins : Coins) :
    Round273.prefixScore (fun pre b => if blockFresh roots fails pre b coins then 1 else 0) pre bs =
      ((entries pre bs).map (fun e => if freshEntry roots fails e.1 e.2 coins then 1 else 0)).sum
```

`AspisRR324Sum.lean:33` — `AspisRR.Round324.zip_entry_projections`.

```lean
theorem zip_entry_projections (es : List (List (Invocation SRun) × RunView)) :
    (es.map Prod.fst).zip (es.map Prod.snd) = es
```

`AspisRR324Sum.lean:40` — `AspisRR.Round324.blockFreshScore_campaign`.

```lean
theorem blockFreshScore_campaign {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : Coins) :
    blockFreshScore roots fails (blocks node tape C D d H) coins =
      campaignFreshCount roots fails ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins
```

`AspisRR324Sum.lean:53` — `AspisRR.Round324.selectedFreshScore_campaign`.

```lean
theorem selectedFreshScore_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    Round281.selectedFreshScore (Round272.cut (blocks node tape C D d H)) coins =
      campaignFreshCount Round47.drawn rawFails ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins
```

`AspisRR324Sum.lean:63` — `AspisRR.Round324.selectedFreshScore_le_campaign`.

```lean
theorem selectedFreshScore_le_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    Round281.selectedFreshScore (Round272.cut (blocks node tape C D d H)) coins ≤
      campaignFreshCount Round47.drawn rawFails ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins
```
