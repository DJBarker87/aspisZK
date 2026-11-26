All declarations below are in `AspisRR.Round320`. These are model and accounting results, not source refinements. Every theorem statement is reproduced in full; definitions are in the named sources. The record states the retained hypotheses and open obligations.

`AspisRR320Accounting.lean:22` — `originSegmentAt_present`

```lean
theorem originSegmentAt_present (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp
```

`AspisRR320Accounting.lean:33` — `marked_nextAt`

```lean
theorem marked_nextAt (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i+1)
    (hi : (originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i+1 < k) :
    ∃ tail next,
      let p
```

`AspisRR320Accounting.lean:65` — `campaign_tail_asks_leAt`

```lean
theorem campaign_tail_asks_leAt (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp →
    i+m < k →
    segmentAsks (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) m
      ((originEval H (originSegmentAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 ≤
      remainingAsksAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial i
```

`AspisRR320Accounting.lean:95` — `segmentAsks_matched_leAt`

```lean
theorem segmentAsks_matched_leAt (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNK node tape C D d fallback) k [] [])).2.2 ≤
      askReadsAt (Round196.sampleN tape) (callCodeN node tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial
```

`AspisRR320Accounting.lean:116` — `segmentAsks_matched_budgetAt`

```lean
theorem segmentAsks_matched_budgetAt (node : NodeAddress) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK node C D d Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNK node (Round196.extTape t) C D d fallback) k [] [])).2.2 ≤ Q_H
```

`AspisRR320Accounting.lean:127` — `campaign_tail_route_exact`

```lean
theorem campaign_tail_route_exact (node : NodeAddress) (dec : AspisRows40.Starts.BDec) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (markedPrefix node tape C D d i)).2 = some inp → i+m < k →
    routeWeightDec dec emptyTable (originEval H (markedPrefix node tape C D d i)).1 +
      segmentRouteDec dec
        (applyTrace emptyTable ((originEval H (markedPrefix node tape C D d i)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1))
        (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) m
          ((originEval H (markedPrefix node tape C D d i)).1.map Prod.snd ++
            (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix node tape C D d (i+m))).1
```

`AspisRR320Accounting.lean:179` — `campaign_route_exact`

```lean
theorem campaign_route_exact (node : NodeAddress) (dec : AspisRows40.Starts.BDec) {n m : Nat}
    (tape : Nat → State) (C : CampNK n (m+1)) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec dec emptyTable
      (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) (m+1) [] [])).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix node tape C D d m)).1
```

`AspisRR320Bound.lean:33` — `collisionCharge_eq`

```lean
theorem collisionCharge_eq (Q_H k n : Nat) :
    collisionCharge Q_H k n = Round319.collisionCharge (totalReadBound Q_H k n) k
```

`AspisRR320Bound.lean:39` — `campaign_split_NK`

```lean
theorem campaign_split_NK {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤
      (Q_H:ℚ)*capMax + (k:ℚ)*verifierCharge40 +
      routeMassDec NodeDec D (originProdNK item29Node (Round196.extTape t) C D
        (decision separatedNode) fallback) k + collisionCharge Q_H k n + (k:ℚ)/(2:ℚ)^126
```

`AspisRR320Bound.lean:66` — `campaign_bound_NK`

```lean
theorem campaign_bound_NK {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤ campaignBound Q_H k n
```

`AspisRR320Boundaries.lean:23` — `campaign_tail_marked_boundaries`

```lean
theorem campaign_tail_marked_boundaries (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (markedPrefix node tape C D d i)).2 = some inp → i+m < k →
    ∀ j, j < m → ∃ next,
      (originEval H (markedPrefix node tape C D d (i+1+j))).2 = some next ∧
      (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) m
        ((originEval H (markedPrefix node tape C D d i)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.1[j]? =
        some ((originEval H (markedPrefix node tape C D d (i+1+j))).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d next)).1,
          (next, (eval H (AspisR33.HitMass.verifier D d next)).2))
```

`AspisRR320Boundaries.lean:64` — `campaign_marked_boundaryAt`

```lean
theorem campaign_marked_boundaryAt (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (originEval H (markedPrefix node tape C D d j)).2 = some inp ∧
      (eval H (campOriginsAt D d (originProdNK node tape C D d fallback) k [] [])).2.1[j]? =
        some ((originEval H (markedPrefix node tape C D d j)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D d inp)).2))
```

`AspisRR320Boundaries.lean:96` — `campaign_marked_boundary_separated`

```lean
theorem campaign_marked_boundary_separated (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (originEval H (markedPrefix node tape C D (RoundKS14.decision RoundKS14.separatedNode) j)).2 = some inp ∧
      (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
        (prodNK node tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2[j]? =
        some ((originEval H (markedPrefix node tape C D (RoundKS14.decision RoundKS14.separatedNode) j)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp)).2))
```

`AspisRR320CallReads.lean:14` — `joint_log_length`

```lean
theorem joint_log_length (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf)
    (n : Nat) (K : Bytes → State) (x : Public) :
    (jointLog node σ b n K x).length = Round89.cellCount n + 75
```

`AspisRR320CallReads.lean:20` — `call_read_count`

```lean
theorem call_read_count (node : NodeAddress) (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) :
    (eval H (callCodeN node tape seed x h)).1.length ≤ 524362
```

`AspisRR320CallReads.lean:28` — `call_with_sampler_read_count`

```lean
theorem call_with_sampler_read_count (node : NodeAddress) (tape : Nat → State)
    (j : Nat) (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (Round196.sampleN tape j 0)).1.length +
      (eval H (callCodeN node tape seed x h)).1.length ≤ 786507
```

`AspisRR320Campaign.lean:24` — `prefix_route_sharp`

```lean
theorem prefix_route_sharp {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (j : Nat) (h : History) (i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T (originEval H (originSegmentAt
      (Round196.sampleN tape) (callCodeN item29Node tape)
      Round155.tape Round155.tape D d C j h i)).1 ≤ (n:ℚ) * honestCallCharge
```

`AspisRR320Campaign.lean:37` — `campaign_route_sharp`

```lean
theorem campaign_route_sharp {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec NodeDec emptyTable
      (eval H (campOrigins D (originProdNK item29Node tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2.2 ≤
      (n:ℚ) * honestCallCharge
```

`AspisRR320Campaign.lean:53` — `routeMass_sharp`

```lean
theorem routeMass_sharp {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    routeMassDec NodeDec D (originProdNK item29Node tape C D
      (RoundKS14.decision RoundKS14.separatedNode) fallback) k ≤ (n:ℚ) * honestCallCharge
```

`AspisRR320Honest.lean:23` — `indexed_recover`

```lean
theorem indexed_recover (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K J : Bytes → State) (n i : Nat)
    (agree : ∀ a v, (a,v) ∈ (indexedLog node σ) base K n i → J a = K a) :
    (indexedValue node σ) base J n i = (indexedValue node σ) base K n i ∧
    ∀ root off,
      (indexedBuild node σ) base J root n i off = (indexedBuild node σ) base K root n i off ∧
      (indexedEvents node σ) base J root n i off = (indexedEvents node σ) base K root n i off
```

`AspisRR320Honest.lean:81` — `joint_eval`

```lean
theorem joint_eval (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (h : History) :
    eval K ((jointProgram node σ) base n x h) = ((jointLog node σ) base n K x,replay node x h ((jointRun node σ) base n K x))
```

`AspisRR320Honest.lean:101` — `published_eval`

```lean
theorem published_eval (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat)
    (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    eval H (publishedCodeAt node σ base n seed x h) =
      ((eval H (codeAt node σ base n seed x h)).1,
        Round163Core.publish σ n x (eval H (codeAt node σ base n seed x h)).2)
```

`AspisRR320Honest.lean:108` — `indexedRun_old`

```lean
theorem indexedRun_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    indexedRun Fixed.nodeAddress σ base K n = Round163Core.indexedRun σ base K n
```

`AspisRR320Honest.lean:112` — `jointLog_old`

```lean
theorem jointLog_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    jointLog Fixed.nodeAddress σ base n K x = Round163Core.jointLog σ base n K x
```

`AspisRR320Honest.lean:116` — `jointRun_old`

```lean
theorem jointRun_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    jointRun Fixed.nodeAddress σ base n K x = Round163Core.jointRun σ base n K x
```

`AspisRR320Honest.lean:121` — `jointFinish_old`

```lean
theorem jointFinish_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History)
    (tr chain : List (Bytes × State)) (s v u w : State) :
    jointFinish Fixed.nodeAddress σ base n x h tr chain s v u w =
      Round163Core.jointFinish σ base n x h tr chain s v u w
```

`AspisRR320Honest.lean:128` — `jointProgram_old`

```lean
theorem jointProgram_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) :
    jointProgram Fixed.nodeAddress σ base n x h = Round163Core.jointProgram σ base n x h
```

`AspisRR320Honest.lean:132` — `jointCode_old`

```lean
theorem jointCode_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    jointCode Fixed.nodeAddress σ base n = Round163Core.jointCode σ base n
```

`AspisRR320Honest.lean:137` — `codeAt_old`

```lean
theorem codeAt_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    codeAt Fixed.nodeAddress σ base n = Round163Core.codeAt σ base n
```

`AspisRR320Honest.lean:142` — `publishedCodeAt_old`

```lean
theorem publishedCodeAt_old (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    publishedCodeAt Fixed.nodeAddress σ base n = Round163Core.publishedCodeAt σ base n
```

`AspisRR320Honest.lean:147` — `publishedCode_old`

```lean
theorem publishedCode_old (σ : Leaf → Nat → State) (base : Leaf) :
    publishedCode Fixed.nodeAddress σ base = Round163Core.publishedCode σ base
```

`AspisRR320Honest.lean:151` — `callCodeN_old`

```lean
theorem callCodeN_old (tape : Nat → State) :
    callCodeN Fixed.nodeAddress tape = Round196.callCodeN tape
```

`AspisRR320Model.lean:32` — `prodNK_eval_prefix`

```lean
theorem prodNK_eval_prefix (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (L rest : List (Bytes × State)) (verdicts : List (Input × Bool)) (inp : Input)
    (hl : L ++ rest = (eval H (countedSegmentAt (Round196.sampleN tape)
      (callCodeN node tape) Round155.tape Round155.tape D d C 0
      Round168.Fixed.initial verdicts.length)).1)
    (hi : (eval H (countedSegmentAt (Round196.sampleN tape) (callCodeN node tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length)).2 = some inp) :
    eval H (prodNK node tape C D d fallback L verdicts) = (rest, inp)
```

`AspisRR320Model.lean:53` — `erase_originProdNK`

```lean
theorem erase_originProdNK (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    eraseAdv (originProdNK node tape C D d fallback) = prodNK node tape C D d fallback
```

`AspisRR320Model.lean:77` — `prodNK_old`

```lean
theorem prodNK_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    prodNK Fixed.nodeAddress tape C D d fallback = Round318.prodNKAt tape C D d fallback
```

`AspisRR320Model.lean:83` — `originProdNK_old`

```lean
theorem originProdNK_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    originProdNK Fixed.nodeAddress tape C D d fallback =
      Round318.originProdNKAt tape C D d fallback
```

`AspisRR320Model.lean:90` — `genNK_old`

```lean
theorem genNK_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    genNK Fixed.nodeAddress tape C D d = Round318.genNKAt tape C D d
```

`AspisRR320Model.lean:95` — `AdvBudgetNK_old`

```lean
theorem AdvBudgetNK_old {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (Q_H : Nat) :
    AdvBudgetNK Fixed.nodeAddress C D d Q_H ↔ Round318.AdvBudgetNKAt C D d Q_H
```

`AspisRR320Num.lean:14` — `campaignBound_le_work`

```lean
theorem campaignBound_le_work (Q_H k n : Nat)
    (hpos : 1 ≤ Q_H+k+n) (hmax : Q_H+k+n ≤ 2^100) :
    campaignBound Q_H k n ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100
```

`AspisRR320Num.lean:49` — `campaign_work_bound`

```lean
theorem campaign_work_bound {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t)
    (hpos : 1 ≤ Q_H+k+n) (hmax : Q_H+k+n ≤ 2^100) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100
```

`AspisRR320Num.lean:59` — `campaign_work_bound_all`

```lean
theorem campaign_work_bound_all {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100
```

`AspisRR320Num.lean:83` — `table_zero_honest`

```lean
theorem table_zero_honest : campaignBound 0 1 0 =
    (152/1000:ℚ)/(2:ℚ)^100 + 12*4444^2/(2:ℚ)^256
```

`AspisRR320Num.lean:87` — `table_one_honest`

```lean
theorem table_one_honest : campaignBound 0 1 1 =
    (31565/100000:ℚ)/(2:ℚ)^100 + 12*790951^2/(2:ℚ)^256
```

`AspisRR320Num.lean:91` — `table_large`

```lean
theorem table_large : campaignBound (2^40) (2^20) (2^20) =
    (19462851166208/625:ℚ)/(2:ℚ)^100 + 12*1926553929902^2/(2:ℚ)^256
```

`AspisRR320Reads.lean:19` — `counted_length_le`

```lean
theorem counted_length_le {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (S B : Nat)
    (hs : ∀ j, (eval H (sample j (nc j))).1.length ≤ S)
    (hc : ∀ j x h, (eval H (code (pc j) x h)).1.length ≤ B)
    (hv : ∀ inp, (eval H (AspisR33.HitMass.verifier D d inp)).1.length ≤ 1111)
    {n k : Nat} (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    (eval H (countedSegmentAt sample code nc pc D d C j h i)).1.length ≤
      askReadsAt sample code nc pc D d H C j h + n*(S+B) + k*1111
```

`AspisRR320Reads.lean:64` — `advReads_le_log`

```lean
theorem advReads_le_log (D : LiteralByteProtocol.Decoder) (d : Decision)
    (A : RoundKS2.Adv) (H : Bytes → State) : ∀ k L verdicts,
    RoundKS4.advReads D d A H k L verdicts ≤
      (eval H (RoundKS2.camp D d A k L verdicts)).1.length
```

`AspisRR320Reads.lean:85` — `total_reads_le`

```lean
theorem total_reads_le {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) (H : Bytes → State) :
    RoundKS4.advReads D (decision separatedNode)
      (prodNK item29Node (Round196.extTape t) C D (decision separatedNode) fallback)
      H k [] [] ≤ totalReadBound Q_H k n
```

`AspisRR320Replay.lean:52` — `frameAddress_old`

```lean
theorem frameAddress_old (x : Public) (f : OwnFrame) :
    frameAddress Fixed.nodeAddress x f = Repaired.frameAddress x f
```

`AspisRR320Replay.lean:56` — `eventReads_old`

```lean
theorem eventReads_old (x : Public) (e : Event) :
    eventReads Fixed.nodeAddress x e = PVSim.Round23.eventReads x e
```

`AspisRR320Replay.lean:60` — `eventStep_old`

```lean
theorem eventStep_old (x : Public) (s : Acc) (e : Event) :
    eventStep Fixed.nodeAddress x s e = PVSim.Round23.step x s e
```

`AspisRR320Replay.lean:64` — `step_old`

```lean
theorem step_old (x : Public) (s : Acc) (e : SEvent) :
    step Fixed.nodeAddress x s e = sstep x s e
```

`AspisRR320Replay.lean:70` — `execute_old`

```lean
theorem execute_old (x : Public) (h : History) (r : SRun) :
    execute Fixed.nodeAddress x h r = PVSim.Round23.execute x h r.erase
```

`AspisRR320Replay.lean:77` — `replay_old`

```lean
theorem replay_old (x : Public) (h : History) (r : SRun) :
    replay Fixed.nodeAddress x h r = Round47.replay x h r
```

`AspisRR320Replay.lean:83` — `replay_private`

```lean
theorem replay_private (node : NodeAddress) (x : Public) (h : History) (r : SRun) :
    (replay node x h r).privateRun = r ∧ (replay node x h r).reply = r.result
```

`AspisRR320Replay.lean:90` — `frameFor_address`

```lean
theorem frameFor_address (node : NodeAddress) (x : Public) (a : Bytes)
    (hf : ∃ f : OwnFrame, frameAddress node x f = a) :
    frameAddress node x (frameFor node x a) = a
```

`AspisRR320Replay.lean:99` — `frameFor_old`

```lean
theorem frameFor_old (x : Public) (a : Bytes) :
    frameFor Fixed.nodeAddress x a = Round87.frameFor x a
```

`AspisRR320Replay.lean:105` — `queryEvent_old`

```lean
theorem queryEvent_old (x : Public) (av : Bytes × State) :
    queryEvent Fixed.nodeAddress x av = Round87.queryEvent x av
```

`AspisRR320Route.lean:20` — `honestCallCharge_nonneg`

```lean
theorem honestCallCharge_nonneg : 0 ≤ honestCallCharge
```

`AspisRR320Route.lean:24` — `item29_NodeDec_none`

```lean
theorem item29_NodeDec_none (l r : State) (T : Table Bytes State) :
    NodeDec (item29Node l r) T = none
```

`AspisRR320Route.lean:31` — `indexedLog_class`

```lean
theorem indexedLog_class (node : NodeAddress) (σ : Leaf → Nat → State) (b : Leaf)
    (K : Bytes → State) (n i : Nat) (q : Bytes × State)
    (hq : q ∈ indexedLog node σ b K n i) :
    (∃ j, q.1 = indexedAddress σ b j) ∨ ∃ l r, q.1 = node l r
```

`AspisRR320Route.lean:47` — `leaf_not_item29Node`

```lean
theorem leaf_not_item29Node (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) (l r : State) :
    indexedAddress σ b i ≠ item29Node l r
```

`AspisRR320Route.lean:56` — `not_all_tree_reads_nodeC`

```lean
theorem not_all_tree_reads_nodeC (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (i : Nat) : ¬ ∀ q ∈ indexedLog item29Node σ b K 0 i,
      ∃ l r, q.1 = item29Node l r
```

`AspisRR320Route.lean:64` — `indexedLog_dead`

```lean
theorem indexedLog_dead (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (n i : Nat) (q : Bytes × State) (hq : q ∈ indexedLog item29Node σ b K n i)
    (T : Table Bytes State) : NodeDec q.1 T = none
```

`AspisRR320Route.lean:76` — `indexed_route_zero`

```lean
theorem indexed_route_zero (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (n i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((indexedLog item29Node σ b K n i).map (fun q => (false,q))) = 0
```

`AspisRR320Route.lean:89` — `joint_route_sharp`

```lean
theorem joint_route_sharp (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (x : Public) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((jointLog item29Node σ b 18 K x).map (fun q => (false,q))) ≤ honestCallCharge
```

`AspisRR320Route.lean:116` — `call_route_sharp`

```lean
theorem call_route_sharp (tape : Nat → State) (seed : Fin 1) (x : Public)
    (h : History) (H : Bytes → State) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((eval H (callCodeN item29Node tape seed x h)).1.map (fun q => (false,q))) ≤
        honestCallCharge
```

`AspisRR320Tree.lean:23` — `item29_node_eq`

```lean
theorem item29_node_eq (l r : State) :
    item29Node l r = RoundKS23.node (fun i => if i = 0 then l else r)
```

`AspisRR320Tree.lean:27` — `item29_node_injective`

```lean
theorem item29_node_injective (l r l' r' : State)
    (h : item29Node l r = item29Node l' r') : l = l' ∧ r = r'
```

`AspisRR320Tree.lean:33` — `item29_node_length`

```lean
theorem item29_node_length (l r : State) : (item29Node l r).length = 66
```

`AspisRR320Tree.lean:36` — `item29_node_separated`

```lean
theorem item29_node_separated : RoundKS9.NodeTagSeparated item29Node
```

`AspisRR320Tree.lean:72` — `indexed_leaf_source`

```lean
theorem indexed_leaf_source (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    SourceLeaf .C1 ((indexedLeaf σ) base i label root)
```

`AspisRR320Tree.lean:75` — `indexed_leaf_address`

```lean
theorem indexed_leaf_address (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    ((indexedLeaf σ) base i label root).address = (indexedAddress σ) base i
```

`AspisRR320Tree.lean:78` — `indexed_eval`

```lean
theorem indexed_eval (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    eval K ((indexedProgram node σ) base n i) = ((indexedLog node σ) base K n i,(indexedValue node σ) base K n i)
```

`AspisRR320Tree.lean:84` — `indexed_log_length`

```lean
theorem indexed_log_length (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ((indexedLog node σ) base K n i).length = cellCount n
```

`AspisRR320Tree.lean:90` — `indexed_events_length`

```lean
theorem indexed_events_length (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedEvents node σ) base K root n i off).length = cellCount n
```

`AspisRR320Tree.lean:96` — `indexed_build_root`

```lean
theorem indexed_build_root (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild node σ) base K root n i off).root = (indexedValue node σ) base K n i
```

`AspisRR320Tree.lean:100` — `indexed_build_event`

```lean
theorem indexed_build_event (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild node σ) base K root n i off).event + 1 = off+cellCount n
```

`AspisRR320Tree.lean:104` — `indexed_raw_reads`

```lean
theorem indexed_raw_reads (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (root : State) (n i off : Nat) (x : Public) :
    ((indexedEvents node σ) base K root n i off).flatMap (RoundSalt46.eventReads node x) =
      (indexedLog node σ) base K n i
```

`AspisRR320Tree.lean:114` — `indexed_log_consistent`

```lean
theorem indexed_log_consistent (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ∀ av ∈ (indexedLog node σ) base K n i, av.2 = K av.1
```

`AspisRR320Tree.lean:119` — `indexedValue_old`

```lean
theorem indexedValue_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    indexedValue Fixed.nodeAddress σ base K n i = Round163Core.indexedValue σ base K n i
```

`AspisRR320Tree.lean:125` — `indexedLog_old`

```lean
theorem indexedLog_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    indexedLog Fixed.nodeAddress σ base K n i = Round163Core.indexedLog σ base K n i
```

`AspisRR320Tree.lean:131` — `indexedProgram_old`

```lean
theorem indexedProgram_old (σ : Leaf → Nat → State) (base : Leaf) (n i : Nat) :
    indexedProgram Fixed.nodeAddress σ base n i = Round163Core.indexedProgram σ base n i
```

`AspisRR320Tree.lean:137` — `indexedBuild_old`

```lean
theorem indexedBuild_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    indexedBuild Fixed.nodeAddress σ base K root n i off = Round163Core.indexedBuild σ base K root n i off
```

`AspisRR320Tree.lean:143` — `indexedEvents_old`

```lean
theorem indexedEvents_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    indexedEvents Fixed.nodeAddress σ base K root n i off = Round163Core.indexedEvents σ base K root n i off
```

`AspisRR320Tree.lean:149` — `indexedValue_salt`

```lean
theorem indexedValue_salt (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (n i : Nat) :
    indexedValue node σ base K n i =
      RoundSalt46.value node (fun j => indexedLeaf σ base j base.label base.root) K n i
```
