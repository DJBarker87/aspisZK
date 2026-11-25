Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; the terminal-arm target is not proved.

Round 318 compiled statements. Every item is a model theorem or a local model accounting lemma, not a source refinement. Parameters are universally quantified. Statements are reproduced without their proofs.

`lean/refine/AspisRR318Boundaries.lean:29` (`AspisRR.Round318.campaign_tail_marked_boundaries`):

```lean
theorem campaign_tail_marked_boundaries {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (markedPrefix tape C D d i)).2 = some inp → i+m < k →
    ∀ j, j < m → ∃ next,
      (originEval H (markedPrefix tape C D d (i+1+j))).2 = some next ∧
      (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) m
        ((originEval H (markedPrefix tape C D d i)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.1[j]? =
        some ((originEval H (markedPrefix tape C D d (i+1+j))).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d next)).1,
          (next, (eval H (AspisR33.HitMass.verifier D d next)).2))
```

`lean/refine/AspisRR318Boundaries.lean:70` (`AspisRR.Round318.campaign_marked_boundaryAt`):

```lean
theorem campaign_marked_boundaryAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (originEval H (markedPrefix tape C D d j)).2 = some inp ∧
      (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) k [] [])).2.1[j]? =
        some ((originEval H (markedPrefix tape C D d j)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D d inp)).2))
```

`lean/refine/AspisRR318Boundaries.lean:102` (`AspisRR.Round318.campaign_marked_boundary_separated`):

```lean
theorem campaign_marked_boundary_separated {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (j : Nat) (hj : j < k) :
    ∃ inp,
      (originEval H (markedPrefix tape C D (RoundKS14.decision RoundKS14.separatedNode) j)).2 = some inp ∧
      (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
        (prodNKAt tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2[j]? =
        some ((originEval H (markedPrefix tape C D (RoundKS14.decision RoundKS14.separatedNode) j)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp)).1,
          (inp, (eval H (AspisR33.HitMass.verifier D (RoundKS14.decision RoundKS14.separatedNode) inp)).2))
```

`lean/refine/AspisRR318Campaign.lean:21` (`AspisRR.Round318.originSegmentAt_present`):

```lean
theorem originSegmentAt_present {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp
```

`lean/refine/AspisRR318Campaign.lean:32` (`AspisRR.Round318.marked_nextAt`):

```lean
theorem marked_nextAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i+1)
    (hi : (originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i+1 < k) :
    ∃ tail next,
      let p := originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i
      let pn := originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial (i+1)
      let L := (originEval H p).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1
      originEval H (originProdNKAt tape C D d fallback L verdicts) = (tail,next) ∧
      L ++ tail.map Prod.snd = (originEval H pn).1.map Prod.snd ∧
      (originEval H pn).2 = some next ∧
      askCount tail + remainingAsksAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial (i+1) =
        remainingAsksAt (Round196.sampleN tape) (Round196.callCodeN tape)
          Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial i
```

`lean/refine/AspisRR318Campaign.lean:64` (`AspisRR.Round318.campaign_tail_asks_leAt`):

```lean
theorem campaign_tail_asks_leAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).2 = some inp →
    i+m < k →
    segmentAsks (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) m
      ((originEval H (originSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d C 0 Round168.Fixed.initial i)).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 ≤
      remainingAsksAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial i
```

`lean/refine/AspisRR318Count.lean:22` (`AspisRR.Round318.segmentAsks_matched_leAt`):

```lean
theorem segmentAsks_matched_leAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNKAt tape C D d fallback) k [] [])).2.2 ≤
      askReadsAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D d H C 0 Round168.Fixed.initial
```

`lean/refine/AspisRR318Count.lean:43` (`AspisRR.Round318.segmentAsks_matched_budgetAt`):

```lean
theorem segmentAsks_matched_budgetAt {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNKAt C D d Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D d
      (originProdNKAt (Round196.extTape t) C D d fallback) k [] [])).2.2 ≤ Q_H
```

`lean/refine/AspisRR318Execution.lean:42` (`AspisRR.Round318.countedSegmentAt_present`):

```lean
theorem countedSegmentAt_present {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (eval H (countedSegmentAt sample code nc pc D d C j h i)).2 = some inp
```

`lean/refine/AspisRR318Execution.lean:87` (`AspisRR.Round318.erase_originSegmentAt`):

```lean
theorem erase_originSegmentAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    eraseOrigin (originSegmentAt sample code nc pc D d C j h i) =
      countedSegmentAt sample code nc pc D d C j h i
```

`lean/refine/AspisRR318Execution.lean:135` (`AspisRR.Round318.countedSegmentAt_old`):

```lean
theorem countedSegmentAt_old {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    countedSegmentAt sample code nc pc D AspisR33.dV_aspisR33 C j h i =
      countedSegment sample code nc pc D C j h i
```

`lean/refine/AspisRR318Execution.lean:159` (`AspisRR.Round318.originSegmentAt_old`):

```lean
theorem originSegmentAt_old {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) :
    originSegmentAt sample code nc pc D AspisR33.dV_aspisR33 C j h i =
      originSegment sample code nc pc D C j h i
```

`lean/refine/AspisRR318Execution.lean:183` (`AspisRR.Round318.askReadsAt_old`):

```lean
theorem askReadsAt_old {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askReadsAt sample code nc pc D AspisR33.dV_aspisR33 H C j h =
      askReads sample code nc pc D H C j h
```

`lean/refine/AspisRR318Execution.lean:196` (`AspisRR.Round318.AdvBudgetNKAt_old`):

```lean
theorem AdvBudgetNKAt_old {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) :
    AdvBudgetNKAt C D AspisR33.dV_aspisR33 Q_H ↔ AdvBudgetNK C D Q_H
```

`lean/refine/AspisRR318Fuel.lean:42` (`AspisRR.Round318.first_ask_fuelAt`):

```lean
theorem first_ask_fuelAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askCount (originEval H (originSegmentAt sample code nc pc D d C j h 0)).1 +
      remainingAsksAt sample code nc pc D d H C j h 0 = askReadsAt sample code nc pc D d H C j h
```

`lean/refine/AspisRR318HonestRoute.lean:30` (`AspisRR.Round318.sampler_route_zero`):

```lean
theorem sampler_route_zero (tape : Nat → State) (H : Bytes → State) (j : Nat)
    (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((eval H (Round196.sampleN tape j 0)).1.map (fun q => (false,q))) = 0
```

`lean/refine/AspisRR318HonestRoute.lean:43` (`AspisRR.Round318.joint_route_inert`):

```lean
theorem joint_route_inert (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (x : Public) (full : List (Bytes × State)) (hI : NodeInert full)
    (T : Table Bytes State) (hT : ∀ a v, T a = some v → (a,v) ∈ full)
    (hsub : ∀ q ∈ Round163Core.jointLog σ b 18 K x, q ∈ full) :
    routeWeightDec NodeDec T
      ((Round163Core.jointLog σ b 18 K x).map (fun q => (false,q))) ≤
        (16365/100000:ℚ)/(2:ℚ)^100
```

`lean/refine/AspisRR318Model.lean:43` (`AspisRR.Round318.gameNKAt_old`):

```lean
theorem gameNKAt_old {Seed Tape : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (xs hs : List Public) (q : Nat)
    (h : History) (acc : List (Input × Bool)) :
    gameNKAt sample code nc pc D AspisR33.dV_aspisR33 C j xs hs q h acc =
      gameNK sample code nc pc D C j xs hs q h acc
```

`lean/refine/AspisRR318Model.lean:67` (`AspisRR.Round318.genNKAt_old`):

```lean
theorem genNKAt_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) :
    genNKAt tape C D AspisR33.dV_aspisR33 = genNK tape C D
```

`lean/refine/AspisRR318Next.lean:21` (`AspisRR.Round318.originSegmentAt_next_prefix`):

```lean
theorem originSegmentAt_next_prefix {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail, (originEval H (originSegmentAt sample code nc pc D d C j h (i+1))).1 =
      (originEval H (originSegmentAt sample code nc pc D d C j h i)).1 ++
      ((eval H (AspisR33.HitMass.verifier D d inp)).1.map (fun x => (true,x))) ++ tail
```

`lean/refine/AspisRR318Prover.lean:30` (`AspisRR.Round318.prodNKAt_eval_prefix`):

```lean
theorem prodNKAt_eval_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) (H : Bytes → State)
    (L rest : List (Bytes × State)) (verdicts : List (Input × Bool)) (inp : Input)
    (hl : L ++ rest = (eval H (countedSegmentAt (Round196.sampleN tape)
      (Round196.callCodeN tape) Round155.tape Round155.tape D d C 0
      Round168.Fixed.initial verdicts.length)).1)
    (hi : (eval H (countedSegmentAt (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C 0 Round168.Fixed.initial verdicts.length)).2 = some inp) :
    eval H (prodNKAt tape C D d fallback L verdicts) = (rest, inp)
```

`lean/refine/AspisRR318Prover.lean:51` (`AspisRR.Round318.erase_originProdNKAt`):

```lean
theorem erase_originProdNKAt {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (fallback : Input) :
    eraseAdv (originProdNKAt tape C D d fallback) = prodNKAt tape C D d fallback
```

`lean/refine/AspisRR318Prover.lean:59` (`AspisRR.Round318.prodNKAt_old`):

```lean
theorem prodNKAt_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    prodNKAt tape C D AspisR33.dV_aspisR33 fallback = Round297.prodNK tape C D fallback
```

`lean/refine/AspisRR318Prover.lean:65` (`AspisRR.Round318.originProdNKAt_old`):

```lean
theorem originProdNKAt_old {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    originProdNKAt tape C D AspisR33.dV_aspisR33 fallback = originProdNK tape C D fallback
```

`lean/refine/AspisRR318Remove.lean:23` (`AspisRR.Round318.originSegmentAt_replay_next`):

```lean
theorem originSegmentAt_replay_next {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail,
      let p := originSegmentAt sample code nc pc D d C j h i
      let next := originSegmentAt sample code nc pc D d C j h (i+1)
      let prior := (originEval H p).1 ++
        ((eval H (AspisR33.HitMass.verifier D d inp)).1.map (fun x => (true,x)))
      (originEval H next).1 = prior ++ tail ∧
      originEval H (replayOrigin (prior.map Prod.snd) next) = (tail, (originEval H next).2)
```

`lean/refine/AspisRR318Route.lean:31` (`AspisRR.Round318.routeWeightDec_honest_eq`):

```lean
theorem routeWeightDec_honest_eq (dec : AspisRows40.Starts.BDec)
    (T : Table Bytes State) (tr : List (Bytes × State)) :
    routeWeightDec dec T (tr.map (fun q => (false,q))) =
      decoderFirstWeight dec charge40 T tr
```

`lean/refine/AspisRR318Route.lean:42` (`AspisRR.Round318.honest_route_eq_old`):

```lean
theorem honest_route_eq_old (T : Table Bytes State) (tr : List (Bytes × State)) :
    routeWeightDec NodeDec T (tr.map (fun q => (false,q))) =
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr
```

`lean/refine/AspisRR318Route.lean:51` (`AspisRR.Round318.covered_weight_zero`):

```lean
theorem covered_weight_zero (full : List (Bytes × State)) :
    ∀ tr : List (Bytes × State),
    (∀ q ∈ tr, q ∈ full) →
    (∀ q ∈ tr, ∀ T : Table Bytes State,
      (∀ a v, T a = some v → (a,v) ∈ full) → AspisRows40.FinalStarts.decFinal q.1 T = none) →
    ∀ T : Table Bytes State, (∀ a v, T a = some v → (a,v) ∈ full) →
      decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T tr = 0
```

`lean/refine/AspisRR318Route.lean:79` (`AspisRR.Round318.indexed_route_zero`):

```lean
theorem indexed_route_zero (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (full : List (Bytes × State)) (hI : NodeInert full) (n i : Nat)
    (T : Table Bytes State) (hT : ∀ a v, T a = some v → (a,v) ∈ full)
    (hsub : ∀ q ∈ Round163Core.indexedLog σ b K n i, q ∈ full) :
    routeWeightDec NodeDec T
      ((Round163Core.indexedLog σ b K n i).map (fun q => (false,q))) = 0
```

`lean/refine/AspisRR318Route.lean:93` (`AspisRR.Round318.chain_route_perCall`):

```lean
theorem chain_route_perCall (K : Bytes → State) (x : Public) (c1 : State)
    (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((Round77.buildLog K x c1 Round87.payload 71).map (fun q => (false,q))) ≤ perCall
```

`lean/refine/AspisRR318Route.lean:105` (`AspisRR.Round318.perCall_units`):

```lean
theorem perCall_units : perCall = honestChainUnits / (2:ℚ)^100
```

`lean/refine/AspisRR318Route.lean:110` (`AspisRR.Round318.chain_route_units`):

```lean
theorem chain_route_units (K : Bytes → State) (x : Public) (c1 : State)
    (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((Round77.buildLog K x c1 Round87.payload 71).map (fun q => (false,q))) ≤
        (16365/100000:ℚ)/(2:ℚ)^100
```

`lean/refine/AspisRR318Route.lean:118` (`AspisRR.Round318.chain_envelope_exceeds_submission`):

```lean
theorem chain_envelope_exceeds_submission : (152/1000:ℚ)/(2:ℚ)^100 < perCall
```

`lean/refine/AspisRR318Separated.lean:23` (`AspisRR.Round318.segmentAsks_separated_le`):

```lean
theorem segmentAsks_separated_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOrigins D
      (originProdNKAt tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2.2 ≤
      askReadsAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode)
        H C 0 Round168.Fixed.initial
```

`lean/refine/AspisRR318Separated.lean:34` (`AspisRR.Round318.segmentAsks_separated_budget`):

```lean
theorem segmentAsks_separated_budget {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNKAt C D (RoundKS14.decision RoundKS14.separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) (H : Bytes → State) :
    segmentAsks (eval H (campOrigins D
      (originProdNKAt (Round196.extTape t) C D (RoundKS14.decision RoundKS14.separatedNode) fallback)
      k [] [])).2.2 ≤ Q_H
```

`lean/refine/AspisRR318Split.lean:29` (`AspisRR.Round318.campaign_split_NK_separated`):

```lean
theorem campaign_split_NK_separated {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q Q_H : Nat)
    (askBudget : AdvBudgetNKAt C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t)
    (readBudget : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode)
        (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) H k [] [] ≤ Q) :
    RoundKSC2.nodeCampaignWin D
      (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) k ≤
      (Q_H:ℚ)*capMax + (k:ℚ)*verifierCharge40 +
      routeMassDec NodeDec D
        (originProdNKAt (Round196.extTape t) C D (decision separatedNode) fallback) k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126
```

`lean/refine/AspisRR318Step.lean:23` (`AspisRR.Round318.next_ask_fuelAt`):

```lean
theorem next_ask_fuelAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    askCount (originEval H (originSegmentAt sample code nc pc D d C j h (i+1))).1 +
      remainingAsksAt sample code nc pc D d H C j h (i+1) =
    askCount (originEval H (originSegmentAt sample code nc pc D d C j h i)).1 +
      (eval H (AspisR33.HitMass.verifier D d inp)).1.length +
      remainingAsksAt sample code nc pc D d H C j h i
```

`lean/refine/AspisRR318Step.lean:68` (`AspisRR.Round318.next_tail_fuelAt`):

```lean
theorem next_tail_fuelAt {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegmentAt sample code nc pc D d C j h i)).2 = some inp) :
    ∃ tail,
      let p := originSegmentAt sample code nc pc D d C j h i
      let next := originSegmentAt sample code nc pc D d C j h (i+1)
      let v := (eval H (AspisR33.HitMass.verifier D d inp)).1
      (originEval H next).1 = (originEval H p).1 ++ v.map (fun x => (true,x)) ++ tail ∧
      originEval H (replayOrigin ((originEval H p).1.map Prod.snd ++ v) next) =
        (tail, (originEval H next).2) ∧
      askCount tail + remainingAsksAt sample code nc pc D d H C j h (i+1) =
        remainingAsksAt sample code nc pc D d H C j h i
```
