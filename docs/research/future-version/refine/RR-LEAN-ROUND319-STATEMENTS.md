All declarations below are in `AspisRR.Round319`. These are model and accounting statements, not source refinements.

`AspisRR319Bound.lean:25` — `attackerWork`

```lean
def attackerWork (Q_H k n : Nat) : Nat
```

`AspisRR319Bound.lean:27` — `attackerWork_zero`

```lean
theorem attackerWork_zero (Q_H k : Nat) : attackerWork Q_H k 0 = Q_H + k
```

`AspisRR319Bound.lean:31` — `cQ`

```lean
def cQ : ℚ
```

`AspisRR319Bound.lean:32` — `ck`

```lean
def ck : ℚ
```

`AspisRR319Bound.lean:33` — `chRaw`

```lean
def chRaw : ℚ
```

`AspisRR319Bound.lean:35` — `collisionCharge`

```lean
def collisionCharge (Q k : Nat) : ℚ
```

`AspisRR319Bound.lean:39` — `rawCallCharge_units`

```lean
theorem rawCallCharge_units : rawCallCharge ≤ chRaw / (2:ℚ)^100
```

`AspisRR319Bound.lean:46` — `raw_coefficient_above_one`

```lean
theorem raw_coefficient_above_one : (1:ℚ) < chRaw
```

`AspisRR319Bound.lean:48` — `cap_units`

```lean
theorem cap_units : capMax ≤ cQ / (2:ℚ)^100
```

`AspisRR319Bound.lean:53` — `submission_units`

```lean
theorem submission_units : verifierCharge40 + 1/(2:ℚ)^126 ≤ ck/(2:ℚ)^100
```

`AspisRR319Bound.lean:60` — `campaign_bound_NK_raw`

```lean
theorem campaign_bound_NK_raw {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q Q_H : Nat)
    (askBudget : AdvBudgetNKAt C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t)
    (readBudget : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode)
        (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) H k [] [] ≤ Q) :
    nodeCampaignWin D
      (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) k ≤
      (cQ * Q_H + ck * k + chRaw * n + 0)/(2:ℚ)^100 + collisionCharge Q k
```

`AspisRR319Bound.lean:80` — `raw_affine_exceeds_work`

```lean
theorem raw_affine_exceeds_work :
    ((cQ*0 + ck*1 + chRaw*1 + 0)/(2:ℚ)^100) >
      (attackerWork 0 1 1 : ℚ)/(2:ℚ)^100
```

`AspisRR319Campaign.lean:24` — `prefix_route_le`

```lean
theorem prefix_route_le {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (B : ℚ) (hB : 0 ≤ B) (H : Bytes → State)
    (hs : ∀ j T, routeWeightDec NodeDec T
      ((eval H (sample j (nc j))).1.map (fun q => (false,q))) = 0)
    (hc : ∀ j x h T, routeWeightDec NodeDec T
      ((eval H (code (pc j) x h)).1.map (fun q => (false,q))) ≤ B)
    {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (j : Nat) (h : History) (i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T (originEval H
      (originSegmentAt sample code nc pc D d C j h i)).1 ≤ (n:ℚ) * B
```

`AspisRR319Campaign.lean:61` — `prefix_route_raw`

```lean
theorem prefix_route_raw {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (j : Nat) (h : History) (i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T (originEval H (originSegmentAt
      (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C j h i)).1 ≤ (n:ℚ) * rawCallCharge
```

`AspisRR319Campaign.lean:74` — `campaign_route_raw`

```lean
theorem campaign_route_raw {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec NodeDec emptyTable
      (eval H (campOrigins D (originProdNKAt tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2.2 ≤
      (n:ℚ) * rawCallCharge
```

`AspisRR319Campaign.lean:90` — `routeMass_raw`

```lean
theorem routeMass_raw {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    routeMassDec NodeDec D (originProdNKAt tape C D
      (RoundKS14.decision RoundKS14.separatedNode) fallback) k ≤ (n:ℚ) * rawCallCharge
```

`AspisRR319Honest.lean:22` — `rawCallCharge`

```lean
def rawCallCharge : ℚ
```

`AspisRR319Honest.lean:24` — `rawCallCharge_nonneg`

```lean
theorem rawCallCharge_nonneg : 0 ≤ rawCallCharge
```

`AspisRR319Honest.lean:28` — `joint_route_raw`

```lean
theorem joint_route_raw (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (x : Public) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((Round163Core.jointLog σ b 18 K x).map (fun q => (false,q))) ≤ rawCallCharge
```

`AspisRR319Honest.lean:67` — `call_route_raw`

```lean
theorem call_route_raw (tape : Nat → State) (seed : Fin 1) (x : Public)
    (h : History) (H : Bytes → State) (T : Table Bytes State) :
    routeWeightDec NodeDec T
      ((eval H (Round196.callCodeN tape seed x h)).1.map (fun q => (false,q))) ≤
        rawCallCharge
```

`AspisRR319Once.lean:22` — `campaign_tail_route_exact`

```lean
theorem campaign_tail_route_exact (dec : AspisRows40.Starts.BDec) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (markedPrefix tape C D d i)).2 = some inp → i+m < k →
    routeWeightDec dec emptyTable (originEval H (markedPrefix tape C D d i)).1 +
      segmentRouteDec dec
        (applyTrace emptyTable ((originEval H (markedPrefix tape C D d i)).1.map Prod.snd ++
          (eval H (AspisR33.HitMass.verifier D d inp)).1))
        (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) m
          ((originEval H (markedPrefix tape C D d i)).1.map Prod.snd ++
            (eval H (AspisR33.HitMass.verifier D d inp)).1) verdicts)).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix tape C D d (i+m))).1
```

`AspisRR319Once.lean:74` — `campaign_route_exact`

```lean
theorem campaign_route_exact (dec : AspisRows40.Starts.BDec) {n m : Nat}
    (tape : Nat → State) (C : CampNK n (m+1)) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec dec emptyTable
      (eval H (campOriginsAt D d (originProdNKAt tape C D d fallback) (m+1) [] [])).2.2 =
      routeWeightDec dec emptyTable (originEval H (markedPrefix tape C D d m)).1
```

`AspisRR319Replay.lean:22` — `put_present`

```lean
theorem put_present (T : Table Bytes State) (a b : Bytes) (v : State)
    (h : T b ≠ none) : put T a v b ≠ none
```

`AspisRR319Replay.lean:28` — `applyTrace_present`

```lean
theorem applyTrace_present (T : Table Bytes State) (tr : List (Bytes × State))
    (a : Bytes) (h : T a ≠ none) : applyTrace T tr a ≠ none
```

`AspisRR319Replay.lean:34` — `applyTrace_read_present`

```lean
theorem applyTrace_read_present (T : Table Bytes State) (tr : List (Bytes × State))
    (q : Bytes × State) (hq : q ∈ tr) : applyTrace T tr q.1 ≠ none
```

`AspisRR319Replay.lean:44` — `route_cached_zero`

```lean
theorem route_cached_zero (dec : AspisRows40.Starts.BDec) (xs : List Tagged)
    (T : Table Bytes State) (h : ∀ q ∈ xs, T q.2.1 ≠ none) :
    routeWeightDec dec T xs = 0
```

`AspisRR319Replay.lean:58` — `route_repeated_zero`

```lean
theorem route_repeated_zero (dec : AspisRows40.Starts.BDec) (xs : List Tagged)
    (T : Table Bytes State) :
    routeWeightDec dec (applyTrace T (xs.map Prod.snd)) xs = 0
```

`AspisRR319Route.lean:20` — `route_append`

```lean
theorem route_append (dec : AspisRows40.Starts.BDec) (T : Table Bytes State)
    (xs ys : List Tagged) :
    routeWeightDec dec T (xs ++ ys) = routeWeightDec dec T xs +
      routeWeightDec dec (applyTrace T (xs.map Prod.snd)) ys
```

`AspisRR319Route.lean:32` — `route_true_zero`

```lean
theorem route_true_zero (dec : AspisRows40.Starts.BDec) (T : Table Bytes State)
    (xs : List (Bytes × State)) :
    routeWeightDec dec T (xs.map (fun q => (true,q))) = 0
```

`AspisRR319Route.lean:43` — `route_boundary`

```lean
theorem route_boundary (dec : AspisRows40.Starts.BDec) (T : Table Bytes State)
    (xs ys : List Tagged) (v : List (Bytes × State)) :
    routeWeightDec dec T (xs ++ v.map (fun q => (true,q)) ++ ys) =
      routeWeightDec dec T xs +
        routeWeightDec dec (applyTrace T (xs.map Prod.snd ++ v)) ys
```
