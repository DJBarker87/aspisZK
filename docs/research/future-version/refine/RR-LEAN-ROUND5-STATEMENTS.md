# Round 5 theorem statements (source declarations)
Conditional model/composition results, not a pinned-source refinement. Full binders below are copied verbatim from Lean; focused compile and axiom evidence is recorded separately.

## AspisRRTightScope.lean

SHA256 `f460d7acf2eb75226523b8f63e57c06f83d36f01b0685ca0fbc3a5c8054916b9`.

AspisRRTightScope.lean:52

```lean
theorem tightened_separation (S : Simulator) (pubPrefix : Public → CallPublic → List Bytes)
    (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn) (x : Public) (h : History)
    (ow : CallRecord × ℚ) (hm : ow ∈ S x h) (hp : 0 < ow.2) (s : State)
    (good : ¬ BadState (footprint pubPrefix build drawn x h ow.1) (bytes s)) :
    ∀ av ∈ ow.1.log,
      av.1 ≠ squeeze (bytes s) ∧ av.1 ≠ advance (bytes s)
```

AspisRRTightScope.lean:67

```lean
theorem tightened_programming_separation (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (pubPrefix : Public → CallPublic → List Bytes) (build : Public → Draws → List Bytes)
    (drawn : Public → History → CallRecord → Draws)
    (hs : S6' S pubPrefix build drawn) (hs2 : S2 S spec)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2) (s : State)
    (good : ¬ BadState (footprint pubPrefix build drawn x h ow.1) (bytes s)) :
    ∀ av ∈ ow.1.log ++ ow.1.programmed,
      av.1 ≠ squeeze (bytes s) ∧ av.1 ≠ advance (bytes s)
```

AspisRRTightScope.lean:87

```lean
theorem prefetch_excluded (H : Bytes → State) (pub : Bytes) (root : State)
    (allowed : List Bytes)
    (outside : AspisR1.RawTranscriptFrameBytes.publicInit pub root ∉ allowed) :
    ¬ (∀ av ∈ (eval H (AspisRR.ScopePrefetch.prefetch pub root)).1,
      av.1 ∈ allowed)
```

AspisRRTightScope.lean:101

```lean
theorem empty_prefetch_excluded (H : Bytes → State) (pub : Bytes) (root : State) :
    ¬ (∀ av ∈ (eval H (AspisRR.ScopePrefetch.prefetch pub root)).1,
      av.1 ∈ ([] : List Bytes))
```

AspisRRTightScope.lean:108

```lean
theorem publicInit_public_injective (target own : Bytes) (targetRoot ownRoot : State)
    (he : AspisR1.RawTranscriptFrameBytes.publicInit target targetRoot =
      AspisR1.RawTranscriptFrameBytes.publicInit own ownRoot) : target = own
```

AspisRRTightScope.lean:124

```lean
theorem other_prefix_prefetch_excluded (H : Bytes → State)
    (target own : Bytes) (targetRoot ownRoot : State) (different : target ≠ own) :
    ¬ (∀ av ∈ (eval H (AspisRR.ScopePrefetch.prefetch target targetRoot)).1,
      av.1 ∈ [AspisR1.RawTranscriptFrameBytes.publicInit own ownRoot])
```

## AspisRRWitnessFree.lean

SHA256 `e944dcd612bd07ec9e14e202626b84eab990473991c31782a6581f4d8a2ea903`.

AspisRRWitnessFree.lean:26

```lean
theorem sample_witness_erase {Seed O : Type}
    (P : Program Bytes State (Public × Witness)) (valid : ValidSample P)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (seed : Seed) (h : History) (k : Public → Reply → History → Program Bytes State O) :
    bind (track P h) (fun xh =>
      bind (track (Prove (fun x _ s => sim s x xh.2) seed xh.1.1 xh.1.2) xh.2)
        (fun rh => k xh.1.1 rh.1 rh.2)) =
    bind (track (publicOnly P) h) (fun xh =>
      bind (track (sim seed xh.1 xh.2) xh.2) (fun rh => k xh.1 rh.1 rh.2))
```

AspisRRWitnessFree.lean:75

```lean
theorem allSim_witness_free {Seed : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) :
    allSimGame sample sim nc pc adv j xs hs q h =
      witnessFreeGame (fun i seed => publicOnly (sample i seed)) sim nc pc adv j xs hs q h
```

## AspisRRHonestIdeal.lean

SHA256 `c2d8ad01da8561679166098046addeb6fb1222575c944696593d192ad0db4145`.

AspisRRHonestIdeal.lean:25

```lean
theorem win_is_public (r : Run) : Win_h r ↔ publicWin (publicRecord r)
```

AspisRRHonestIdeal.lean:29

```lean
theorem win_public_transport (r s : Run) (h : publicRecord r = publicRecord s) :
    Win_h r ↔ Win_h s
```

AspisRRHonestIdeal.lean:52

```lean
theorem shared_nullifier_key (x y : Public) (w : Witness)
    (valid : LiteralProtocol.relation x w) (shared : SharesNullifier x y) :
    NullifierKey y w
```

AspisRRHonestIdeal.lean:63

```lean
theorem ideal_win_split (r : Run) (c : Coins) (win : Win_h r) :
    KSFailure r c ∨ WHSuccess r c
```

AspisRRHonestIdeal.lean:80

```lean
theorem mean_add {A : Type} [Fintype A] (f g : A → ℚ) :
    mean (fun a => f a + g a) = mean f + mean g
```

AspisRRHonestIdeal.lean:84

```lean
theorem split_score (r : Run) :
    Operational.honestTest r ≤ coinScore KSFailure r + coinScore WHSuccess r
```

AspisRRHonestIdeal.lean:102

```lean
theorem lazy_le_add {O : Type} (P : Program Bytes State O) (t : Table Bytes State)
    (f g h : View Bytes State O → ℚ) (bound : ∀ r, f r ≤ g r + h r) :
    lazyMean P t f ≤ lazyMean P t g + lazyMean P t h
```

AspisRRHonestIdeal.lean:123

```lean
theorem ideal_honest_bound {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (P : Tape → Program Bytes State (Outcome × Bool)) (εKS εWH : ℚ)
    (ks : mean (fun t => lazyMean (P t) (fun _ => none) (coinScore KSFailure)) ≤ εKS)
    (wh : mean (fun t => lazyMean (P t) (fun _ => none) (coinScore WHSuccess)) ≤ εWH) :
    mean (fun t => honestMass (P t)) ≤ εKS + εWH
```

## AspisRRHonestChain.lean

SHA256 `c353e22847d326d3c090a68266b3435fcf517201f5c5e4c9717aaea7970b9484`.

Declaration context: `namespace AspisRR.Operational; variable {Seed Tape : Type} [Fintype Tape] [Nonempty Tape]`. These parameters are generalized by Lean. Elaborated `#check @...` statements are in the successful receipt stdout.

AspisRRHonestChain.lean:36

```lean
theorem publicHonestTest_bounded : Bounded publicHonestTest
```

AspisRRHonestChain.lean:44

```lean
theorem honest_public_campaign_transport
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_P : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εSim εErase εAlias : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j)
    (S : PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias) :
    mean (fun t => honestMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (mean (fun t => honestMass (experiment D d
          (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0 ⟨fun _ => none,[],[]⟩))) +
          ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j))
```

AspisRRHonestChain.lean:99

```lean
theorem ideal_family_eq
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) :
    idealRunFamily sample sim nc pc D d adv = publicIdealRunFamily sample sim nc pc D d adv
```

AspisRRHonestChain.lean:114

```lean
theorem RR_honest_round5
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i seed, ValidSample (sample i seed))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (Q_H Q_P c_P c_S : Nat) (budget : CallLimit Q_P adv 0)
    (δ : ℚ) (εKS : Nat → ℚ) (εWH : Nat → Nat → ℚ)
    (εSim εErase εAlias : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (he : ∀ j < Q_P, 0 ≤ εSim j + εErase j + εAlias j)
    (S : PublicHybridDensity Q_P sample entry sim nc pc D d adv δ εSim εErase εAlias)
    (ks : mean (fun t : Tape => lazyMean (publicIdealRunFamily sample sim nc pc D d adv t)
      (fun _ => none) (coinScore KSFailure)) ≤ εKS (Q_H + Q_P*(c_P+c_S)))
    (wh : mean (fun t : Tape => lazyMean (publicIdealRunFamily sample sim nc pc D d adv t)
      (fun _ => none) (coinScore WHSuccess)) ≤ εWH Q_H Q_P) :
    mean (fun t => honestMass (realExperiment sample entry nc pc D d adv t)) ≤
      poleFactor δ ^ (8*Q_P) *
        (εKS (Q_H + Q_P*(c_P+c_S)) + εWH Q_H Q_P +
          ∑ j ∈ Finset.range Q_P, (εSim j + εErase j + εAlias j))
```

## AspisRRScopeProgramming.lean

SHA256 `04cfa57a94a35b237d8bdd3064ede698e20effc4c7a5d54b888f078e7036a0f2`.

AspisRRScopeProgramming.lean:27

```lean
theorem scope_permits_own_programming (address : Public → Bytes) (v : State) :
    S6' (ownProgrammingSimulator address v) (fun x _ => [address x]) (fun _ _ => [])
      (fun _ _ _ => emptyProgrammingDraws) ∧
    (∀ x h, IsLaw (ownProgrammingSimulator address v x h)) ∧
    ∀ x h, ∃ ow ∈ ownProgrammingSimulator address v x h,
      0 < ow.2 ∧ (address x,v) ∈ ow.1.programmed ∧ (address x,v) ∈ ow.1.log
```
