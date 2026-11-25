Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; the terminal-arm target is not proved. The requested honest-read route mass is not bounded. `NodeInert` / `mu_ev` alone does not control unrestricted tagged route weight: a compiled finite-table counterexample has no `Ev` and positive semantic-chain weight. This is not a counterexample for a complete `genNK` execution or a numerical lower bound on its route mass.

Round 317 continued from the first session's committed exit-0 results. The initial working tree was clean. Its receipts and final KSC import were already committed; no round-317 build scope remained. Both fetched branches were ancestors of this workspace. The imported `single_pass_final` and `campaign_split_final` remain available without a single-pass hypothesis. No earlier Lean file was changed.

Q1 is partial, with a newly identified execution mismatch. `originSegment`, `askReads`, `prodNK` and `genNK` use `dV_aspisR33`; `campOrigins` and the final KSC theorem use `decision separatedNode`. The earlier `campaign_marked_boundary` concerns the former campaign. It does not identify the separated campaign's log with that marked prefix. `replay_node_prefix_mismatch` gives an explicit replay counterexample using the existing honest oracle's distinct zero-node answers. This does not itself refute the requested campaign-wide inequality.

`campOriginsAt` is a new decision-parametric recorder. At `decision separatedNode` it equals the existing recorder exactly. At `dV_aspisR33`, `segmentAsks_matched_le` establishes the full campaign-wide inequality, and `segmentAsks_matched_budget` establishes Z ≤ Q_H under the existing `AdvBudgetNK`. These are results for the matched execution, not a substitution of the separated campaign for the requested one. The remaining fuel includes adversary reads after the final submission; they need not be counted by the campaign. The proof uses a first-segment fuel identity and induction over the remaining iterations. It does not require equality of the two counts.

Q2 is partial. `NodeInert_NodeDec` transfers inertness to the final decoder through its proved success domain. `mu_ev_campaign` bounds `Ev` for the actual separated recorded campaign from only its read-count budget. For B = Q + 1111 k, the envelope in units of 2^-100 is exactly 257 B² / 2^156. It is an event envelope, not the requested route-mass bound or a per-honest-call estimate.

The finite-table example has all table cells and its current read in `chainRouteLog`, no `Ev`, and an honest-tagged row-1 semantic frame with route weight `classCap 1 > (324/100000) / 2^100`. Thus no constant times the indicator of `Ev` bounds arbitrary tagged route weight from `NodeInert` and table coverage alone. The corrected local statement is `node_singleton_route_zero`, restricted explicitly to the node-address part. The full execution needs additional accounting for honest chain frames. Round 224's `proverFirstPaid_prodNM` uses freshness and reuse for those frames; it is not an unrestricted `routeMassDec` estimate. No per-call negligibility claim relative to 0.152 per submission is established here.

Q3 remains open: no `RR_end_NK`, per-submission freshness equivalence to the separated campaign, or summed freshness comparison is claimed. The next deliverable is a faithful execution bridge for the two verifier grammars, then an actual honest-chain route estimate or a compiled counterexample for a complete execution. No execution-equivalence hypothesis was added. The real program and any bit figure are out of scope.

All results below are model theorems or model counterexamples, not source refinements. All parameters are universally quantified. `AdvBudgetNK` is the existing adversary read-count budget; `readBudget` is the separated campaign read-count budget. `ht` is the injectivity condition already quantified by `AdvBudgetNK`. In the helpers, `hi`, `hv`, `hk`, `hI`, `hA` and `hT` are explicit execution cases, index relations, inertness, node membership or table coverage; none is assumed by the requested end theorem, which is not proved. No premise restricts adversary submissions or query contents.

Compiled statements and their limits follow. `remainingAsks` and `campOriginsAt` are defined in the cited new files. Except for the explicit counterexample and restricted node lemma, these statements do not bound route mass. The matched count statements do not apply the separated final theorem.

`lean/refine/AspisRR317Fuel.lean:38`:

```lean
theorem first_ask_fuel {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (H : Bytes → State) :
    askCount (originEval H (originSegment sample code nc pc D C j h 0)).1 +
      remainingAsks sample code nc pc D H C j h 0 = askReads sample code nc pc D H C j h
```

`lean/refine/AspisRR317Step.lean:19`:

```lean
theorem next_ask_fuel {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = some inp) :
    askCount (originEval H (originSegment sample code nc pc D C j h (i+1))).1 +
      remainingAsks sample code nc pc D H C j h (i+1) =
    askCount (originEval H (originSegment sample code nc pc D C j h i)).1 +
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1.length +
      remainingAsks sample code nc pc D H C j h i
```

`lean/refine/AspisRR317Step.lean:64`:

```lean
theorem next_tail_fuel {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State) (inp : Input)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = some inp) :
    ∃ tail,
      let p
```

`lean/refine/AspisRR317Campaign.lean:32`:

```lean
theorem originSegment_present {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (i : Nat) (H : Bytes → State) (hi : i < k) :
    ∃ inp, (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp
```

`lean/refine/AspisRR317Campaign.lean:43`:

```lean
theorem marked_next {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (i : Nat) (verdicts : List (Input × Bool)) (inp : Input)
    (hv : verdicts.length = i+1)
    (hi : (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp)
    (hk : i+1 < k) :
    ∃ tail next,
      let p
```

`lean/refine/AspisRR317Campaign.lean:75`:

```lean
theorem campaign_tail_asks_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∀ m i (verdicts : List (Input × Bool)) (inp : Input),
    verdicts.length = i+1 →
    (originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).2 = some inp →
    i+m < k →
    segmentAsks (eval H (campOriginsAt D AspisR33.dV_aspisR33 (originProdNK tape C D fallback) m
      ((originEval H (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial i)).1.map Prod.snd ++
        (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1) verdicts)).2.2 ≤
      remainingAsks (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D H C 0 Round168.Fixed.initial i
```

`lean/refine/AspisRR317Count.lean:20`:

```lean
theorem segmentAsks_matched_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D AspisR33.dV_aspisR33
      (originProdNK tape C D fallback) k [] [])).2.2 ≤
      askReads (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D H C 0 Round168.Fixed.initial
```

`lean/refine/AspisRR317Count.lean:41`:

```lean
theorem segmentAsks_matched_budget {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK C D Q_H) (t : Fin n → State) (ht : Function.Injective t)
    (H : Bytes → State) :
    segmentAsks (eval H (campOriginsAt D AspisR33.dV_aspisR33
      (originProdNK (Round196.extTape t) C D fallback) k [] [])).2.2 ≤ Q_H
```

`lean/refine/AspisRR317Count.lean:50`:

```lean
theorem campOriginsAt_separated (D : LiteralByteProtocol.Decoder) (A : OriginAdv) :
    ∀ m L h, campOriginsAt D (RoundKS14.decision RoundKS14.separatedNode) A m L h =
      campOrigins D A m L h
```

`lean/refine/AspisRR317Mismatch.lean:22`:

```lean
theorem replay_node_prefix_mismatch :
    let H
```

`lean/refine/AspisRR317Route.lean:28`:

```lean
theorem NodeInert_NodeDec (L : List (Bytes × State)) (hI : NodeInert L)
    (a : Bytes) (ha : NodeAddr L a) (T : Table Bytes State)
    (hT : ∀ b w, T b = some w → (b,w) ∈ L) : NodeDec a T = none
```

`lean/refine/AspisRR317Route.lean:37`:

```lean
theorem mu_ev_campaign (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q : Nat)
    (readBudget : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q) :
    lazyMean (campOrigins D A k [] []) emptyTable (fun v => indicator (Ev v.1)) ≤
      shiftEps (Q + k*1111)
```

`lean/refine/AspisRR317Route.lean:53`:

```lean
theorem shiftEps_units (B : Nat) :
    shiftEps B = ((257 * (B:ℚ)^2) / (2:ℚ)^156) / (2:ℚ)^100
```

`lean/refine/AspisRR317ChainRoute.lean:41`:

```lean
theorem chainRoute_notEv : ¬ Ev chainRouteLog
```

`lean/refine/AspisRR317ChainRoute.lean:54`:

```lean
theorem chainRoute_charge :
    charge40 (addrD9 0).toBytes (Tb9 0) = classCap 1
```

`lean/refine/AspisRR317ChainRoute.lean:81`:

```lean
theorem chainRoute_fresh : Tb9 0 (addrD9 0).toBytes = none
```

`lean/refine/AspisRR317ChainRoute.lean:90`:

```lean
theorem chainRoute_counterexample :
    NodeInert chainRouteLog ∧ ¬ Ev chainRouteLog ∧
    routeWeightDec NodeDec (Tb9 0) [(false,((addrD9 0).toBytes,st 3))] = classCap 1 ∧
    (324/100000:ℚ)/(2:ℚ)^100 < classCap 1
```

`lean/refine/AspisRR317RouteObstruction.lean:30`:

```lean
theorem chainRoute_table_covered : ∀ b w, Tb9 0 b = some w → (b,w) ∈ chainRouteLog
```

`lean/refine/AspisRR317RouteObstruction.lean:45`:

```lean
theorem routeWeight_not_controlled_by_Ev (c : ℚ) :
    ¬ (∀ (L : List (Bytes × State)) (T : Table Bytes State) (a : Bytes) (v : State),
      NodeInert L → (∀ b w, T b = some w → (b,w) ∈ L) → (a,v) ∈ L →
      routeWeightDec NodeDec T [(false,(a,v))] ≤ c * indicator (Ev L))
```

`lean/refine/AspisRR317RouteObstruction.lean:59`:

```lean
theorem node_singleton_route_zero (L : List (Bytes × State)) (T : Table Bytes State)
    (a : Bytes) (v : State) (hI : NodeInert L) (hA : NodeAddr L a)
    (hT : ∀ b w, T b = some w → (b,w) ∈ L) :
    routeWeightDec NodeDec T [(false,(a,v))] = 0
```

Validation: focused X20 compiles and axiom audits only. Every new source has a clean exit-0 receipt in `RR-LEAN-ROUND276-RECEIPTS.json`; the accepted axiom set is `[propext, Classical.choice, Quot.sound]`. The unchanged `AspisRRKS9Counter.lean` dependency was compiled into this lane's overlay because its object was missing. Other compiled imports were reused; no full regression was repeated. Two concrete canonical-decoding conversion attempts reached the recursion limit; replacing that conversion with a generic canonical-address lemma succeeded without raising any limit. All jobs used the recorded 8 GiB cap and no swap. No background job remains.

Landing check pending.

Status: target not yet established.

First-session evidence retained below.

Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`; the terminal-arm target is not proved. The honest-read route mass has not been bounded through `NodeInert` / `mu_ev`; its size in units of 2^-100 per honest call and comparison with 0.152 per submission are unestablished.

All new results are model-level helpers, not source refinements. The premise `hi` says the evaluated segment has no submission; it is a case condition on an execution, not a restriction on adversary queries or submissions. Other variables are universally quantified.

`lean/refine/AspisRR317Exhausted.lean:15`:

```lean
theorem originSegment_exhausted_add {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none)
    (m : Nat) :
    originEval H (originSegment sample code nc pc D C j h (i+m)) =
      originEval H (originSegment sample code nc pc D C j h i)
```

The evaluated segment remains unchanged at any later index. This does not establish the campaign-wide count inequality.

`lean/refine/AspisRR317Replay.lean:17`:

```lean
theorem exhausted_replay_add {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) {n k : Nat}
    (C : CampNK n k) (j : Nat) (h : History) (i : Nat) (H : Bytes → State)
    (hi : (originEval H (originSegment sample code nc pc D C j h i)).2 = none)
    (m : Nat) :
    (originEval H (replayOrigin
      ((originEval H (originSegment sample code nc pc D C j h i)).1.map Prod.snd)
      (originSegment sample code nc pc D C j h (i+m)))).1 = []
```

Replay after the complete exhausted prefix emits no further marked reads. This does not establish that every actual campaign prefix satisfies the replay premise.

The merged `AspisRRKSC5Final.lean` compiled in the X20 overlay; `single_pass_final` and `campaign_split_final` require no single-pass hypothesis. The split theorem still requires read and ask budgets. The new helper proofs and the imported final theorem have only the accepted standard axioms. Compile receipts, including unsuccessful attempts, are in `RR-LEAN-ROUND276-RECEIPTS.json`.

Remaining in order: establish the campaign-prefix invariant and telescope `segmentAsks ≤ askReads`, then apply `AdvBudgetNK`; derive or refute the interleaved `routeMassDec` bound through the round 224 route and quantify it; prove the per-submission and summed freshness comparisons and compose `RR_end_NK` using the split theorem with budget premises only. The real program and any bit figure are out of scope.

Landing check exits 0.

Status: target not yet established.
