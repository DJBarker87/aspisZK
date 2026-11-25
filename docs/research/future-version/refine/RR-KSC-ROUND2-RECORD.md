# RR-KSC round 2: nodeC campaign transport

Proved: d0 read budgets; conditional d1 pointwise transport, d2 counting bound, d3 D4 with the displayed coefficients, and d4 the ask/honest split. Open: lane (c)'s single-pass target, RR-LEAN's concrete origin correspondence, and a bound on its honest-read route mass. Obligation advanced: the D4 campaign theorem. These are model theorems, not implementation refinement or a contract figure.

Recovery after restart: the retained Level, Budget, Reads and CampaignBudget sources match the build host sources and have clean exit-0 receipts. No surviving lane job was found. Their unchanged compiles were reused. Statement attempt `rr-ksc-statement-1` exited 1 during name resolution and is unfinished; it is not counted as compiled. Earlier elaboration attempts were replaced by the successful sources listed in the receipts.

The generic level conservation and merged-slot bounds hold for every node function: changing node bytes does not change the read count. `verifier_reads_nodeC` proves a trace-length bound of 1111, which also bounds first reads. `budget_of_adv_nodeC` bounds the complete campaign log by `Q + k*1111`; `pre_budget_nodeC` bounds each recorded prefix by the same quantity. The only budget premise is a bound on adversary reads, universally in the oracle. There is no restriction on submissions or query contents.

The full statements of the d0 endpoints follow. All names below are in `AspisRR.RoundKSC2`.

`lean/refine/AspisRRKSC2Reads.lean:48`:

```lean
theorem verifier_reads_nodeC (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) :
    (eval H (HitMass.verifier D (decision separatedNode) input)).1.length ≤ 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:12`:

```lean
theorem original_length_nodeC (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (HitMass.original D (decision separatedNode) P)).1.length ≤
      (eval H P).1.length + 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:18`:

```lean
theorem camp_length_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      (eval H (camp D (decision separatedNode) A n L h)).1.length ≤
        advReads D (decision separatedNode) A H n L h + n * 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:34`:

```lean
theorem budget_of_adv_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    ∀ H : Bytes → State,
      (eval H (camp D (decision separatedNode) A k [] [])).1.length ≤ Q + k * 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:43`:

```lean
theorem pre_budget_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q i : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q)
    (hi : i < k) : ∀ H : Bytes → State,
      (eval H (pre D (decision separatedNode) A i [] [])).1.length ≤ Q + k * 1111
```

The supporting declarations are `level_conservation_node`, `level_node`, `levels_node` in `AspisRRKSC2Level.lean`, `inPlace_bound_node`, `tail_bound_node`, `merged_bound_node` in `AspisRRKSC2Budget.lean`, and `merged_node_budget`, `mergedAll_node_budget`, `decision_node_budget` in `AspisRRKSC2Reads.lean`. They have no additional hypotheses beyond the explicit positive-capacity, nonempty-live-list, and valid-kind premises in those statements. Each d0 theorem's axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

For d1 the old `campMass` uses the old recorded extractor. The authorised definition change introduces a separate nodeC campaign win mass using `RoundKS83.failureObservable` on `RoundKS79.wordsFromRun RoundKS23.node`. No equality to old `campMass` is claimed. The campaign bound is CONDITIONAL on the exact `SinglePassNodeC` target discharged by lane (c). Its body agrees with lane (c)'s fetched `AspisRRKSP2Statement.lean`.

Relative to the old `0.03 Q + 0.152 k + 0.1` model bound, the separate nodeC targeted-collision term `6 N^2/2^256` is additional. The later ask/honest form also needs an origin correspondence and honest-read route mass. Those are not discharged by the round 1 arbitrary-tag accounting theorem.

The item-29 emission is `6e52deafce8`, based on code `c88da9f6fbd`, with lexical call-graph check `c00a8de6d66`. The binary-node layout is `0x12 || left || 0xFF || right`. Measured public lengths are 1520 for transfer and 1524 for withdrawal. Fixtures and devnet deployment remain owed; this is not a pin of record. The call-graph observation is not a Lean proof. The real program and any bit figure are out of scope.

Focused evidence is in `RR-KSC-ROUND2-RECEIPTS.json`; dependency objects and the X20 environment are reused. Status: target not yet established.

## Conditional campaign result

`camp_pointwise_nodeC` is pointwise for every oracle and every initial state `iv`; no restriction to the selected IV was necessary. A whole-campaign length budget B gives event budget B+1111. Each single-pass event lifts by prefix monotonicity. `campaign_count_nodeC` then uses B = Q+k*1111 and N = Q+(k+1)*1111. The counting conclusion is exactly

`nodeCampaignWin D A k ≤ 6 N^2/2^256 + kappa(N) + Q*capMax + k*verifierCharge40 + k/2^126`.

The sole unproved protocol hypothesis is `SinglePassNodeC`, whose full universally quantified body is in `AspisRRKSC2Statement.lean`; lane (c) discharges it. The campaign read bound is the explicit allowed query-count premise. Node separation is discharged through round 15's `nodeC_pass_weight` and round 16's `nodeC_hit_mass`, with no `NodeSep` hypothesis. `campaign_bound_nodeC` proves the bound `(0.03 Q + 0.152 k + 0.1)/2^100` for Q,k ≤ 2^100. `campaign_D4_nodeC` proves `nodeCampaignWin D A k ≤ (Q+k)/2^100` for every Q and k≥1, using the probability ceiling outside the small-budget regime. The count t remains Q+k. These are CONDITIONAL model figures, not the contract figure.

The nodeC campaign observable uses one common extractor coin vector and the union of `nodeFails` over the actual campaign run list. Its per-run mean is `RoundKS83.failureObservable` on `wordsFromRun RoundKS23.node`. This is the authorised change from the old recorded extractor; `nodeFailure_canon` proves erasure-preserving canonicalisation does not change it. It is not identified with the old `campMass`.

The additional targeted-collision term is exactly another `kappa(N) = 6 N^2/2^256`. Thus the two event bounds sum to `12 N^2/2^256`. The read coefficient and verifier coefficient are unchanged. The extractor-bank term is k/2^126. The round 9 scan add-on k/2^454 is absent from this failure observable and no scan-cost claim is made. The 0.1 constant and the displayed coefficients still cover the new counting expression; the symbolic arithmetic proof doubles the collision contribution before allocating that margin.

All entries below are in units of 2^-100. The ask term uses the exact closed form for capMax; the verifier column uses the proved upper bound 0.15068 k. Both collision columns are the individual exact term 6 N^2/2^156, rounded for display. Total is the resulting upper estimate, not an equality for the probability.

| k | Q | nodeC target collision | combined collision | Q capMax | verifier ≤ | bank abort | total ≤ | old displayed bound | Q+k |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 3.24309773e-40 | 3.24309773e-40 | 0 | 0.15068 | 1.49011612e-08 | 0.150680015 | 0.252 | 1 |
| 1 | 1099511627776 | 7.94093391e-23 | 7.94093391e-23 | 3.1136773e+10 | 0.15068 | 1.49011612e-08 | 3.1136773e+10 | 3.29853488e+10 | 1099511627777 |
| 1048576 | 0 | 8.91457616e-29 | 8.91457616e-29 | 0 | 157999.432 | 0.015625 | 157999.447 | 159383.652 | 1048576 |
| 1048576 | 1099511627776 | 7.95777016e-23 | 7.95777016e-23 | 3.1136773e+10 | 157999.432 | 0.015625 | 3.1136931e+10 | 3.29855082e+10 | 1099512676352 |

At the largest tabulated budget the new individual collision contribution is about 7.96e-23 units of 2^-100; it is charged separately, however small. The numeric table is a calculation from proved rational bounds; the general coefficient and D4 inequalities are Lean theorems.

The recovered failed Statement attempt was repaired by opening the classifier namespace. Words and Pointwise elaboration failures were corrected before their successful focused attempts. A D4 attempt requested an unavailable round 9 object; the final source instead uses the already imported generic numeric bound and does not rebuild that dependency. Only exit-0 entries for the exact final source count as compiled. The landing check exits 0.

## Ask/honest split

`OriginProgram` has distinct `ask` and `honest` read constructors. `eraseOrigin` maps both to the same oracle read, and `recordOrigin` records their Boolean origins without extra reads. `erase_markOrigin` proves every arbitrary oracle program can be embedded, and `erase_bindOrigin` preserves composition. Thus this interface does not restrict query bytes, query schedules, or submitted inputs. It needs no proposition asserting an arbitrary tag list matches the trace.

`campOrigins_projection` proves the recorded campaign has exactly the log and run list of `camp D (decision separatedNode) (eraseAdv A)`. `segmentAsks` counts only the recorded ask constructors. `segmentRoute` sums the exact decoded first-read weights at honest constructors in the adversary's segments, updating the table after every read and verifier segment. The verifier contribution is kept separately and bounded by round 15's proved nodeC pass weight. The round 1 `split_weight` theorem feeds `campOrigins_weight` directly.

`nodeC_hit_mass_split` is unconditional apart from its allowed ask-count budget: hit mass is at most `Z*capMax + k*verifierCharge40 + routeMass D A k`. This is stronger than the requested hit-mass interface with an additional collision term. `campaign_split_nodeC` adds both collision masses at N = Q+(k+1)*1111 and k/2^126. Here Q bounds all reads in the adversary's segments, including embedded honest-call reads; it occurs only in the collision terms. Z bounds only ask constructors. The only protocol hypothesis is `SinglePassNodeC`. The two other premises are total-read and ask-count budgets, not restrictions on submissions or query contents.

This completes the generic d4 split form. It does not certify the origins of RR-LEAN's actual `prodNK` execution: that lane must build the origin-marked execution with its ask and honest-call positions and prove the erasure correspondence, then bound the exact honest-read route mass. No numerical value for that route mass is assumed here. The d3 table applies to the all-adversary-read count Q; it is not a numerical bound in Z alone.

All final new theorems have axiom sets contained in `{propext, Classical.choice, Quot.sound}`. The origin erasure/recording helpers use strict subsets. Failed elaborations are retained only as failed receipts and establish no theorem. Each final source has its own focused successful receipt. No unchanged successful compile was repeated. No background lane job remains.

Stopped after the generic conditional campaign split. Next deliverable for composition: lane (c)'s proof of `SinglePassNodeC`, plus RR-LEAN's origin-marked execution and honest-route bound. The deployed-verifier refinement remains paused. The real program and any bit figure remain out of scope. The landing check exits 0. Status: target not yet established.

## Full statements

All declarations below are in namespace `AspisRR.RoundKSC2`. Definitions and theorem bodies in the named source files fix all notation.

`lean/refine/AspisRRKSC2Level.lean:14`:

```lean
theorem level_conservation_node (node : Node) (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes) :
    (eval H (AspisRR.RoundKS14.level node fuel live nodes)).1.length +
      weight (eval H (AspisRR.RoundKS14.level node fuel live nodes)).2 ≤ live.length + nodes.length / 32
```

`lean/refine/AspisRRKSC2Level.lean:83`:

```lean
theorem level_node (node : Node) (H : Bytes → State) (fuel : Nat) (live : Live) (nodes : Bytes) :
    (eval H (AspisRR.RoundKS14.level node fuel live nodes)).1.length +
      potential (eval H (AspisRR.RoundKS14.level node fuel live nodes)).2 ≤ max 1 (live.length + nodes.length / 32)
```

`lean/refine/AspisRRKSC2Level.lean:154`:

```lean
theorem levels_node (node : Node) (H : Bytes → State) (h : Nat) (live : Live) (nodes : Bytes) :
    (eval H (AspisRR.RoundKS14.levels node h live nodes)).1.length +
      potential (eval H (AspisRR.RoundKS14.levels node h live nodes)).2 ≤ max 1 (live.length + nodes.length / 32)
```

`lean/refine/AspisRRKSC2Budget.lean:14`:

```lean
theorem inPlace_bound_node (node : Node) (n : Nat) (H : Bytes → State) (root : State) (live : Live) (nodes : Bytes)
    (nonempty : live ≠ []) :
    (eval H (inPlace node n root live nodes)).1.length + 1 ≤ live.length + nodes.length / 32
```

`lean/refine/AspisRRKSC2Budget.lean:26`:

```lean
theorem tail_bound_node (node : Node) (n cap start : Nat) (H : Bytes → State) (p : Parsed) (kind : Nat)
    (live : Live) (cap_pos : 0 < cap) :
    (eval H (tail node n cap start p kind live)).1.length + 1 ≤ live.length + cap
```

`lean/refine/AspisRRKSC2Budget.lean:48`:

```lean
theorem merged_bound_node (node : Node) (n cap start : Nat) (ps : List Nat) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (cap_pos : 0 < cap) :
    (eval H (bind (hashLeaves p q kind ps []) (fun out => match out with | none => .done false | some live => tail node n cap start p kind live))).1.length + 1 ≤ 2*ps.length + cap
```

`lean/refine/AspisRRKSC2Reads.lean:14`:

```lean
theorem merged_node_budget (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (hk : kind < 3) :
    (eval H (merged node p q kind)).1.length + 1 ≤ 44 + mergedCapacity kind
```

`lean/refine/AspisRRKSC2Reads.lean:22`:

```lean
theorem mergedAll_node_budget (node : Node) (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) : (eval H (mergedAll node p q)).1.length ≤ 975
```

`lean/refine/AspisRRKSC2Reads.lean:35`:

```lean
theorem decision_node_budget (node : Node) (stored : Bytes) (H : Bytes → State)
    (tr : RawCutTranscriptRun.ErasedPrefix) (m : RawCutTranscriptRun.ErasedMessage) :
    (eval H (decision node stored tr m)).1.length ≤ 975
```

`lean/refine/AspisRRKSC2Reads.lean:48`:

```lean
theorem verifier_reads_nodeC (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) :
    (eval H (HitMass.verifier D (decision separatedNode) input)).1.length ≤ 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:12`:

```lean
theorem original_length_nodeC (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (HitMass.original D (decision separatedNode) P)).1.length ≤
      (eval H P).1.length + 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:18`:

```lean
theorem camp_length_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (H : Bytes → State) :
    ∀ (n : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)),
      (eval H (camp D (decision separatedNode) A n L h)).1.length ≤
        advReads D (decision separatedNode) A H n L h + n * 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:34`:

```lean
theorem budget_of_adv_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    ∀ H : Bytes → State,
      (eval H (camp D (decision separatedNode) A k [] [])).1.length ≤ Q + k * 1111
```

`lean/refine/AspisRRKSC2CampaignBudget.lean:43`:

```lean
theorem pre_budget_nodeC (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q i : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q)
    (hi : i < k) : ∀ H : Bytes → State,
      (eval H (pre D (decision separatedNode) A i [] [])).1.length ≤ Q + k * 1111
```

`lean/refine/AspisRRKSC2Statement.lean:17`:

```lean
def SinglePassNodeC : Prop
```

`lean/refine/AspisRRKSC2Words.lean:13`:

```lean
theorem frame_erased_congr (D : LiteralByteProtocol.Decoder)
    (a b : RawCutProverCompiler.RunView) (same : R16CanonExtractor.Same a b) (row : Nat) :
    RawCutWordsFromView.frameFromView D a row = RawCutWordsFromView.frameFromView D b row
```

`lean/refine/AspisRRKSC2Words.lean:26`:

```lean
theorem words_erased_congr (D : LiteralByteProtocol.Decoder)
    (a b : RawCutProverCompiler.RunView) (same : R16CanonExtractor.Same a b) :
    AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D a =
      AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D b
```

`lean/refine/AspisRRKSC2Words.lean:34`:

```lean
def nodeFailure (D : LiteralByteProtocol.Decoder) (r : RunView) : ℚ
```

`lean/refine/AspisRRKSC2Words.lean:38`:

```lean
theorem nodeFailure_canon (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    nodeFailure D (eval H (HitMass.original D d (canon P))) =
      nodeFailure D (eval H (HitMass.original D d P))
```

`lean/refine/AspisRRKSC2Observable.lean:14`:

```lean
def nodeFails (D : LiteralByteProtocol.Decoder) (r : RunView)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop
```

`lean/refine/AspisRRKSC2Observable.lean:20`:

```lean
def nodeCampMass (D : LiteralByteProtocol.Decoder) (runs : List RunView) : ℚ
```

`lean/refine/AspisRRKSC2Observable.lean:24`:

```lean
def nodeCampaignWin (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) : ℚ
```

`lean/refine/AspisRRKSC2Observable.lean:28`:

```lean
def nodeTerm (D : LiteralByteProtocol.Decoder) (i : Nat) (runs : List RunView) : ℚ
```

`lean/refine/AspisRRKSC2Observable.lean:33`:

```lean
theorem nodeCampMass_le_sum (D : LiteralByteProtocol.Decoder) (runs : List RunView) (k : Nat) (hk : runs.length = k) :
    nodeCampMass D runs ≤ ∑ i ∈ Finset.range k, nodeTerm D i runs
```

`lean/refine/AspisRRKSC2Observable.lean:78`:

```lean
theorem nodeCampMass_le_one (D : LiteralByteProtocol.Decoder) (runs : List RunView) :
    nodeCampMass D runs ≤ 1
```

`lean/refine/AspisRRKSC2Pointwise.lean:16`:

```lean
abbrev targetEvent (iv : State) (N : Nat) (tr : List (Bytes × State)) : Prop
```

`lean/refine/AspisRRKSC2Pointwise.lean:18`:

```lean
abbrev combinedEvent {O : Type} (iv : State) (N : Nat) (r : View Bytes State O) : Prop
```

`lean/refine/AspisRRKSC2Pointwise.lean:20`:

```lean
abbrev classifierEvent (tr : List (Bytes × State)) : Prop
```

`lean/refine/AspisRRKSC2Pointwise.lean:23`:

```lean
theorem single_nodeFailure (single : SinglePassNodeC) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) (iv : State) (N : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ N) :
    nodeFailure D (eval H (HitMass.original D (decision separatedNode) P)) ≤
      indicator (targetEvent iv N (eval H (HitMass.original D (decision separatedNode) P)).1) +
      indicator (combinedEvent iv N (eval H (HitMass.original D (decision separatedNode) P))) +
      indicator (classifierEvent (eval H (HitMass.original D (decision separatedNode) P)).1) +
      1/(2:ℚ)^126
```

`lean/refine/AspisRRKSC2Pointwise.lean:46`:

```lean
theorem camp_pointwise_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k B : Nat)
    (budget : ∀ H : Bytes → State, (eval H (camp D (decision separatedNode) A k [] [])).1.length ≤ B)
    (H : Bytes → State) (iv : State) :
    nodeCampMass D (eval H (camp D (decision separatedNode) A k [] [])).2 ≤
      indicator (targetEvent iv (B+1111) (eval H (camp D (decision separatedNode) A k [] [])).1) +
      indicator (combinedEvent iv (B+1111) (eval H (camp D (decision separatedNode) A k [] []))) +
      indicator (classifierEvent (eval H (camp D (decision separatedNode) A k [] [])).1) +
      (k : ℚ)/(2:ℚ)^126
```

`lean/refine/AspisRRKSC2Count.lean:14`:

```lean
def campaignRhsNodeC (Q k : Nat) : ℚ
```

`lean/refine/AspisRRKSC2Count.lean:19`:

```lean
theorem campaign_count_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ campaignRhsNodeC Q k
```

`lean/refine/AspisRRKSC2D4.lean:14`:

```lean
theorem campaignRhsNodeC_le (Q k : Nat) (hQ : Q ≤ 2^100)
    (hk : k ≤ 2^100) :
    campaignRhsNodeC Q k ≤ ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / 2^100
```

`lean/refine/AspisRRKSC2D4.lean:57`:

```lean
theorem campaign_bound_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100
```

`lean/refine/AspisRRKSC2D4.lean:65`:

```lean
theorem nodeCampaignWin_le_one (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) :
    nodeCampaignWin D A k ≤ 1
```

`lean/refine/AspisRRKSC2D4.lean:72`:

```lean
theorem campaign_D4_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100
```

`lean/refine/AspisRRKSC2Origins.lean:18`:

```lean
def eraseOrigin {O : Type} : OriginProgram O → Program Bytes State O
  | .done o => .done o
  | .ask a next => .ask a (fun v => eraseOrigin (next v))
  | .honest a next => .ask a (fun v => eraseOrigin (next v))

def markOrigin {O : Type} (ask : Bool) : Program Bytes State O → OriginProgram O
  | .done o => .done o
  | .ask a next => if ask then .ask a (fun v => markOrigin ask (next v))
      else .honest a (fun v => markOrigin ask (next v))

def bindOrigin {O R : Type} (p : OriginProgram O) (next : O → OriginProgram R) : OriginProgram R
```

`lean/refine/AspisRRKSC2Origins.lean:23`:

```lean
def markOrigin {O : Type} (ask : Bool) : Program Bytes State O → OriginProgram O
  | .done o => .done o
  | .ask a next => if ask then .ask a (fun v => markOrigin ask (next v))
      else .honest a (fun v => markOrigin ask (next v))

def bindOrigin {O R : Type} (p : OriginProgram O) (next : O → OriginProgram R) : OriginProgram R
```

`lean/refine/AspisRRKSC2Origins.lean:28`:

```lean
def bindOrigin {O R : Type} (p : OriginProgram O) (next : O → OriginProgram R) : OriginProgram R
```

`lean/refine/AspisRRKSC2Origins.lean:34`:

```lean
theorem erase_markOrigin {O : Type} (ask : Bool) (p : Program Bytes State O) :
    eraseOrigin (markOrigin ask p) = p
```

`lean/refine/AspisRRKSC2Origins.lean:42`:

```lean
theorem erase_bindOrigin {O R : Type} (p : OriginProgram O) (next : O → OriginProgram R) :
    eraseOrigin (bindOrigin p next) = bind (eraseOrigin p) (fun o => eraseOrigin (next o))
```

`lean/refine/AspisRRKSC2Origins.lean:49`:

```lean
def originEval {O : Type} (H : Bytes → State) : OriginProgram O → List Tagged × O
  | .done o => ([],o)
  | .ask a next => let rest
```

`lean/refine/AspisRRKSC2Origins.lean:55`:

```lean
def recordOrigin {O : Type} : OriginProgram O → Program Bytes State (O × List Tagged)
  | .done o => .done (o,[])
  | .ask a next => .ask a (fun v => bind (recordOrigin (next v))
      (fun rest => .done (rest.1,(true,(a,v))::rest.2)))
  | .honest a next => .ask a (fun v => bind (recordOrigin (next v))
      (fun rest => .done (rest.1,(false,(a,v))::rest.2)))

theorem eraseOrigin_eval {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    eval H (eraseOrigin p) = ((originEval H p).1.map Prod.snd,(originEval H p).2)
```

`lean/refine/AspisRRKSC2Origins.lean:62`:

```lean
theorem eraseOrigin_eval {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    eval H (eraseOrigin p) = ((originEval H p).1.map Prod.snd,(originEval H p).2)
```

`lean/refine/AspisRRKSC2Origins.lean:69`:

```lean
theorem recordOrigin_eval {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    eval H (recordOrigin p) =
      ((originEval H p).1.map Prod.snd,((originEval H p).2,(originEval H p).1))
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:15`:

```lean
abbrev OriginAdv
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:16`:

```lean
abbrev eraseAdv (A : OriginAdv) : Adv
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:17`:

```lean
abbrev Segments
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:19`:

```lean
def segmentAsks : Segments → Nat
  | [] => 0
  | (xs,_)::rest => askCount xs + segmentAsks rest

/-- Exact chronological first-read weight of the honest-origin adversary segments. -/
def segmentRoute : Table Bytes State → Segments → ℚ
  | _, [] => 0
  | T, (xs,vtr)::rest => routeWeight T xs +
      segmentRoute (applyTrace (applyTrace T (xs.map Prod.snd)) vtr) rest

/-- Recording separates the adversary's origin tags from each actual verifier segment. -/
def campOrigins (D : LiteralByteProtocol.Decoder) (A : OriginAdv) :
    Nat → List (Bytes × State) → List (Input × Bool) →
      Program Bytes State (List RunView × Segments)
  | 0, _, _ => .done ([],[])
  | n+1, L, h =>
      bind (recordOrigin (A L h)) fun rp =>
        bind (OracleProgramRecording.record (HitMass.verifier D (decision separatedNode) rp.1)) fun rv =>
          bind (campOrigins D A n (L ++ (rp.2.map Prod.snd ++ rv.1)) (h ++ [(rp.1,rv.2)])) fun rest =>
            .done ((L ++ (rp.2.map Prod.snd ++ rv.1),(rp.1,rv.2))::rest.1,
              (rp.2,rv.1)::rest.2)

theorem campOrigins_projection (D : LiteralByteProtocol.Decoder) (A : OriginAdv)
    (H : Bytes → State) : ∀ n L h,
    ((eval H (campOrigins D A n L h)).1,(eval H (campOrigins D A n L h)).2.1) =
      eval H (camp D (decision separatedNode) (eraseAdv A) n L h)
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:24`:

```lean
def segmentRoute : Table Bytes State → Segments → ℚ
  | _, [] => 0
  | T, (xs,vtr)::rest => routeWeight T xs +
      segmentRoute (applyTrace (applyTrace T (xs.map Prod.snd)) vtr) rest

/-- Recording separates the adversary's origin tags from each actual verifier segment. -/
def campOrigins (D : LiteralByteProtocol.Decoder) (A : OriginAdv) :
    Nat → List (Bytes × State) → List (Input × Bool) →
      Program Bytes State (List RunView × Segments)
  | 0, _, _ => .done ([],[])
  | n+1, L, h =>
      bind (recordOrigin (A L h)) fun rp =>
        bind (OracleProgramRecording.record (HitMass.verifier D (decision separatedNode) rp.1)) fun rv =>
          bind (campOrigins D A n (L ++ (rp.2.map Prod.snd ++ rv.1)) (h ++ [(rp.1,rv.2)])) fun rest =>
            .done ((L ++ (rp.2.map Prod.snd ++ rv.1),(rp.1,rv.2))::rest.1,
              (rp.2,rv.1)::rest.2)

theorem campOrigins_projection (D : LiteralByteProtocol.Decoder) (A : OriginAdv)
    (H : Bytes → State) : ∀ n L h,
    ((eval H (campOrigins D A n L h)).1,(eval H (campOrigins D A n L h)).2.1) =
      eval H (camp D (decision separatedNode) (eraseAdv A) n L h)
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:30`:

```lean
def campOrigins (D : LiteralByteProtocol.Decoder) (A : OriginAdv) :
    Nat → List (Bytes × State) → List (Input × Bool) →
      Program Bytes State (List RunView × Segments)
  | 0, _, _ => .done ([],[])
  | n+1, L, h =>
      bind (recordOrigin (A L h)) fun rp =>
        bind (OracleProgramRecording.record (HitMass.verifier D (decision separatedNode) rp.1)) fun rv =>
          bind (campOrigins D A n (L ++ (rp.2.map Prod.snd ++ rv.1)) (h ++ [(rp.1,rv.2)])) fun rest =>
            .done ((L ++ (rp.2.map Prod.snd ++ rv.1),(rp.1,rv.2))::rest.1,
              (rp.2,rv.1)::rest.2)

theorem campOrigins_projection (D : LiteralByteProtocol.Decoder) (A : OriginAdv)
    (H : Bytes → State) : ∀ n L h,
    ((eval H (campOrigins D A n L h)).1,(eval H (campOrigins D A n L h)).2.1) =
      eval H (camp D (decision separatedNode) (eraseAdv A) n L h)
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:41`:

```lean
theorem campOrigins_projection (D : LiteralByteProtocol.Decoder) (A : OriginAdv)
    (H : Bytes → State) : ∀ n L h,
    ((eval H (campOrigins D A n L h)).1,(eval H (campOrigins D A n L h)).2.1) =
      eval H (camp D (decision separatedNode) (eraseAdv A) n L h)
```

`lean/refine/AspisRRKSC2OriginCampaign.lean:60`:

```lean
theorem campOrigins_weight (D : LiteralByteProtocol.Decoder) (A : OriginAdv)
    (H : Bytes → State) : ∀ n L h (T : Table Bytes State),
    decoderFirstWeight AspisRows40.FinalStarts.decFinal charge40 T
      (eval H (campOrigins D A n L h)).1 ≤
        (segmentAsks (eval H (campOrigins D A n L h)).2.2 : ℚ)*capMax +
        (n:ℚ)*verifierCharge40 + segmentRoute T (eval H (campOrigins D A n L h)).2.2
```

`lean/refine/AspisRRKSC2Split.lean:15`:

```lean
def routeMass (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k : Nat) : ℚ
```

`lean/refine/AspisRRKSC2Split.lean:19`:

```lean
theorem nodeC_hit_mass_split (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Z : Nat)
    (askBudget : ∀ H : Bytes → State,
      segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    lazyMean (camp D (decision separatedNode) (eraseAdv A) k [] []) emptyTable
      (fun v => indicator (classifierEvent v.1)) ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMass D A k
```

`lean/refine/AspisRRKSC2Split.lean:65`:

```lean
theorem campaign_split_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State,
      advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State,
      segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMass D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126
```

The exact named hypothesis, aligned verbatim with lane (c), is:

```lean
def SinglePassNodeC : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat),
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q →
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) +
      indicator (hitsChain3 AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS) emptyTable run.1) +
      1/(2:ℚ)^126
```
