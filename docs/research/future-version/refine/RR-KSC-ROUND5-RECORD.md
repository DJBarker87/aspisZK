Previous format: this record is of the compile and replay before the switch to the item-29 node layout and verifier emission (future-version 06c7f8c01ba). The theorem's five statements are unchanged across the switch; the evidence at the current format is ROOT-SWITCH-20261125-RECORD.md and refine/fresh-clone-x22-20261126/.

No new event or undischarged protocol premise; capMax and verifierCharge40 are unchanged. Proved single_pass_final, campaign_D4_final, campaign_bound_final, campaign_count_final and campaign_split_final at NodeDec and iv0. Only the stated numerical/read-count premises remain; implementation refinement remains open.

# RR-KSC round 5: final campaign

Obligation: advances the D4 campaign theorem for the verifier decision at the item-29 node format. This is a model theorem, not a statement about the real program. No accepted honest run at this format is exhibited.

Read the round-3 and existing round-4 records first. Closed round 4 with the outstanding receipts and moved its unfinished erased-row attempt outside the Lean module set. Its middle-row work was superseded by the other lanes. Fetched origin and merged origin/aspis/rr-ksh-20261125 and origin/aspis/rr-ksp-20261125 with merge commits; origin/future-version was already included. The independent R1 theorem at 8c5ac132f5b is merged, while the final proof uses the full forty-row theorem from rr-ksh.

RoundKS23.node is the same node used by NodeDec, wordsFromRun and decision separatedNode. The shared decoder interface is used without any name, type or argument-order repair. There is no event change from the corrected round-3 interface.

## z1

AspisRRKSC5Final.lean:20, namespace AspisRR.RoundKSC5:

```lean
abbrev iv0 : State := SelectedTranscriptParams.params.iv

theorem single_pass_final : SinglePassDecAt NodeDec iv0 :=
  AspisRR.RoundKS117.single_pass_NodeDec iv0 AspisRR.RoundKSH6.decodes_rows_all_iv0
```

This discharges the sole protocol premise of the round-3 canonical campaign endpoints. It has no theorem hypothesis. All acceptance, read-budget and existing event-exclusion conditions in the row-decoding interface are handled by the imported decoding proof and the existing single-pass assembly, not added as top-level premises. The SinglePassDecAt proposition retains its universally quantified decoder, prover, oracle and per-run read budget.

## z2: final campaign endpoints

All declarations are in AspisRR.RoundKSC5 and lean/refine/AspisRRKSC5Final.lean. Line 24 proves campaign_D4_final for every decoder D, adaptive adversary A, k and Q. Its ONLY hypotheses are 1 ≤ k and the total adversary-origin read budget for every oracle H. There is no SinglePassDecAt, decoding, format, recovery, tag, node-separation or word-alignment premise. Round 3's canonical endpoint supplies the previously proved NodeSep and accounting results; single_pass_final now discharges its remaining protocol premise. No predicate restricts the content of a submission or query.

Line 30 proves campaign_bound_final with Q,k ≤ 2^100 and the read budget; line 39 proves the five-term campaign_count_final with only the read budget; line 49 proves campaign_split_final with the total-read and ask-count budgets. The count remains t = Q+k. No range condition is required for campaign_D4_final beyond k ≥ 1: the inherited proof uses the probability ceiling when Q+k ≥ 2^100.

For the split form, Z counts only ask constructors in the origin-marked program. Honest-call reads enter routeMassDec NodeDec D A k at their exact chronological weights. Q bounds all reads in the adversary segments and enters the collision envelope; it does not multiply capMax in this split theorem. The existing unconditional hit-mass theorem nodeC_hit_mass_splitDec (AspisRRKSC3Split.lean:19) gives Z*capMax + k*verifierCharge40 + routeMassDec before adding collision and bank-abort terms. No numerical bound on route mass is assumed or claimed. Connecting RR-LEAN's concrete execution to this origin-marked program remains an implementation obligation.

The former three decoding-range hypotheses in campaign_final_of_ranges (AspisRRKSC4Join.lean:39) have all been removed from the final D4 theorem by the imported forty-row decoding proof. The quantifiers, campaign observable, read budget and conclusion are unchanged from the corrected NodeDec interface. The coefficient formula is now proved in this model without an undischarged decoding premise; it is still not a real-program contract figure.

## Validation and scope

RR-KSC-ROUND5-RECEIPTS.json records focused compile evidence in this lane's overlay, with the unchanged 8 GiB cap and zero swap. Cached dependency objects are reused by reference. No unchanged successful compile or full manifest replay is repeated. Every new top theorem has a #print axioms query. The 26 focused compiles comprise 24 imported modules and two source versions of AspisRRKSC5Final; all exit 0. Total recorded compile wall time is 53.49 seconds; maximum peak RSS is 4,437,332 KiB; swap is zero. MemoryHigh is 6 GiB, MemoryMax 8 GiB and MemorySwapMax 0 throughout. The final source compiled in rr-ksc-r5-campaign-20261125-1, exit 0, wall 0:01.95, peak RSS 4,432,680 KiB, swap 0. All five final audits report exactly [propext, Classical.choice, Quot.sound]. No external axiom or contract hypothesis is used. The earlier single-pass checkpoint was committed and pushed as d94167de881 before the campaign specialisations. Attempt rr-ksc-r5-single-20261125-1 compiled AspisRRKSC5Final with exit 0, wall 0:01.90, peak RSS 4,427,572 KiB and swap 0. Its audit is `'AspisRR.RoundKSC5.single_pass_final' depends on axioms: [propext, Classical.choice, Quot.sound]`.

RR-KSC-ROUND5-IMPORTS.tsv lists every source module under lean/refine in the transitive import closure of AspisRRKSC5Final, including the root, with its source branch and SHA256. Branch labels identify the originating lane when the exact source is present there, otherwise the baseline or merged source branch containing it. The TSV contains 1,701 modules and has SHA256 810f20a32ec13add7e9171f1316ca4e8d21e84b15ca139f4d44755516f6b3ba4. This is the source inventory for the lead's merged rebuild; focused compilation against caches is not that rebuild.

The model is associated with item-29 source c88da9f6fbd, emission 6e52deafce8 and lexical call-graph evidence c00a8de6d66, inspected with git show. Its binary node input is 0x12 || left || 0xFF || right, 66 bytes. Measured P is 1520 for transfer and 1524 for withdrawal. The lexical check is not a Lean proof; this emission is not a pin of record. Fixtures, devnet deployment and the deployed-verifier refinement remain outside this result. The real program and any bit figure are out of scope.

## Full final statements

The following are the exact source statements with their direct proof applications. All are model theorems. The namespace opens are those in AspisRRKSC5Final.lean:8–15.

AspisRRKSC5Final.lean:17

```lean
abbrev iv0 : State := SelectedTranscriptParams.params.iv

/-- The corrected classifier's single-pass statement, without a decoding premise. -/
theorem single_pass_final : SinglePassDecAt NodeDec iv0 :=
  AspisRR.RoundKS117.single_pass_NodeDec iv0 AspisRR.RoundKSH6.decodes_rows_all_iv0
```

AspisRRKSC5Final.lean:24

```lean
theorem campaign_D4_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 :=
  campaign_D4NodeDec AspisRR.RoundKS23.node single_pass_final D A k Q hk1 hadv
```

AspisRRKSC5Final.lean:30

```lean
theorem campaign_bound_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100 :=
  campaign_boundNodeDec AspisRR.RoundKS23.node single_pass_final D A k Q hQ hk hadv
```

AspisRRKSC5Final.lean:39

```lean
theorem campaign_count_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
      BinCombinedMerkleCollision.kappa (Q+(k+1)*1111) +
      (Q:ℚ)*capMax + (k:ℚ)*verifierCharge40 + (k:ℚ)/(2:ℚ)^126 :=
  campaign_countNodeDec AspisRR.RoundKS23.node single_pass_final D A k Q hadv
```

AspisRRKSC5Final.lean:49

```lean
theorem campaign_split_final
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State, advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State, segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec NodeDec D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126 :=
  campaign_splitNodeDec AspisRR.RoundKS23.node single_pass_final D A k Q Z readBudget askBudget
```

## z3: definitions of the campaign statement

Quotes below are from lean/refine, with their original namespaces and source opens. These fix the observable, adaptivity, read count, experiment and node decision used by the full z2 statement. The campaign uses one shared oracle and one extractor-coin vector across all submissions.

AspisRRKSC2Observable.lean:14

```lean
def nodeFails (D : LiteralByteProtocol.Decoder) (r : RunView)
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  (view r).2.2 = true ∧ AspisRR.RoundKS83.extractWords (view r).2.1.1
    (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view r)) coins = none
```

AspisRRKSC2Observable.lean:20

```lean
def nodeCampMass (D : LiteralByteProtocol.Decoder) (runs : List RunView) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
    indicator (∃ r ∈ runs, nodeFails D r coins))
```

AspisRRKSC2Observable.lean:24

```lean
def nodeCampaignWin (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) : ℚ :=
  lazyMean (camp D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A k [] [])
    emptyTable (fun v => nodeCampMass D v.2)
```

AspisRRKS2Campaign.lean:41

```lean
abbrev Adv := List (Bytes × State) → List (Input × Bool) → Prover
```

AspisRRKS4Origin.lean:40

```lean
def advReads (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (H : Bytes → State) :
    Nat → List (Bytes × State) → List (Input × Bool) → Nat
  | 0, _, _ => 0
  | n+1, L, h =>
      (eval H (A L h)).1.length +
        advReads D d A H n (L ++ (eval H (HitMass.original D d (A L h))).1)
          (h ++ [(eval H (HitMass.original D d (A L h))).2])

```

AspisRRKS2Campaign.lean:54

```lean
def camp (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) :
    Nat → List (Bytes × State) → List (Input × Bool) → Program Bytes State (List RunView)
  | 0, _, _ => .done []
  | n+1, L, h =>
      bind (OracleProgramRecording.record (HitMass.original D d (A L h))) fun r =>
        bind (camp D d A n (L ++ r.1) (h ++ [r.2])) fun rest =>
          .done ((L ++ r.1, r.2) :: rest)
```

AspisRRKS14Decision.lean:68

```lean
def decision (node : Node) : OraclePortStoredExperimentC4.Decision := fun stored tr _ =>
  if OraclePortAdmission.Guard (take33 tr) ∧ tr.rounds.length = 40 then
    match parseReachedS stored tr, queries (take33 tr) with
    | some p, some q =>
        bind (mergedAll node p q) fun ok => .done (ok && arithmeticSR33 p q tr)
    | _, _ => .done false
  else .done false

```

AspisRRKS14Decision.lean:88

```lean
def separatedNode : Node := fun c => AspisRR.RoundKS9.nodeC 0xFF (c 0) (c 1)
```

AspisRRKS23Auth.lean:16

```lean
def node (c : Fin 2 → State) : Bytes := nodeC 0xFF (c 0) (c 1)
```

For z1, the corrected decoder and exact single-pass interface are also quoted; neither the legacy decoder nor a final-branch-only parameterisation is used.

AspisRRKSW4Statement.lean:16

```lean
def decR1 (node : BinMerkle32Path.Children → Bytes) :=
  RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select (AspisRR.RoundKS95.choose node)

def NodeDecOf (node : BinMerkle32Path.Children → Bytes) : AspisRows40.Starts.BDec := fun a T =>
  match decR1 node a T with
  | some r => some r
  | none => match AspisRows40.Starts.finalRow a with
            | some n => AspisRR.RoundKS95.fin node n a T
            | none => none

def NodeDec := NodeDecOf AspisRR.RoundKS23.node
```

AspisRRKSW4Statement.lean:45

```lean
def SinglePassDecAt (dec : AspisRows40.Starts.BDec) (iv : State) : Prop :=
  ∀ (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat),
    firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q →
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) +
      indicator (hitsChain3 dec (classifier40 AspisOneTx.decodePairS) emptyTable run.1) +
      1/(2:ℚ)^126
```

The split form's route-mass definition is included to expose its accounting term.

AspisRRKSC3Route.lean:15

```lean
def routeWeightDec (dec : AspisRows40.Starts.BDec) : Table Bytes State → List Tagged → ℚ
  | _, [] => 0
  | T, (ask, (a, v)) :: xs =>
    (if ask = false ∧ (T a = none ∧ dec a T ≠ none) then charge40 a T else 0) +
      routeWeightDec dec (put T a v) xs

def segmentRouteDec (dec : AspisRows40.Starts.BDec) : Table Bytes State → Segments → ℚ
  | _, [] => 0
  | T, (xs,vtr)::rest => routeWeightDec dec T xs +
      segmentRouteDec dec (applyTrace (applyTrace T (xs.map Prod.snd)) vtr) rest

def routeMassDec (dec : AspisRows40.Starts.BDec) (D : LiteralByteProtocol.Decoder)
    (A : OriginAdv) (k : Nat) : ℚ :=
  lazyMean (campOrigins D A k [] []) emptyTable (fun v => segmentRouteDec dec emptyTable v.2.2)
```

## Size table

The round-3 size table is reused unchanged. All entries are in units of 2^-100. N = Q+(k+1)*1111. Each collision column is 6*N^2/2^156. The ask column uses the exact closed form of capMax; the verifier column uses its proved upper bound 0.15068*k. Displayed totals are rounded upper estimates obtained from those rational bounds, not equalities for the probability. The split form retains its additional exact route-mass term; this table is the all-adversary-read Q form.

| k | Q | nodeC target collision | combined collision | Q capMax | verifier <= | bank abort | total <= | old displayed bound | Q+k |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 3.24309773e-40 | 3.24309773e-40 | 0 | 0.15068 | 1.49011612e-08 | 0.150680015 | 0.252 | 1 |
| 1 | 1099511627776 | 7.94093391e-23 | 7.94093391e-23 | 3.1136773e+10 | 0.15068 | 1.49011612e-08 | 3.1136773e+10 | 3.29853488e+10 | 1099511627777 |
| 1048576 | 0 | 8.91457616e-29 | 8.91457616e-29 | 0 | 157999.432 | 0.015625 | 157999.447 | 159383.652 | 1048576 |
| 1048576 | 1099511627776 | 7.95777016e-23 | 7.95777016e-23 | 3.1136773e+10 | 157999.432 | 0.015625 | 3.1136931e+10 | 3.29855082e+10 | 1099512676352 |

Term-by-term comparison with the old displayed 0.03 Q + 0.152 k + 0.1:

- The read coefficient is unchanged. The exact Q*capMax term is below the displayed 0.03 Q allowance.
- The verifier coefficient is unchanged. The table's 0.15068 k upper estimate is below the displayed 0.152 k allowance.
- The exact count has two separate collision masses, each 6*N^2/2^256, instead of the old single combined-collision mass. This inherited round-2 accounting difference fits within the unchanged displayed coefficient bound.
- Bank abort is k/2^126, or k/2^26 in these units. The old k/2^454 query-scan add-on is absent from this failure observable. The displayed additive allowance remains 0.1; it is not an additional term of campaign_count_final.
- The split form replaces Q*capMax with Z*capMax plus exact routeMassDec. No numerical route estimate is asserted. This was already present in round 3.

There is no new numerical term or coefficient change in round 5. The only change is discharge of the corrected single-pass premise.

## z4 and stopping point

This is a model theorem for the verifier decision at the item-29 node format; it is not a statement about the real program. No accepted honest run at this format is exhibited. The remaining release obligations include a coherent merged rebuild, implementation-to-model refinement and the frozen artifact/fixture/deployment evidence. No claim about a bit figure is made.

Stopped after z1–z4: all requested final model theorems, the full statement and definitions, the transitive refinement-source TSV, and the unchanged size table. No background job remains. The next deliverable belongs to the implementation/refinement and merged-rebuild work, outside this round. The landing check exits 0. Status: target not yet established.
