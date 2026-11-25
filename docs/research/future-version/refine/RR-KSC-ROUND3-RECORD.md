Proved e1–e4 for the decoder-parametric classifier event; SinglePassDecAt at the selected IV remains unproved here. No added event, capMax change or verifierCharge40 change. The old legacy classifier is replaced by hitsChain3 for the supplied decoder, as instructed. This advances the D4 campaign theorem obligation and remains a CONDITIONAL model result, not a contract figure.

# RR-KSC round 3: chooser-parametric campaign

The round-2 record was read before work began. Git status was clean, no round-3 record or unfinished source was present, and the superseded launch's merge was retained. Round 2 is unchanged. origin/future-version was already included. The corrected KSW4 interface became available during dependency inspection, was fetched and merged, and its imported statement modules were compiled into this lane's own overlay. The shared definitions are used without a name, type or argument-order repair.

## Results and exact scope

All new declarations are in AspisRR.RoundKSC3. Shared NodeDecOf, NodeDec and SinglePassDecAt are in AspisRR.RoundKSW4.

- e1: AspisRRKSC3Domain proves that both decoder branches have the same success/rejection domain for every RawLiteralDecoderDensity.WordChoice. The chooser can depend on address, incoming table, erased prefix and erased message, but not the current challenge. No property of word recovery or node grammar is assumed. Weight_domain uses only SameDomain: for every a,T, dec a T = none iff decFinal a T = none. AspisRRKSC3Pass proves nodeC_pass_weightDec for any decoder with this property and pass_weightDec for every chooser, at decision separatedNode. The charge is exactly verifierCharge40. Round 15's separated_nodeC is reused through its proved pass theorem, never assumed.
- e2: AspisRRKSC3Density proves the final-branch density for every chooser, combining it with the existing arbitrary-chooser R1 density. Decoder_le_charge40Dec bounds the actual restored classifier, rather than identifying its event with the old event. AspisRRKSC3Hit proves nodeC_expectedDec and nodeC_hit_massDec. Hit mass is at most Q*capMax + k*verifierCharge40. The per-read cap is unchanged: charge40 depends on the public selector and row, and charge40_le_capMax has no chooser argument. Camp_hit_mass_expectDec is also generic in the decision and its expected pass budget P; this supporting statement uses an explicit expected-pass hypothesis, discharged by nodeC_expectedDec for separatedNode.
- e3: AspisRRKSC3Pointwise proves single_nodeFailureDec and camp_pointwiseDec for an arbitrary decoder dec and one fixed iv, conditional only on SinglePassDecAt dec iv and the indicated read budget. AspisRRKSC3Count, D4 and Split prove campaign_countDec, campaign_boundDec, campaign_D4Dec and campaign_splitDec. They require SinglePassDecAt only at SelectedTranscriptParams.params.iv, not at every IV. The count remains t = Q+k. D4 holds for every Q and k>=1; the displayed coefficients use Q,k<=2^100, with the probability ceiling outside that regime. The campaign win observable is exactly round 2's nodeCampaignWin and uses wordsFromRun RoundKS23.node.
- The split hit-mass theorem nodeC_hit_mass_splitDec is unconditional apart from its ask-count budget. It bounds hit mass by Z*capMax + k*verifierCharge40 + routeMassDec. Z counts only ask constructors. RouteMassDec sums exact chronological weights at honest constructors, updating tables across both adversary and verifier segments. AspisRRKSC3Route proves it is exactly round 2's route mass for these decoders, using equality of success domains. Q bounds all adversary-segment reads only for the collision terms in campaign_splitDec. No numerical bound on honest route mass is assumed.
- AspisRRKSC3Node identifies NodeDecOf node with decoderOf (RoundKS95.choose node), for EVERY node function, and proves NodeDecOf_old. It supplies named pass-weight, expected-weight, hit-mass, count, displayed-bound, D4 and split instances. NodeDec is the RoundKS23.node instance, the same function used by wordsFromRun and decision separatedNode. The decoder chooser node is arbitrary throughout the generic results; the verifier decision remains separatedNode.

The pointwise theorem needs neither a success-domain nor a density hypothesis; these enter only the unconditional weight/hit-mass arguments and are derived for every chooser. The canonical NodeDecOf instances have no structural decoder premise. All budget premises bound read counts; no proposition restricts submitted data, query bytes, or adaptive schedules.

## Retained hypotheses and remaining composition

SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv is the only unproved protocol premise of the canonical campaign endpoints. It is the corrected, universally decoder/prover/oracle-quantified single-pass target of the soundness/decoding lanes, specialised to the selected IV. This lane does not assume DecodesRowsDecAt, Format, a payload tag, RecoveryAt31, or a word-alignment equation. The unconditional recovery_at31 result is available for the lanes discharging decoding; it is not required by this campaign composition.

The other hypotheses are the explicitly allowed total adversary-read budget, the ask-constructor budget in the split form, the numerical range for the displayed coefficient theorem, and k>=1 for D4. Generic helper statements additionally expose exactly their domain, sampler-density or expected-pass premises; each is proved or discharged in the canonical endpoints. Their full statements follow below.

Stopped after the complete generic conditional campaign and canonical NodeDecOf specialisation. Remaining: discharge the corrected single-pass premise at NodeDec; connect RR-LEAN's concrete execution to the origin-marked program and bound its honest route mass. The real program and any bit figure are out of scope. The deployed-verifier refinement remains paused.

The model is associated with item-29 source c88da9f6fbd, emission 6e52deafce8 and lexical call-graph evidence c00a8de6d66. The node layout is 0x12 || left || 0xFF || right. Measured P is 1520 for transfer and 1524 for withdrawal. The lexical evidence is not a Lean proof, and this emission is not a pin of record; fixtures and devnet deployment remain outstanding.

## e4: size table

No size-table entry changed from round 2. All entries are in units of 2^-100. N = Q+(k+1)*1111. Each collision column is 6*N^2/2^156. The ask column uses the exact closed form of capMax; the verifier column uses its proved 0.15068*k upper bound. Rounded displayed totals are upper estimates from those rational bounds, not equalities for the probability. The split statement adds the exact routeMassDec term; the table is the all-adversary-read Q form, not a numerical estimate in Z alone.

| k | Q | nodeC target collision | combined collision | Q capMax | verifier <= | bank abort | total <= | old displayed bound | Q+k |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 3.24309773e-40 | 3.24309773e-40 | 0 | 0.15068 | 1.49011612e-08 | 0.150680015 | 0.252 | 1 |
| 1 | 1099511627776 | 7.94093391e-23 | 7.94093391e-23 | 3.1136773e+10 | 0.15068 | 1.49011612e-08 | 3.1136773e+10 | 3.29853488e+10 | 1099511627777 |
| 1048576 | 0 | 8.91457616e-29 | 8.91457616e-29 | 0 | 157999.432 | 0.015625 | 157999.447 | 159383.652 | 1048576 |
| 1048576 | 1099511627776 | 7.95777016e-23 | 7.95777016e-23 | 3.1136773e+10 | 157999.432 | 0.015625 | 3.1136931e+10 | 3.29855082e+10 | 1099512676352 |

Relative to the old displayed 0.03 Q + 0.152 k + 0.1, the read and submission coefficients and the additive margin are unchanged. As in round 2, the exact nodeC expression has TWO separate collision masses (12*N^2/2^256 in total), rather than the old single combined collision mass. The bank-abort term is k/2^126; the old scan add-on k/2^454 is absent from this failure observable. These are inherited round-2 differences, not new round-3 terms. The route-mass form is conditional on its explicit origin program and has no numerical route estimate. This is a CONDITIONAL figure until the corrected single-pass theorem is discharged, not the contract figure.

## Validation

RR-KSC-ROUND3-RECEIPTS.json records each focused compile attempt, target, exact source hash and revision, attempt name, exit, wall time, peak RSS, swap, cgroup cap, axiom output, path-list hash and ordered relative LEAN_PATH. The committed X20 path-list hash is f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2. Cached dependencies and unchanged round-2 compiles were reused; no unchanged successful compile was repeated. All final sources have an exit-0 focused compile. All new theorem axiom sets are contained in {propext, Classical.choice, Quot.sound}. No new axiom, sorry, or reduction oracle is used.

The initial launcher attempt did not find the Lean executable; the toolchain path was then supplied explicitly. Domain elaboration was repaired by exposing negation to the domain equivalence. Final-density drafts needed the X20 identifier spelling, explicit erased-prefix pair types and a case split on the restored read option. Hit-mass name resolution was qualified to the parameterised round-16 lemmas. Route and canonical-instance drafts needed their table and expected-weight namespaces resolved. Failed receipts establish no theorem; the successful replacement source hashes are the release evidence. Each compile kept the 8 GiB cap and zero swap. No background lane job remains. The landing check exits 0.

## Full new theorem statements

Every theorem below is a model theorem or a generic model accounting helper, not an emitted-program refinement. Names and definitions are resolved by the imports and namespace openings in the named source files. The source definitions of decoderOf, SameDomain, classifierEventDec and routeMassDec fix the event and weights; shared SinglePassDecAt is imported verbatim from AspisRRKSW4Statement.lean.

### lean/refine/AspisRRKSC3Count.lean

AspisRRKSC3Count.lean:17

```lean
theorem campaign_countDec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ campaignRhsNodeC Q k
```

### lean/refine/AspisRRKSC3D4.lean

AspisRRKSC3D4.lean:15

```lean
theorem campaign_boundDec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100
```

AspisRRKSC3D4.lean:25

```lean
theorem campaign_D4Dec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100
```

### lean/refine/AspisRRKSC3Density.lean

AspisRRKSC3Density.lean:20

```lean
theorem fin_boundDec (choose : RawLiteralDecoderDensity.WordChoice) (n : Nat) (hlo : 33 ≤ n) (a : Bytes) (T : Table Bytes State)
    (own : BS Bytes State (List State)) (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (hd : finOf choose n a T = some (own, pend, g))
    (obs : RawLiteralDecoderDensity.LiteralOutput → ℚ) (B : ℚ)
    (hfixed : ∀ (pub : UnifiedSampler.Public L) (c : Addr L), c.toBytes = a →
      ∀ ctx, Context.parse p pub.pubBytes pub.tag n c (RawBoundedTrace.table L T) = some ctx →
      ∀ ans, ans.length = (Final.missing p (RawBoundedTrace.table L T) ctx).length →
        independentMean
          (UnifiedSampler.samp p hD n (Final.prefixOf p pub (RawBoundedTrace.table L T) ctx ans)
            (.payload ctx.message)).toProgram
          (fun w => obs (RawLiteralDecoderDensity.restore (choose a T)
            (Final.prefixOf p pub (RawBoundedTrace.table L T) ctx ans, .payload ctx.message, w.2)))
          ≤ B) :
    blaw g obs own pend ≤ B
```

AspisRRKSC3Density.lean:66

```lean
theorem fin_leDec (choose : RawLiteralDecoderDensity.WordChoice) (decodePair : Codec) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (a : Bytes) (T : Table Bytes State)
    (own : BS Bytes State (List State)) (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (hd : finOf choose n a T = some (own, pend, g)) :
    blaw g (fun out => indicator (classifier40 decodePair out.1 out.2.1 T out.2.2))
      own pend ≤ finalCap n
```

AspisRRKSC3Density.lean:140

```lean
theorem decoder_le_charge40Dec (choose : RawLiteralDecoderDensity.WordChoice)
    (decodePair : Codec) (a : Bytes) (T : Table Bytes State) own pend g
    (hd : decoderOf choose a T = some (own, pend, g)) :
    blaw g (fun out => indicator (classifier40 decodePair out.1 out.2.1 T out.2.2))
      own pend ≤ charge40 a T
```

### lean/refine/AspisRRKSC3Domain.lean

AspisRRKSC3Domain.lean:32

```lean
theorem r1_none (choose : RawLiteralDecoderDensity.WordChoice) (a : Bytes) (T : Table Bytes State) :
    RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select choose a T = none ↔
      RecordedBinaryExperimentBin.dec a T = none
```

AspisRRKSC3Domain.lean:40

```lean
theorem fin_none (choose : RawLiteralDecoderDensity.WordChoice) (n : Nat)
    (a : Bytes) (T : Table Bytes State) :
    finOf choose n a T = none ↔ AspisRows40.FinalByte.fin n a T = none
```

AspisRRKSC3Domain.lean:45

```lean
theorem decoder_domain (choose : RawLiteralDecoderDensity.WordChoice) : SameDomain (decoderOf choose)
```

AspisRRKSC3Domain.lean:64

```lean
theorem decoder_old : decoderOf LiteralTableWordChoiceBin.choose = AspisRows40.FinalStarts.decFinal
```

AspisRRKSC3Domain.lean:66

```lean
theorem weight_domain (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (wt : Bytes → Table Bytes State → ℚ) (T : Table Bytes State) (tr : List (Bytes × State)) :
    decoderFirstWeight dec wt T tr =
      decoderFirstWeight AspisRows40.FinalStarts.decFinal wt T tr
```

### lean/refine/AspisRRKSC3Hit.lean

AspisRRKSC3Hit.lean:19

```lean
theorem nodeC_expectedDec (choose : RawLiteralDecoderDensity.WordChoice)
    (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State) :
    expW (decoderOf choose) AspisCharge40.charge40
      (HitMass.verifier D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) input) T ≤
      verifierCharge40
```

AspisRRKSC3Hit.lean:32

```lean
theorem camp_hit_mass_expectDec (choose : RawLiteralDecoderDensity.WordChoice) (d : Decision) (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (P : ℚ)
    (hP : ∀ (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State),
      expW (decoderOf choose) AspisCharge40.charge40
        (AspisR33.HitMass.verifier D d input) T ≤ P)
    (hadv : ∀ H : Bytes → State, advReads D d A H k [] [] ≤ Q) :
    lazyMean (camp D d A k [] []) emptyTable
      (fun v => indicator (hitsChain3 (decoderOf choose)
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * P
```

AspisRRKSC3Hit.lean:104

```lean
theorem nodeC_hit_massDec (choose : RawLiteralDecoderDensity.WordChoice) (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A H k [] [] ≤ Q) :
    lazyMean (camp D (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode) A k [] []) emptyTable
      (fun v => indicator (hitsChain3 (decoderOf choose)
        (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q : ℚ) * capMax + (k : ℚ) * AspisRowStarts40.verifierCharge40
```

### lean/refine/AspisRRKSC3Node.lean

AspisRRKSC3Node.lean:18

```lean
theorem NodeDecOf_eq (node : BinMerkle32Path.Children → Bytes) :
    NodeDecOf node = decoderOf (AspisRR.RoundKS95.choose node)
```

AspisRRKSC3Node.lean:21

```lean
theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput = AspisRows40.FinalStarts.decFinal
```

AspisRRKSC3Node.lean:29

```lean
theorem NodeDecOf_pass_weightDec (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight (NodeDecOf node) charge40 T
      (eval H (HitMass.verifier D (decision separatedNode) input)).1 ≤ verifierCharge40
```

AspisRRKSC3Node.lean:35

```lean
theorem NodeDecOf_expectedDec (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State) :
    AspisRR.RoundKS7.expW (NodeDecOf node) charge40 (HitMass.verifier D (decision separatedNode) input) T ≤ verifierCharge40
```

AspisRRKSC3Node.lean:40

```lean
theorem NodeDecOf_hit_massDec (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    lazyMean (camp D (decision separatedNode) A k [] []) emptyTable
      (fun v => indicator (hitsChain3 (NodeDecOf node) (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q:ℚ)*capMax + (k:ℚ)*verifierCharge40
```

AspisRRKSC3Node.lean:48

```lean
theorem campaign_countNodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ campaignRhsNodeC Q k
```

AspisRRKSC3Node.lean:55

```lean
theorem campaign_boundNodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100
```

AspisRRKSC3Node.lean:62

```lean
theorem campaign_D4NodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100
```

AspisRRKSC3Node.lean:69

```lean
theorem campaign_splitNodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State, advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State, segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec (NodeDecOf node) D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126
```

### lean/refine/AspisRRKSC3Pass.lean

AspisRRKSC3Pass.lean:13

```lean
theorem nodeC_pass_weightDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight dec AspisCharge40.charge40 T
      (eval H (HitMass.verifier D (decision separatedNode) input)).1 ≤
      AspisRowStarts40.verifierCharge40
```

AspisRRKSC3Pass.lean:21

```lean
theorem pass_weightDec (choose : RawLiteralDecoderDensity.WordChoice)
    (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight (decoderOf choose) AspisCharge40.charge40 T
      (eval H (HitMass.verifier D (decision separatedNode) input)).1 ≤
      AspisRowStarts40.verifierCharge40
```

### lean/refine/AspisRRKSC3Pointwise.lean

AspisRRKSC3Pointwise.lean:21

```lean
theorem single_nodeFailureDec (dec : AspisRows40.Starts.BDec) (iv : State)
    (single : SinglePassDecAt dec iv) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) (N : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ N) :
    nodeFailure D (eval H (HitMass.original D (decision separatedNode) P)) ≤
      indicator (targetEvent iv N (eval H (HitMass.original D (decision separatedNode) P)).1) +
      indicator (combinedEvent iv N (eval H (HitMass.original D (decision separatedNode) P))) +
      indicator (classifierEventDec dec (eval H (HitMass.original D (decision separatedNode) P)).1) +
      1/(2:ℚ)^126
```

AspisRRKSC3Pointwise.lean:45

```lean
theorem camp_pointwiseDec (dec : AspisRows40.Starts.BDec) (iv : State)
    (single : SinglePassDecAt dec iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k B : Nat)
    (budget : ∀ H : Bytes → State, (eval H (camp D (decision separatedNode) A k [] [])).1.length ≤ B)
    (H : Bytes → State) :
    nodeCampMass D (eval H (camp D (decision separatedNode) A k [] [])).2 ≤
      indicator (targetEvent iv (B+1111) (eval H (camp D (decision separatedNode) A k [] [])).1) +
      indicator (combinedEvent iv (B+1111) (eval H (camp D (decision separatedNode) A k [] []))) +
      indicator (classifierEventDec dec (eval H (camp D (decision separatedNode) A k [] [])).1) +
      (k : ℚ)/(2:ℚ)^126
```

### lean/refine/AspisRRKSC3Route.lean

AspisRRKSC3Route.lean:30

```lean
theorem routeWeight_eqDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (T : Table Bytes State) (xs : List Tagged) : routeWeightDec dec T xs = routeWeight T xs
```

AspisRRKSC3Route.lean:38

```lean
theorem segmentRoute_eqDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (T : Table Bytes State) (xs : Segments) : segmentRouteDec dec T xs = segmentRoute T xs
```

AspisRRKSC3Route.lean:46

```lean
theorem routeMass_eqDec (dec : AspisRows40.Starts.BDec) (domain : SameDomain dec)
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k : Nat) :
    routeMassDec dec D A k = routeMass D A k
```

### lean/refine/AspisRRKSC3Split.lean

AspisRRKSC3Split.lean:19

```lean
theorem nodeC_hit_mass_splitDec (choose : RawLiteralDecoderDensity.WordChoice) (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Z : Nat)
    (askBudget : ∀ H : Bytes → State,
      segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    lazyMean (camp D (decision separatedNode) (eraseAdv A) k [] []) emptyTable
      (fun v => indicator (classifierEventDec (decoderOf choose) v.1)) ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec (decoderOf choose) D A k
```

AspisRRKSC3Split.lean:67

```lean
theorem campaign_splitDec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State,
      advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State,
      segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec (decoderOf choose) D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126
```

The landing check exits 0. Status: target not yet established.
