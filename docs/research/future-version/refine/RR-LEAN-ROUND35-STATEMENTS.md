# Round 35 full statements and source locations

All new declarations below are model/transport or rational-arithmetic results. None is an emitted-code refinement or an RR_honest endpoint. The complete sources expose every binder; the Round 35 section of RR-LEAN-ROUND21.md maps their guards and scope.

## docs/research/future-version/lean/refine/AspisRR35Audit.lean

```text
   1 import AspisRR35RecordedObserver
   2 import AspisRR35FallbackRegion
   3 import AspisRR34ReuseObstruction
   4 import AspisRR33CoverageKernel
   5 
   6 /-! Focused dependency join and guard-map audit. No RR_honest endpoint is
   7 claimed: prefix-origin mass composition and chronological reuse are open. -/
   8 #check @AspisRR.Round35.exactWhole_at
   9 #check @AspisRR.Round35.classifier_at
  10 #check @AspisRR.Round35.exact_prefix_origins
  11 #check @AspisRR.Round35.attached_prefix_four_origins
  12 #check @AspisRR.Round35.paid_snapshot_mass
  13 #check @AspisRR.Round35.simulator_snapshot_mass
  14 #check @AspisRR.Round35.sampler_snapshot_mass
  15 #check @AspisRR.Round35.sampler_snapshot_free
  16 #check @AspisRR.Round35.snapshot_origin_bound
  17 #check @AspisRR.Round35.costed_fresh_fallback
  18 #check @AspisRR.Round35.oracle_free_region
  19 #check @AspisRR.Round35.honest_region_iff
  20 #check @AspisRR.Round35.honest_normalised_iff
  21 #check @AspisRR.Round35.honest_region_1088
  22 #check @AspisRR.Round34.two_schedules_not_m88
  23 #check @AspisRR.Round33.conditional_coverage88
  24 #print axioms AspisRR.Round35.exact_prefix_origins
  25 #print axioms AspisRR.Round35.attached_prefix_four_origins
  26 #print axioms AspisRR.Round35.snapshot_origin_bound
  27 #print axioms AspisRR.Round35.costed_fresh_fallback
  28 #print axioms AspisRR.Round35.oracle_free_region
  29 #print axioms AspisRR.Round35.honest_region_1088
```

## docs/research/future-version/lean/refine/AspisRR35FallbackRegion.lean

```text
   1 import AspisRR34FreshMass
   2 import AspisRR33FallbackRegion
   3 
   4 /-! Fallback (c) AFTER the round-34 verifier join: no 975*capMax.
   5 These are exact regions for named rational bounds, not RR_honest endpoints.
   6 In particular c_P*Q_P is retained until the origin mass join is complete. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Round35
  10 open FS AspisR1 AspisRR.Round32 OraclePortStoredExperimentC4
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 
  14 /-- Pre-verifier issued calls. c_P must bound the actual selected entry;
  15 an honest-prover cap is not silently used for the ideal simulator. -/
  16 def priorWork (Q_H Q_P c_P c_sample : Nat) : Nat :=
  17   Q_H + c_P*Q_P + c_sample*Q_P
  18 
  19 def freshFallback (Q_H Q_P c_P c_sample : Nat) : ℚ :=
  20   BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) +
  21     ((priorWork Q_H Q_P c_P c_sample : Nat) : ℚ) * AspisPerStep.RowStarts.capMax +
  22       AspisRowStarts40.verifierCharge40 + 1/(2:ℚ)^126
  23 
  24 /-- Round34's proved complete-log bound, in the retained fallback notation.
  25 The entry and sampler costs remain separate source conformance conditions. -/
  26 theorem costed_fresh_fallback {Seed : Type}
  27     (sample : Nat → Seed → Program Bytes State (Public × Witness))
  28     (entry : Public → Witness → Seed → Program Bytes State AspisRR.Reply)
  29     (c_P c_sample Q_H Q_P : Nat) (entryCap : AspisRR.Round33.EntryQueryCap entry c_P)
  30     (sampleCap : AspisRR.VisitTrace.SamplerQueryCap sample c_sample)
  31     (nc pc : Nat → Seed) (adv : AspisRR.Adversary)
  32     (budget : ∀ H, let r := eval H (AspisRR.game sample entry nc pc adv 0 [] [] 0)
  33       r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P)
  34     (D : LiteralByteProtocol.Decoder) (produced : AspisRR.Run → List State) :
  35     lazyMean
  36       (AspisRR.experiment D AspisR33.dV_aspisR33 (AspisRR.game sample entry nc pc adv 0 [] [] 0))
  37       emptyTable
  38       (AspisRR.HonestIdeal.coinScore (AspisRR.RootSplit.FreshKS produced)) ≤
  39         freshFallback Q_H Q_P c_P c_sample := by
  40   simpa only [freshFallback, priorWork, add_assoc] using
  41     Round34.costed_freshKS_total_bound sample entry c_P c_sample Q_H Q_P entryCap sampleCap
  42       nc pc adv budget D produced
  43 
  44 def freshMargin (Q_H Q_P c_P c_sample : Nat) : ℚ :=
  45   ((Q_H:ℚ)+1)/(2:ℚ)^100 -
  46     ((priorWork Q_H Q_P c_P c_sample : Nat) : ℚ)*AspisPerStep.RowStarts.capMax -
  47       AspisRowStarts40.verifierCharge40 - 1/(2:ℚ)^126
  48 
  49 theorem fresh_region_iff (Q_H Q_P c_P c_sample : Nat) :
  50     freshFallback Q_H Q_P c_P c_sample ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
  51       6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat) : ℚ))^2 ≤
  52         (2:ℚ)^256 * freshMargin Q_H Q_P c_P c_sample := by
  53   have collision : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) =
  54       6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat) : ℚ))^2 / (2:ℚ)^256 := by
  55     unfold BinCombinedMerkleCollision.kappa
  56     norm_num
  57   have scaled : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) ≤
  58       freshMargin Q_H Q_P c_P c_sample ↔
  59       6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat) : ℚ))^2 ≤
  60         (2:ℚ)^256 * freshMargin Q_H Q_P c_P c_sample := by
  61     rw [collision, div_le_iff₀ (show (0:ℚ) < 2^256 by positivity)]
  62     simp only [mul_comm]
  63   rw [← scaled]
  64   unfold freshFallback freshMargin
  65   constructor <;> intro h <;> linarith only [h]
  66 
  67 /-- With SamplerOracleFree, c_sample=0. This is the exact (Q_H,Q_P,c_P)
  68 region, including Q_H=0, not a rough Q_H >= c_P*Q_P heuristic. -/
  69 theorem oracle_free_region (Q_H Q_P c_P : Nat) :
  70     freshFallback Q_H Q_P c_P 0 ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
  71       6 * (((Q_H + c_P*Q_P + 1111 : Nat) : ℚ))^2 ≤
  72         (2:ℚ)^256 *
  73           (((Q_H:ℚ)+1)/(2:ℚ)^100 -
  74             ((Q_H+c_P*Q_P : Nat):ℚ)*AspisPerStep.RowStarts.capMax -
  75               AspisRowStarts40.verifierCharge40 - 1/(2:ℚ)^126) := by
  76   simpa only [freshMargin, priorWork, Nat.zero_mul, Nat.add_zero] using
  77     fresh_region_iff Q_H Q_P c_P 0
  78 
  79 /-- The envelope keeps the public-density hybrid loss OUTSIDE the pole
  80 factor, as in RR_honest_round7_split. Reuse/WH/hybrid are unestimated masses
  81 or losses, not hypotheses asserting that any is small. -/
  82 def honestFallback (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ) : ℚ :=
  83   campaignPoleFactor poleCap Q_P * (freshFallback Q_H Q_P c_P c_sample + reuse + wh) + hybrid
  84 
  85 def honestMargin (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ) : ℚ :=
  86   (((Q_H:ℚ)+1)/(2:ℚ)^100 - hybrid) / campaignPoleFactor poleCap Q_P -
  87     ((priorWork Q_H Q_P c_P c_sample : Nat):ℚ)*AspisPerStep.RowStarts.capMax -
  88       AspisRowStarts40.verifierCharge40 - 1/(2:ℚ)^126 - reuse - wh
  89 
  90 /-- Full all-term test for the expression; no source or endpoint claim. -/
  91 theorem honest_region_iff (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ)
  92     (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
  93     honestFallback Q_H Q_P c_P c_sample poleCap reuse wh hybrid ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
  94       6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 ≤
  95         (2:ℚ)^256 * honestMargin Q_H Q_P c_P c_sample poleCap reuse wh hybrid := by
  96   have positive := campaignPoleFactor_positive poleCap Q_P range
  97   have collision : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) =
  98       6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 / (2:ℚ)^256 := by
  99     unfold BinCombinedMerkleCollision.kappa
 100     norm_num
 101   have scaled : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) ≤
 102       honestMargin Q_H Q_P c_P c_sample poleCap reuse wh hybrid ↔
 103       6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 ≤
 104         (2:ℚ)^256 * honestMargin Q_H Q_P c_P c_sample poleCap reuse wh hybrid := by
 105     rw [collision, div_le_iff₀ (show (0:ℚ) < 2^256 by positivity)]
 106     simp only [mul_comm]
 107   rw [← scaled]
 108   unfold honestFallback honestMargin freshFallback
 109   rw [le_sub_iff_add_le, le_sub_iff_add_le, le_sub_iff_add_le,
 110     le_sub_iff_add_le, le_sub_iff_add_le, le_div_iff₀ positive]
 111   constructor <;> intro h <;> nlinarith only [h]
 112 
 113 theorem honest_normalised_iff (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ) :
 114     honestFallback Q_H Q_P c_P c_sample poleCap reuse wh hybrid / ((Q_H:ℚ)+1) ≤ 1/(2:ℚ)^100 ↔
 115       honestFallback Q_H Q_P c_P c_sample poleCap reuse wh hybrid ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 := by
 116   rw [div_le_iff₀ (show (0:ℚ) < (Q_H:ℚ)+1 by positivity)]
 117   constructor <;> intro h <;> nlinarith only [h]
 118 
 119 /-- poleCap=1088 is tied to client pin ea976ef67b6; this instantiates only
 120 arithmetic, not PoleAfterCommit or the raw-chi association. -/
 121 theorem honest_region_1088 (Q_H Q_P c_P c_sample : Nat) (reuse wh hybrid : ℚ) :
 122     honestFallback Q_H Q_P c_P c_sample 1088 reuse wh hybrid ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
 123       6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 ≤
 124         (2:ℚ)^256 * honestMargin Q_H Q_P c_P c_sample 1088 reuse wh hybrid :=
 125   honest_region_iff Q_H Q_P c_P c_sample 1088 reuse wh hybrid
 126     ((deltaBar_lt_one_iff 1088).mp deltaBar_1088_range.2)
 127 
 128 #print axioms costed_fresh_fallback
 129 #check @costed_fresh_fallback
 130 #print axioms fresh_region_iff
 131 #print axioms oracle_free_region
 132 #print axioms honest_region_iff
 133 #print axioms honest_normalised_iff
 134 #print axioms honest_region_1088
 135 #check @oracle_free_region
 136 #check @honest_region_iff
 137 #check @honest_normalised_iff
 138 #check @honest_region_1088
 139 end AspisRR.Round35
 140 end
```

## docs/research/future-version/lean/refine/AspisRR35OriginJoin.lean

```text
   1 import AspisRR34FreshPrefix
   2 import AspisRR34VerifierTransport
   3 import AspisRR28SemanticPaid
   4 
   5 /-! Exact recovered-prefix origin partition. The classifier is chosen at the
   6 completed execution, retaining its oracle-dependent final transcript. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Round35
  10 open FS FS2 R0C.V3 AspisV8PairedCommitment
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 open AspisV8R19.CausalFirstHitUnionBound
  14 open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
  15 open AspisR33 AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
  16 open AspisRR.VisitTrace
  17 variable {Tape O X M C Y : Type}
  18 
  19 /-- Extending the completion suffix preserves every already completed hit.
  20 The table before the start and the decoded classifier arguments stay exact. -/
  21 theorem hit_append (dec : Dec X M C Bytes State Y)
  22     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
  23     (t : Table Bytes State) (pre after : List (Bytes × State)) :
  24     hitsChain3 dec bad t pre → hitsChain3 dec bad t (pre ++ after) := by
  25   induction pre generalizing t with
  26   | nil => exact False.elim
  27   | cons av rest ih =>
  28     rcases av with ⟨a,v⟩
  29     rintro (⟨fresh,own,pend,g,p,m,c,decoded,follow,hit⟩ | tail)
  30     · exact Or.inl ⟨fresh,own,pend,g,p,m,c,decoded,
  31         FollowAppend.bfollow_append_of_some g _ after own pend _ _ follow,hit⟩
  32     · exact Or.inr (ih _ tail)
  33 
  34 /-- An attached prefix site in Round34 reaches the SAME final classifier on
  35 any instrumented tree whose erasure is the original RR experiment. This is
  36 pointwise: no assertion that FinalWhole factors through output alone. -/
  37 theorem attached_prefix_four_origins (D : LiteralByteProtocol.Decoder)
  38     (P : Program Bytes State Outcome) (T : Trace Tape (Outcome × Bool))
  39     (same : erase T = AspisRR.experiment D dV_aspisR33 P)
  40     (H : Bytes → State)
  41     (hit : Round34.AttachedPrefixAt D (Round34.forgeryProver P) H) :
  42     let cls := attached (AspisAcceptance.bad AspisOneTx.decodePairS)
  43       (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).2.1.1
  44       (Round34.finalWholeAt D (Round34.forgeryProver P) H
  45         (⟨(eval H (Round34.forgeryProver P)).2,[],[],0,0⟩,true))
  46     LoggedHit .adversary AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
  47     LoggedHit .sampler AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
  48     LoggedHit .simulator AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 ∨
  49     LoggedHit .verifier AspisRows40.FinalStarts.decFinal cls (run H T).2.2.1 emptyTable (run H T).1 := by
  50   intro cls
  51   apply (final_four_way AspisRows40.FinalStarts.decFinal cls H T).mp
  52   rw [← hit_iff]
  53   have hh := (hit_iff AspisRows40.FinalStarts.decFinal cls 0 emptyTable _).mpr hit
  54   obtain ⟨tail,eq⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
  55   rw [Round32.rowCampaign_trace] at eq
  56   have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  57   change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
  58     (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  59   have trace := congrArg Prod.fst (run_projection H T)
  60   rw [same] at trace
  61   rw [trace, logs, eq]
  62   exact hit_append _ _ _ _ tail hh
  63 
  64 /-- No HashLimit and no second adversary budget. Final attachment is a
  65 subevent of the same causal paid classifier, even for log-dependent whole. -/
  66 theorem paid_snapshot_mass {Seed : Type}
  67     (sample : Nat → Seed → Program Bytes State Public)
  68     (code : Seed → Public → History → Program Bytes State (AspisRR.Repaired.JointCall Tape))
  69     (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
  70     (D : LiteralByteProtocol.Decoder) (d : Decision)
  71     (whole : Snapshot Tape (Outcome × Bool) →
  72       List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
  73     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  74     (∀ H : Bytes → State, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
  75     lazyMean (observe T) emptyTable (fun r => indicator
  76       (FinalOriginHit .adversary (fun _ => whole r.2) r.2)) ≤
  77         (Q_H : ℚ) * AspisPerStep.RowStarts.capMax := by
  78   intro T hq
  79   apply le_trans _ (operational_paid_mass_semantic sample code nc pc adv Q_H D d hq)
  80   apply AllAddressFiatShamir.lazyMean_mono_of_eval
  81   intro H
  82   rw [eval_observe]
  83   exact indicator_mono (final_adversary_sub_paid (fun _ => whole (snapshot H T)) _)
  84 
  85 #print axioms hit_append
  86 #print axioms attached_prefix_four_origins
  87 #print axioms paid_snapshot_mass
  88 #check @attached_prefix_four_origins
  89 #check @paid_snapshot_mass
  90 end AspisRR.Round35
  91 end
```

## docs/research/future-version/lean/refine/AspisRR35RecordedObserver.lean

```text
   1 import AspisRR35SnapshotOrigins
   2 
   3 /-! Recover the exact enriched final transcript by replaying public reads in
   4 the recorded complete log. The observer is a function of the snapshot, not H. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round35
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
  12 open AspisR33 CanonicalCutEnrichedTranscript AspisRR.VisitTrace
  13 variable {Tape : Type}
  14 attribute [local irreducible] transcriptR33
  15 
  16 /-- Collect the actual causal row transcript without an oracle-valued input. -/
  17 def collectRows (D : LiteralByteProtocol.Decoder) (P : Prover) :
  18     Program Bytes State (Input × LiteralTranscript.Prefix) :=
  19   bind (canon P) fun i =>
  20     bind (rowsR33 (pr D) i.stored i.proof 40 0 ⟨i.statement,[]⟩) fun tr => .done (i,tr)
  21 
  22 theorem collect_trace (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
  23     (eval H (collectRows D P)).1 = (eval H (ChargePrefix.base D P)).1 := by
  24   simp only [collectRows, ChargePrefix.base, HitMass.original_eval, eval_bind,
  25     HitMass.verifier, Decision.verifier, ChargePrefix.pureDecision, eval, List.append_nil]
  26 
  27 theorem collect_output (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
  28     (eval H (collectRows D P)).2 =
  29       ((eval H (canon P)).2,
  30         transcriptR33 (pr D) (eval H (canon P)).2.stored H
  31           (eval H (canon P)).2.statement (eval H (canon P)).2.proof 40) := by
  32   have rows := congrArg Prod.snd (rows_eval (pr D) (eval H (canon P)).2.stored H
  33     (eval H (canon P)).2.statement (eval H (canon P)).2.proof 40 0)
  34   have start : transcriptR33 (pr D) (eval H (canon P)).2.stored H
  35       (eval H (canon P)).2.statement (eval H (canon P)).2.proof 0 =
  36         ⟨(eval H (canon P)).2.statement,[]⟩ := by simp only [transcriptR33]
  37   simp only [start, Nat.zero_add] at rows
  38   simp only [collectRows, eval_bind, eval]
  39   rw [rows]
  40 
  41 /-- Reconstruct the enriched transcript from the collected input and log. -/
  42 def recordedWhole (D : LiteralByteProtocol.Decoder) (P : Prover) :
  43     Program Bytes State (List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :=
  44   bind (OracleProgramRecording.record (collectRows D P)) fun r =>
  45     let v : RawCutProverCompiler.RunView := (r.1,((r.2.1.statement,r.2.1.proof),true))
  46     .done (enrichPrefix (BinCompiledRunWordStability.wordsFromRun D v) r.2.2).rounds
  47 
  48 theorem recorded_trace (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
  49     (eval H (recordedWhole D P)).1 = (eval H (ChargePrefix.charged D P)).1 := by
  50   simp only [recordedWhole, eval_bind, OracleProgramRecording.eval_record, eval,
  51     List.append_nil, ChargePrefix.charged_eval, collect_trace]
  52 
  53 theorem recorded_output (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
  54     (o : AspisRR.Outcome × Bool) :
  55     (eval H (recordedWhole D P)).2 = Round34.finalWholeAt D P H o := by
  56   simp only [recordedWhole, eval_bind, OracleProgramRecording.eval_record, eval]
  57   rw [collect_trace, collect_output]
  58   unfold Round34.finalWholeAt
  59   rw [ChargePrefix.charged_eval, ChargePrefix.base_eval]
  60   rw [transcript_enrich]
  61 
  62 /-- Public complete-log observer; no private execution is re-sampled. -/
  63 def exactWhole (D : LiteralByteProtocol.Decoder) (P : Prover) : SnapshotWhole Tape :=
  64   fun s => (eval (OracleProgramReplay.oracleOf s.log) (recordedWhole D P)).2
  65 
  66 /-- Exact identity at the actual original RR run. This supplies the observer
  67 needed by the snapshot origin bounds, without output-only factorisation. -/
  68 theorem exactWhole_at (D : LiteralByteProtocol.Decoder)
  69     (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
  70     (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State) :
  71     exactWhole D (Round34.forgeryProver P) (snapshot H T) =
  72       Round34.finalWholeAt D (Round34.forgeryProver P) H (run H T).2.1 := by
  73   unfold exactWhole
  74   have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  75   change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
  76     (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  77   have trace := congrArg Prod.fst (run_projection H T)
  78   rw [same, logs] at trace
  79   have replay := OracleProgramReplay.eval_oracleOf H
  80     (recordedWhole D (Round34.forgeryProver P)) (snapshot H T).log
  81     (by rw [show (snapshot H T).log = (run H T).1 from rfl, trace]; exact FS.eval_consistent H _)
  82     (by
  83       intro a ha
  84       rw [recorded_trace] at ha
  85       obtain ⟨tail,ht⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
  86       rw [Round32.rowCampaign_trace] at ht
  87       rw [show (snapshot H T).log = (run H T).1 from rfl, trace, ht, List.map_append]
  88       exact List.mem_append_left _ ha)
  89   rw [replay]
  90   exact recorded_output D _ H _
  91 
  92 /-- Exact final attachment used by the four-origin partition, now as a
  93 single observable on the completed snapshot, with the same statement. -/
  94 theorem classifier_at (D : LiteralByteProtocol.Decoder)
  95     (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
  96     (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State) :
  97     FinalTranscriptClassifier.attached (AspisAcceptance.bad AspisOneTx.decodePairS)
  98       (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).2.1.1
  99       (Round34.finalWholeAt D (Round34.forgeryProver P) H (run H T).2.1) =
 100     FinalClassifier (fun _ => exactWhole D (Round34.forgeryProver P) (snapshot H T))
 101       (snapshot H T).output := by
 102   unfold FinalClassifier
 103   rw [exactWhole_at D P T same H]
 104   have out := congrArg Prod.snd (run_projection H T)
 105   change (run H T).2.1 = (eval H (erase T)).2 at out
 106   rw [same] at out
 107   congr 1
 108   simp only [snapshot, out, AspisRR.experiment, eval_bind, eval,
 109     ChargePrefix.charged_eval, ChargePrefix.base_eval, canon_eval,
 110     Round34.forgeryProver, canonInput, List.append_nil]
 111 
 112 /-- The exact Round34 prefix hit reaches the repaired origin partition on
 113 one observable, with the actual final statement and enriched transcript. -/
 114 theorem exact_prefix_origins (D : LiteralByteProtocol.Decoder)
 115     (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
 116     (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State)
 117     (hit : Round34.AttachedPrefixAt D (Round34.forgeryProver P) H) :
 118     let s := snapshot H T
 119     let whole : FinalWhole := fun _ => exactWhole D (Round34.forgeryProver P) s
 120     FinalOriginHit .adversary whole s ∨ FinalOriginHit .sampler whole s ∨
 121       FinalOriginHit .simulator whole s ∨ FinalOriginHit .verifier whole s := by
 122   have split := attached_prefix_four_origins D P T same H hit
 123   dsimp only at split
 124   have cls := classifier_at D P T same H
 125   dsimp only [Round34.finalWholeAt] at cls split
 126   rw [cls] at split
 127   exact split
 128 
 129 #print axioms exact_prefix_origins
 130 #check @exact_prefix_origins
 131 #print axioms classifier_at
 132 #check @classifier_at
 133 #print axioms collect_trace
 134 #print axioms collect_output
 135 #print axioms recorded_trace
 136 #print axioms recorded_output
 137 #print axioms exactWhole_at
 138 #check @exactWhole_at
 139 end AspisRR.Round35
 140 end
```

## docs/research/future-version/lean/refine/AspisRR35SnapshotOrigins.lean

```text
   1 import AspisRR35OriginJoin
   2 import AspisRR31SamplerQueryLaw
   3 
   4 /-! Origin bounds for a final observer of the WHOLE snapshot, including its
   5 log. This removes the output-only restriction of the earlier FinalWhole API.
   6 The verifier arm remains an exact residual on the full scan. -/
   7 set_option autoImplicit false
   8 noncomputable section
   9 namespace AspisRR.Round35
  10 open FS FS2 R0C.V3 AspisV8PairedCommitment
  11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  13 open AspisV8R19.CausalFirstHitUnionBound
  14 open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
  15 open AspisRR.VisitTrace
  16 open AspisR1 OraclePortStoredExperimentC4
  17 variable {Tape : Type}
  18 attribute [local instance] Classical.propDecidable
  19 
  20 abbrev SnapshotWhole (Tape : Type) := Snapshot Tape (Outcome × Bool) →
  21   List (LiteralTranscript.Message × LiteralTranscript.Challenge)
  22 
  23 /-- Same finalObserver, before-table and call suffix as round 23; the final
  24 transcript is now allowed to depend on the completed public oracle log. -/
  25 theorem simulator_snapshot_mass (iv : State) (Q n c : Nat)
  26     (sample : Nat → Fin n → Program Bytes State Public)
  27     (S : AspisRR.Repaired.Simulator Tape)
  28     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  29     (provider : ChronologicalProviderFixed n c code)
  30     (law : ConditionalTableLawFixed S n code)
  31     (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
  32     (source : SourcePathsFixed S drawn path)
  33     (nc pc : Nat → Fin n) (adv : Adversary)
  34     (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) :
  35     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  36     (∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
  37     (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
  38       DecoderPathsFixed H (run H T).1 v.history v.call
  39         (path v.publicInput v.history v.call)
  40         (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
  41           (whole (snapshot H T)) v.history v.after)) →
  42     lazyMean (observe T) emptyTable (fun r => indicator
  43       (FreshSimulatorStart drawn (fun _ => whole r.2) r.2)) ≤
  44         BinCombinedMerkleCollision.kappa Q := by
  45   intro T budget decoder
  46   have trace_eq (H : Bytes → State) : (eval H (observe T)).1 = (run H T).1 := by
  47     rw [eval_observe]; rfl
  48   have counted (H : Bytes → State) : firstReads emptyTable (eval H (observe T)).1 ≤ Q := by
  49     rw [trace_eq, congrArg Prod.fst (run_projection H T)]
  50     exact budget H
  51   apply le_trans _ (BinCombinedMerkleCollision.mass iv Q (observe T) counted)
  52   apply AllAddressFiatShamir.lazyMean_mono_of_eval
  53   intro H
  54   apply indicator_mono
  55   intro hit
  56   rw [eval_observe] at hit
  57   have localized := fresh_simulator_start_implies_visit H n c sample code provider drawn nc pc adv D d
  58     (fun _ => whole (snapshot H T)) hit
  59   obtain ⟨v,member,fresh,site,selected,within,bad⟩ := localized
  60   obtain ⟨weight,support,positive⟩ := operational_visit_support H n sample S code law nc pc adv D d v member
  61   have complete := (operational_visit_complete H n c sample code provider nc pc adv D d v member).2
  62   have dec := decoder H v member
  63   rw [← trace_eq H] at complete dec
  64   exact ParsedAttachment.final_simulator_hit_collision iv Q S drawn path source
  65     v.publicInput v.history (v.call,weight) support positive H (eval H (observe T))
  66     (FS.eval_consistent H (observe T)) (counted H) complete v.after
  67     (run H T).2.1.1.forgery (whole (snapshot H T)) dec fresh site selected within bad
  68 
  69 /-- The sampler alternative remains quantitative under a log-adaptive
  70 observer: only its causal superclass is used in the probability estimate. -/
  71 theorem sampler_snapshot_mass {Seed : Type}
  72     (sample : Nat → Seed → Program Bytes State Public) (c Q_P : Nat)
  73     (cap : SamplerQueryCap sample c)
  74     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
  75     (nc pc : Nat → Seed) (adv : Adversary)
  76     (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) :
  77     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
  78     (∀ H : Bytes → State, (eval H (erase T)).2.1.proverCalls ≤ Q_P) →
  79     lazyMean (observe T) emptyTable (fun r => indicator
  80       (FinalOriginHit .sampler (fun _ => whole r.2) r.2)) ≤
  81         ((c*Q_P : Nat) : ℚ) * AspisPerStep.RowStarts.capMax := by
  82   intro T calls
  83   have transport : lazyMean (observe T) emptyTable (fun r => indicator
  84       (LoggedHit .sampler AspisRows40.FinalStarts.decFinal
  85         (AspisCharge40.classifier40 AspisOneTx.decodePairS) r.2.origins emptyTable r.2.log)) =
  86       lazyMean (AspisRR.MarkedMass.erase (mark (choose .sampler) T)) emptyTable
  87         (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
  88           (AspisCharge40.classifier40 AspisOneTx.decodePairS)
  89           (mark (choose .sampler) T) emptyTable r.1)) := by
  90     apply OracleProgramLawExt.lazyMean_eq_of_eval
  91     intro H
  92     rw [eval_observe]
  93     apply indicator_iff
  94     simp only [snapshot]
  95     rw [loggedHit_eq]
  96     simp only [OriginHit, List.append_nil, erase_mark]
  97   apply le_trans _ (show lazyMean (AspisRR.MarkedMass.erase (mark (choose .sampler) T)) emptyTable
  98       (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
  99         (AspisCharge40.classifier40 AspisOneTx.decodePairS)
 100         (mark (choose .sampler) T) emptyTable r.1)) ≤ _ from ?_)
 101   · rw [← transport]
 102     apply AllAddressFiatShamir.lazyMean_mono_of_eval
 103     intro H
 104     rw [eval_observe]
 105     apply indicator_mono
 106     exact loggedHit_mono _ _ _ _ (fun _ _ _ _ h => h.1) _ _ _
 107   · apply AspisRR.MarkedMass.paid_hit_mass_of_work _ _ _ AspisPerStep.RowStarts.capMax_nonneg
 108     · intro a tab own pend g decoded
 109       exact (AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a tab own pend g decoded).trans
 110         (AspisRowStarts40.charge40_le_capMax a tab)
 111     · intro H
 112       have b := sampler_work_game sample c cap code nc pc adv H 0 [] [] 0 ⟨emptyTable,[],[]⟩
 113       have count := calls H
 114       have ce : complete emptyTable H = H := by funext a; rfl
 115       rw [ce]
 116       change originWork .sampler H T ≤ c*Q_P
 117       simp only [T, VisitTrace.experiment, originWork_seq, originWork_lift, reduceCtorEq,
 118         ite_false, originWork_done, Nat.add_zero]
 119       simp only [T, VisitTrace.experiment, erase_seq, eval_bind, erase_lift, erase, eval] at count
 120       simpa only [Nat.mul_zero, Nat.add_zero] using b.trans (Nat.mul_le_mul_left c count)
 121 
 122 /-- In particular, oracle-free sampling contributes zero, for the SAME
 123 log-adaptive observer. No assumption that sampler answers are simulator data. -/
 124 theorem sampler_snapshot_free {Seed : Type}
 125     (sample : Nat → Seed → Program Bytes State Public) (free : SamplerOracleFree sample)
 126     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 127     (nc pc : Nat → Seed) (adv : Adversary)
 128     (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) (H : Bytes → State) :
 129     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 130     ¬ FinalOriginHit .sampler (fun _ => whole (snapshot H T)) (snapshot H T) := by
 131   intro T
 132   exact sampler_free_final_absent sample free code nc pc adv D d
 133     (fun _ => whole (snapshot H T)) H
 134 
 135 /-- One runtime hq; simulator-origin starts cost one kappa(Q), and sampler
 136 starts use their separate query cap. The full-log verifier residual is kept
 137 exact: replacing it by the row-prefix score needs a start-location join. -/
 138 theorem snapshot_origin_bound (iv : State) (Q Q_H n c c_sample Q_P : Nat)
 139     (sample : Nat → Fin n → Program Bytes State Public)
 140     (sampleCap : SamplerQueryCap sample c_sample)
 141     (S : AspisRR.Repaired.Simulator Tape)
 142     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 143     (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
 144     (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
 145     (nc pc : Nat → Fin n) (adv : Adversary)
 146     (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : SnapshotWhole Tape) :
 147     let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 148     (∀ H : Bytes → State, (eval H (erase T)).2.1.hashCalls ≤ Q_H) →
 149     (∀ H : Bytes → State, (eval H (erase T)).2.1.proverCalls ≤ Q_P) →
 150     (∀ H : Bytes → State, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
 151     (∀ H : Bytes → State, ∀ v ∈ (run H T).2.2.2,
 152       DecoderPathsFixed H (run H T).1 v.history v.call
 153         (path v.publicInput v.history v.call)
 154         (ParsedAttachment.finalObserver (run H T).2.1.1.forgery
 155           (whole (snapshot H T)) v.history v.after)) →
 156     lazyMean (observe T) emptyTable (fun r => indicator
 157       (FreshFinalHit drawn (fun _ => whole r.2) r.2)) ≤
 158       (Q_H:ℚ)*AspisPerStep.RowStarts.capMax +
 159         (((c_sample*Q_P : Nat):ℚ)*AspisPerStep.RowStarts.capMax +
 160           (BinCombinedMerkleCollision.kappa Q +
 161             lazyMean (observe T) emptyTable (fun r => indicator
 162               (FinalOriginHit .verifier (fun _ => whole r.2) r.2)))) := by
 163   intro T hq calls budget decoder
 164   have split : lazyMean (observe T) emptyTable (fun r => indicator
 165       (FreshFinalHit drawn (fun _ => whole r.2) r.2)) ≤
 166       lazyMean (observe T) emptyTable (fun r => indicator (PaidHit r.2)) +
 167         (lazyMean (observe T) emptyTable (fun r => indicator
 168           (FinalOriginHit .sampler (fun _ => whole r.2) r.2)) +
 169           (lazyMean (observe T) emptyTable (fun r => indicator
 170             (FreshSimulatorStart drawn (fun _ => whole r.2) r.2)) +
 171             lazyMean (observe T) emptyTable (fun r => indicator
 172               (FinalOriginHit .verifier (fun _ => whole r.2) r.2)))) := by
 173     rw [← lazyMean_add, ← lazyMean_add, ← lazyMean_add]
 174     apply AllAddressFiatShamir.lazyMean_mono_of_eval
 175     intro H
 176     rw [eval_observe]
 177     exact final_residual_score drawn (fun _ => whole (snapshot H T)) H T
 178   exact split.trans (add_le_add
 179     (operational_paid_mass_semantic sample code nc pc adv Q_H D d hq)
 180     (add_le_add (sampler_snapshot_mass sample c_sample Q_P sampleCap code nc pc adv D d whole calls)
 181       (add_le_add (simulator_snapshot_mass iv Q n c sample S code provider law drawn path source
 182         nc pc adv D d whole budget decoder) (le_refl _))))
 183 
 184 #print axioms snapshot_origin_bound
 185 #check @snapshot_origin_bound
 186 #print axioms simulator_snapshot_mass
 187 #print axioms sampler_snapshot_mass
 188 #print axioms sampler_snapshot_free
 189 #check @simulator_snapshot_mass
 190 #check @sampler_snapshot_mass
 191 #check @sampler_snapshot_free
 192 end AspisRR.Round35
 193 end
```
