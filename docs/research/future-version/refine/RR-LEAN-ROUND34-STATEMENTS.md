# Round 34 full statements and source locations

All declarations below are mathematical/model statements. The literal sources are included with line numbers to expose every binder and definition. Compile output and axioms are in COMPILES.json.

## docs/research/future-version/lean/refine/AspisRR34Audit.lean

```text
   1 import AspisRR34FreshMass
   2 import AspisRR34ReuseObstruction
   3 
   4 /-! Focused Round 34 composition and axioms audit, not a frozen manifest replay. -/
   5 #check @AspisRR.Round34.raw_words_erasure
   6 #check @AspisRR.Round34.verifier_canon
   7 #check @AspisRR.Round34.original_projected_words
   8 #check @AspisRR.Round34.original_projected_extract
   9 #check @AspisRR.Round34.freshKS_transport
  10 #check @AspisRR.Round34.freshKS_prefix_or_bank
  11 #check @AspisRR.Round34.row_prefix_original
  12 #check @AspisRR.Round34.rr_verifier_one_charge
  13 #check @AspisRR.Round34.freshKS_mass_le_new
  14 #check @AspisRR.Round34.freshKS_total_bound
  15 #check @AspisRR.Round34.costed_freshKS_total_bound
  16 #check @AspisRR.Round34.two_schedules_not_m88
  17 #print axioms AspisRR.Round34.freshKS_transport
  18 #print axioms AspisRR.Round34.freshKS_prefix_or_bank
  19 #print axioms AspisRR.Round34.rr_verifier_one_charge
  20 #print axioms AspisRR.Round34.costed_freshKS_total_bound
  21 #print axioms AspisRR.Round34.two_schedules_not_m88
```

## docs/research/future-version/lean/refine/AspisRR34ErasureTransport.lean

```text
   1 import AspisRR33AcceptedPrefix
   2 import AspisRRRootSplit
   3 
   4 /-! Erased proof equality preserves the executable extractor inputs on the
   5 same complete log. These are model identities, not source refinements. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round34
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
  13 open AspisR33
  14 attribute [local irreducible] transcriptR33 RawCutWordsFromRunExecutableBin.extractFromRun
  15   GSByteJointSpendExtractor.extract
  16 
  17 theorem raw_frameAt_erasure (pub : LiteralTranscript.Public) (st : State) (n : Nat)
  18     (m m' : LiteralTranscript.Message) (same : LiteralTranscript.erase m = LiteralTranscript.erase m') :
  19     RawCommitmentFrameReplay.frameAt pub st n m = RawCommitmentFrameReplay.frameAt pub st n m' := by
  20   cases n <;> cases m <;> cases m' <;>
  21     simp_all [LiteralTranscript.erase, RawCommitmentFrameReplay.frameAt]
  22 
  23 theorem raw_successor_erasure (H : Bytes → State) (pub : LiteralTranscript.Public)
  24     (st : State) (n : Nat) (m m' : LiteralTranscript.Message)
  25     (same : LiteralTranscript.erase m = LiteralTranscript.erase m') :
  26     RawCommitmentFrameReplay.successor H pub st n m =
  27       RawCommitmentFrameReplay.successor H pub st n m' := by
  28   cases n <;> cases m <;> cases m' <;>
  29     simp_all [LiteralTranscript.erase, RawCommitmentFrameReplay.successor]
  30 
  31 theorem raw_words_erasure (v v' : RawCutProverCompiler.RunView)
  32     (log : v.1 = v'.1) (pub : v.2.1.1 = v'.2.1.1)
  33     (same : ∀ n, LiteralTranscript.erase (v.2.1.2 n) = LiteralTranscript.erase (v'.2.1.2 n)) :
  34     RawCutWordsFromRunExecutableBin.wordsFromRun v =
  35       RawCutWordsFromRunExecutableBin.wordsFromRun v' := by
  36   have states (H : Bytes → State) (n : Nat) :
  37       RawCommitmentFrameReplay.stateBefore H v.2.1.1 v.2.1.2 n =
  38         RawCommitmentFrameReplay.stateBefore H v'.2.1.1 v'.2.1.2 n := by
  39     induction n with
  40     | zero => rfl
  41     | succ n ih =>
  42       simp only [RawCommitmentFrameReplay.stateBefore]
  43       rw [ih, pub]
  44       exact raw_successor_erasure H _ _ n _ _ (same n)
  45   have frames (n : Nat) : RawCommitmentFrameReplay.frameFromView v n =
  46       RawCommitmentFrameReplay.frameFromView v' n := by
  47     unfold RawCommitmentFrameReplay.frameFromView RawCommitmentFrameReplay.frame
  48     rw [log, states, pub]
  49     exact raw_frameAt_erasure _ _ n _ _ (same n)
  50   unfold RawCutWordsFromRunExecutableBin.wordsFromRun
  51   rw [frames 0, frames 2, frames 30, log]
  52 
  53 theorem extract_of_words_eq (v v' : RawCutProverCompiler.RunView)
  54     (pub : v.2.1.1 = v'.2.1.1)
  55     (words : RawCutWordsFromRunExecutableBin.wordsFromRun v =
  56       RawCutWordsFromRunExecutableBin.wordsFromRun v')
  57     (c : GSConcreteByteDecoderBank.RawCoins) :
  58     RawRecordedPublicSpendExtractorBin.extract v c =
  59       RawRecordedPublicSpendExtractorBin.extract v' c := by
  60   unfold RawRecordedPublicSpendExtractorBin.extract
  61     RawCutWordsFromRunPublicValidBin.runDecodedPublic
  62   rw [pub]
  63   congr 1
  64   funext decoded
  65   unfold RawCutWordsFromRunExecutableBin.extractFromRun
  66     RawCutWordsFromRunExecutableBin.initialWordsFromRun
  67     RawCutWordsFromRunExecutableBin.finalWordFromRun
  68   rw [words]
  69 
  70 /-- Canonical retagging preserves the entire causal verifier program, including
  71 rejections, the derived row 33 and terminal completion queries. -/
  72 theorem rows_terminal_erasure (D : LiteralByteProtocol.Decoder) (s : Bytes)
  73     (d : OracleDecisionFeasibilityCore.Decision) (pf pf' : LiteralByteProtocol.Proof)
  74     (same : ∀ n, LiteralTranscript.erase (pf n) = LiteralTranscript.erase (pf' n))
  75     (k i : Nat) (P Q : LiteralTranscript.Prefix)
  76     (hpref : LiteralTranscript.erasePrefix P = LiteralTranscript.erasePrefix Q) :
  77     bind (rowsR33 (pr D) s pf k i P)
  78       (fun R => d (LiteralTranscript.erasePrefix R) (LiteralTranscript.erase (pf 40))) =
  79     bind (rowsR33 (pr D) s pf' k i Q)
  80       (fun R => d (LiteralTranscript.erasePrefix R) (LiteralTranscript.erase (pf' 40))) := by
  81   induction k generalizing i P Q with
  82   | zero => simp only [rowsR33, AspisV8R19.OracleProgramOps.bind, hpref, same]
  83   | succ k ih =>
  84     have msg : LiteralTranscript.erase ((pr D).msg s pf i P) =
  85         LiteralTranscript.erase ((pr D).msg s pf' i Q) := by
  86       by_cases hi : i = 33
  87       · simp only [pr, protocolR33, hi, if_pos]
  88         unfold derived33 read33
  89         rw [hpref]
  90       · simpa only [pr, protocolR33, if_neg hi] using same i
  91     have samp : LiteralByteSampler.samp i P ((pr D).msg s pf i P) =
  92         LiteralByteSampler.samp i Q ((pr D).msg s pf' i Q) := by
  93       unfold LiteralByteSampler.samp LiteralTranscript.samp
  94       rw [hpref, msg]
  95     simp only [rowsR33, program_bind_assoc]
  96     change bind (LiteralByteSampler.samp i P _).toProgram _ =
  97       bind (LiteralByteSampler.samp i Q _).toProgram _
  98     rw [samp]
  99     congr 1
 100     funext c
 101     apply ih
 102     rw [LiteralTranscript.erasePrefix_ext, LiteralTranscript.erasePrefix_ext, hpref, msg]
 103 
 104 theorem verifier_canon (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input) :
 105     HitMass.verifier D d (canonInput i) = HitMass.verifier D d i := by
 106   exact rows_terminal_erasure D i.stored (d i.stored) _ _
 107     (R16CanonReduction.erase_proof i.proof) 40 0 _ _ rfl
 108 
 109 #print axioms raw_frameAt_erasure
 110 #print axioms raw_successor_erasure
 111 #print axioms raw_words_erasure
 112 #print axioms extract_of_words_eq
 113 #print axioms rows_terminal_erasure
 114 #print axioms verifier_canon
 115 end AspisRR.Round34
 116 end
```

## docs/research/future-version/lean/refine/AspisRR34ExtractorTransport.lean

```text
   1 import AspisRR34ErasureTransport
   2 
   3 /-! Transport the original RR extractor, on its entire log and the SAME private
   4 coins, to the existing NEW experiment. No assumption of small FreshKS mass. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round34
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
  12 open AspisR33
  13 attribute [local irreducible] transcriptR33 HitMass.original AspisR33.exp
  14   ChargePrefix.charged RawRecordedPublicSpendExtractorBin.extract
  15 
  16 def forgeryProver (P : Program Bytes State Outcome) : Prover :=
  17   bind P fun o => .done o.forgery
  18 
  19 theorem original_view (D : LiteralByteProtocol.Decoder) (d : Decision)
  20     (P : Program Bytes State Outcome) (H : Bytes → State) :
  21     extractorView (eval H (AspisRR.experiment D d P)) =
  22       view (eval H (HitMass.original D d (forgeryProver P))) := by
  23   simp only [extractorView, AspisRR.experiment, forgeryProver,
  24     HitMass.original_eval, eval_bind, eval, List.append_nil, view]
  25 
  26 theorem canonical_original (D : LiteralByteProtocol.Decoder) (d : Decision)
  27     (P : Prover) (H : Bytes → State) :
  28     (eval H (HitMass.original D d (canon P))).1 =
  29       (eval H (HitMass.original D d P)).1 ∧
  30     (eval H (HitMass.original D d (canon P))).2.2 =
  31       (eval H (HitMass.original D d P)).2.2 := by
  32   rw [HitMass.original_eval, HitMass.original_eval, canon_eval, verifier_canon]
  33   exact ⟨rfl,rfl⟩
  34 
  35 theorem original_projected_accept (D : LiteralByteProtocol.Decoder)
  36     (P : Prover) (H : Bytes → State) :
  37     (eval H (AspisR33.exp D P)).2.2 =
  38       (eval H (HitMass.original D dV_aspisR33 P)).2.2 :=
  39   (CleanFacts.accepts_eq D P H).trans (canonical_original D dV_aspisR33 P H).2
  40 
  41 /-- Exact equality of recovered words; the repeated verifier changes neither
  42 commitment cut. Validity here is DERIVED from acceptance. -/
  43 theorem original_projected_words (D : LiteralByteProtocol.Decoder)
  44     (P : Prover) (H : Bytes → State)
  45     (accepted : (eval H (HitMass.original D dV_aspisR33 P)).2.2 = true) :
  46     RawCutWordsFromRunExecutableBin.wordsFromRun
  47         (view (eval H (HitMass.original D dV_aspisR33 P))) =
  48       RawCutWordsFromRunExecutableBin.wordsFromRun (eval H (AspisR33.exp D P)) := by
  49   let raw := view (eval H (HitMass.original D dV_aspisR33 P))
  50   let can := view (eval H (HitMass.original D dV_aspisR33 (canon P)))
  51   let out := eval H (AspisR33.exp D P)
  52   have same := canonical_original D dV_aspisR33 P H
  53   have ac : (eval H (HitMass.original D dV_aspisR33 (canon P))).2.2 = true :=
  54     same.2.trans accepted
  55   have valid := Checked.canonical_valid40 D P H ac
  56   have wraw : RawCutWordsFromRunExecutableBin.wordsFromRun raw =
  57       RawCutWordsFromRunExecutableBin.wordsFromRun can := by
  58     apply raw_words_erasure _ _ same.1.symm
  59     · simp only [raw, can, view, HitMass.original_eval, canon_eval, canonInput]
  60     · intro n
  61       simp only [raw, can, view, HitMass.original_eval, canon_eval, canonInput]
  62       exact (R16CanonReduction.erase_proof (eval H P).2.proof n).symm
  63   have vcan : RawCutWordsFromRunExecutableBin.ValidPrefix can := by
  64     intro n hn
  65     simpa only [can, view, HitMass.original_eval, AspisR33.Run.input] using valid n (by omega)
  66   have vout : RawCutWordsFromRunExecutableBin.ValidPrefix out := by
  67     intro n hn
  68     rw [FinalDecoding.exp_output]
  69     change LiteralTranscript.valid n (CanonicalCutEnrichedTranscript.enrichMessage _ _)
  70     have hv := valid n (by omega)
  71     change LiteralTranscript.valid n ((eval H (canon P)).2.proof n) at hv
  72     generalize (eval H (canon P)).2.proof n = m at hv ⊢
  73     unfold LiteralTranscript.valid at hv
  74     split at hv <;> simp_all [CanonicalCutEnrichedTranscript.enrichMessage, LiteralTranscript.valid]
  75   rw [wraw, RawCutWordsFromRunExecutableBin.wordsFromRun_eq_buildWords D can vcan,
  76     RawCutWordsFromRunExecutableBin.wordsFromRun_eq_buildWords D out vout]
  77   exact (CleanFacts.words_recorded D P H).symm
  78 
  79 /-- Original and NEW extraction agree for EVERY private coin tape on accepted
  80 runs. No private coins, old log entries or rejected-call reads are discarded. -/
  81 theorem original_projected_extract (D : LiteralByteProtocol.Decoder)
  82     (P : Prover) (H : Bytes → State)
  83     (accepted : (eval H (HitMass.original D dV_aspisR33 P)).2.2 = true)
  84     (c : GSConcreteByteDecoderBank.RawCoins) :
  85     RawRecordedPublicSpendExtractorBin.extract
  86         (view (eval H (HitMass.original D dV_aspisR33 P))) c =
  87       RawRecordedPublicSpendExtractorBin.extract (eval H (AspisR33.exp D P)) c := by
  88   apply extract_of_words_eq
  89   · rw [FinalDecoding.exp_output, HitMass.original_eval, canon_eval]
  90     rfl
  91   · exact original_projected_words D P H accepted
  92 
  93 /-- The exact RR FreshKS event implies the NEW accepted extraction-failure
  94 event, on the same private coins. The root-fresh conjunct stays on RR's run. -/
  95 theorem freshKS_transport (D : LiteralByteProtocol.Decoder)
  96     (P : Program Bytes State Outcome) (produced : Run → List State)
  97     (H : Bytes → State) (c : HonestIdeal.Coins)
  98     (fresh : RootSplit.FreshKS produced
  99       (eval H (AspisRR.experiment D dV_aspisR33 P)) c) :
 100     (eval H (AspisR33.exp D (forgeryProver P))).2.2 = true ∧
 101       RawRecordedPublicSpendExtractorBin.extract
 102         (eval H (AspisR33.exp D (forgeryProver P))) c = none := by
 103   have accept : (eval H (HitMass.original D dV_aspisR33 (forgeryProver P))).2.2 = true := by
 104     have h := congrArg (fun v : RawCutProverCompiler.RunView => v.2.2) (original_view D dV_aspisR33 P H)
 105     exact h.symm.trans fresh.1.1
 106   refine ⟨(original_projected_accept D _ H).trans accept, ?_⟩
 107   rw [← original_projected_extract D _ H accept c, ← original_view]
 108   exact fresh.1.2
 109 
 110 #check @freshKS_transport
 111 #print axioms original_view
 112 #print axioms canonical_original
 113 #print axioms original_projected_accept
 114 #print axioms original_projected_words
 115 #print axioms original_projected_extract
 116 #print axioms freshKS_transport
 117 end AspisRR.Round34
 118 end
```

## docs/research/future-version/lean/refine/AspisRR34FreshMass.lean

```text
   1 import AspisRR34VerifierTransport
   2 import AspisRR33WorkLedger
   3 
   4 /-! Complete-log FreshKS mass transport. The total-read bound below is a
   5 sanity bound, not the desired origin-separated Q_H endpoint. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round34
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
  13 open AspisR1 OraclePortStoredExperimentC4
  14 open AspisR33 RawRecordedOracleExtractionMassBin
  15 
  16 theorem freshKS_mass_le_new (D : LiteralByteProtocol.Decoder)
  17     (P : Program Bytes State Outcome) (produced : Run → List State) :
  18     lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable
  19         (HonestIdeal.coinScore (RootSplit.FreshKS produced)) ≤
  20       lazyMean (AspisR33.exp D (forgeryProver P)) emptyTable failureMass := by
  21   classical
  22   apply OracleProgramLawExt.lazyMean_le_of_eval
  23   intro H
  24   unfold HonestIdeal.coinScore failureMass
  25   apply mean_mono
  26   intro c
  27   change (if RootSplit.FreshKS produced (eval H (AspisRR.experiment D dV_aspisR33 P)) c
  28     then (1:ℚ) else 0) ≤ _
  29   apply indicator_mono
  30   exact freshKS_transport D P produced H c
  31 
  32 /-- No 975*capMax term occurs. B is TOTAL prior work, so this theorem does
  33 NOT justify replacing B by Q_H when simulator calls use the shared oracle. -/
  34 theorem freshKS_total_bound (D : LiteralByteProtocol.Decoder)
  35     (P : Program Bytes State Outcome) (produced : Run → List State) (B : Nat)
  36     (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B) :
  37     lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable
  38         (HonestIdeal.coinScore (RootSplit.FreshKS produced)) ≤
  39       BinCombinedMerkleCollision.kappa (B+1111) +
  40         ((B:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
  41           1/(2:ℚ)^126 := by
  42   have cap : ∀ H : Bytes → State, (eval H (forgeryProver P)).1.length ≤ B := by
  43     intro H
  44     simpa only [forgeryProver, eval_bind, eval, List.append_nil] using budget H
  45   exact (freshKS_mass_le_new D P produced).trans
  46     (FailureBound.failure_bound40 D (forgeryProver P) B cap
  47       (CleanJoin.accepted_checks40 D _ B cap) (CleanJoin.word_alignment40 D _ B cap)
  48       (Round32.accepted_hit_in_prefix D _ B cap))
  49 
  50 /-- Explicit call-cost attachment to the NEW collision budget, preserving
  51 one runtime hash budget and a separate prover-call budget. Source entryCap
  52 and samplerCap remain the named call-cost preconditions. -/
  53 theorem costed_freshKS_total_bound {Seed : Type}
  54     (sample : Nat → Seed → Program Bytes State (Public × Witness))
  55     (entry : Public → Witness → Seed → Program Bytes State Reply)
  56     (c_P c_sample Q_H Q_P : Nat) (entryCap : Round33.EntryQueryCap entry c_P)
  57     (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
  58     (nc pc : Nat → Seed) (adv : Adversary)
  59     (budget : ∀ H, let r := eval H (game sample entry nc pc adv 0 [] [] 0)
  60       r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P)
  61     (D : LiteralByteProtocol.Decoder) (produced : Run → List State) :
  62     let B := Q_H + c_P*Q_P + c_sample*Q_P
  63     lazyMean (AspisRR.experiment D dV_aspisR33
  64       (game sample entry nc pc adv 0 [] [] 0)) emptyTable
  65         (HonestIdeal.coinScore (RootSplit.FreshKS produced)) ≤
  66       BinCombinedMerkleCollision.kappa (B+1111) +
  67         ((B:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
  68           1/(2:ℚ)^126 := by
  69   apply freshKS_total_bound
  70   exact Round33.game_budget sample entry c_P c_sample Q_H Q_P entryCap sampleCap nc pc adv budget
  71 
  72 #check @freshKS_total_bound
  73 #check @costed_freshKS_total_bound
  74 #print axioms freshKS_mass_le_new
  75 #print axioms freshKS_total_bound
  76 #print axioms costed_freshKS_total_bound
  77 end AspisRR.Round34
  78 end
```

## docs/research/future-version/lean/refine/AspisRR34FreshPrefix.lean

```text
   1 import AspisRR34ExtractorTransport
   2 import AspisRR27ClassifierResiduals
   3 
   4 /-! The SAME complete-log RR failure reaches the exact final transcript on
   5 the recovered charged prefix, or the existing private bank abort. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round34
   9 open FS FS2 R0C.V3 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
  13 open AspisR33 AspisRR.FinalTranscriptClassifier AspisRR.KSSelectedScan
  14 attribute [local irreducible] transcriptR33 GenericNoHit.hitFrom AspisAcceptance.bad
  15   ChargePrefix.charged FS2.Protocol.transcript RawRecordedPublicSpendExtractorBin.extract
  16 
  17 /-- An exact FinalWhole at this completed oracle execution, not an independently
  18 chosen transcript. The H index is explicit: FinalWhole alone has only output,
  19 whereas the actual challenges also depend on the complete oracle log. -/
  20 def finalWholeAt (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
  21     VisitTrace.FinalWhole := fun _ =>
  22   (transcriptR33 (pr D) (eval H (canon P)).2.stored H
  23     (eval H (ChargePrefix.charged D P)).2.1.1
  24     (eval H (ChargePrefix.charged D P)).2.1.2 40).rounds
  25 
  26 def AttachedPrefixAt (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) : Prop :=
  27   ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
  28       (eval H (ChargePrefix.charged D P)).1,
  29     siteHit AspisRows40.FinalStarts.decFinal
  30       (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
  31         (eval H (ChargePrefix.charged D P)).2.1.1
  32         (finalWholeAt D P H (⟨(eval H P).2,[],[],0,0⟩,true))) site
  33 
  34 /-- No hit assertion is made for a private bank abort. The root-fresh conjunct
  35 is preserved verbatim alongside the attached hit; no event is weakened. -/
  36 theorem freshKS_prefix_or_bank (D : LiteralByteProtocol.Decoder)
  37     (P : Program Bytes State Outcome) (B : Nat)
  38     (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B)
  39     (produced : Run → List State) (H : Bytes → State) (c : HonestIdeal.Coins)
  40     (fresh : RootSplit.FreshKS produced
  41       (eval H (AspisRR.experiment D dV_aspisR33 P)) c)
  42     (clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
  43       (eval H (AspisR33.exp D (forgeryProver P)))) :
  44     (¬ RootSplit.Reused produced (eval H (AspisRR.experiment D dV_aspisR33 P)) ∧
  45       AttachedPrefixAt D (forgeryProver P) H) ∨
  46     GSConcreteByteDecoderBank.failed
  47       (AspisWide.GSConcreteReceivedWordInputs.fromWords
  48         (RawCutWordsFromRunExecutableBin.initialWordsFromRun
  49           (eval H (AspisR33.exp D (forgeryProver P))))
  50         (fun _ => RawCutWordsFromRunExecutableBin.finalWordFromRun
  51           (eval H (AspisR33.exp D (forgeryProver P))))) c := by
  52   classical
  53   let A := forgeryProver P
  54   have cap : ∀ H : Bytes → State, (eval H A).1.length ≤ B := by
  55     intro H'
  56     simpa only [A, forgeryProver, eval_bind, eval, List.append_nil] using budget H'
  57   obtain ⟨accept,failed⟩ := freshKS_transport D P produced H c fresh
  58   have checks := CleanJoin.accepted_checks40 D A B cap H accept clean
  59   by_cases hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
  60       (eval H (FailureBound.expE D A)).2.1.1 []
  61       (FailureBound.rounds40 D A H (eval H (FailureBound.expE D A)))
  62   · have attachedHit := Round33.accepted_prefix_attached D A B cap H accept clean
  63     have hh := hit
  64     unfold FailureBound.rounds40 CleanFacts.rounds40 at hh
  65     rw [CleanFacts.same_transcript] at hh
  66     exact Or.inl ⟨fresh.2, attachedHit hh⟩
  67   · obtain ⟨ck⟩ := checks
  68     obtain ⟨old,nohit⟩ := FailureBound.clean_core D (CleanFacts.stored A H) H _ _ _
  69       (CleanJoin.word_alignment40 D A B cap H accept clean) ck hit
  70     apply Or.inr
  71     by_contra bank
  72     obtain ⟨w,hw,_⟩ := RawRecordedPublicSpendExtractorBin.extract_of_checks_noHit_bank
  73       D H _ old nohit c bank
  74     rw [failed] at hw
  75     cases hw
  76 
  77 #print axioms finalWholeAt
  78 #print axioms freshKS_prefix_or_bank
  79 #check @freshKS_prefix_or_bank
  80 end AspisRR.Round34
  81 end
```

## docs/research/future-version/lean/refine/AspisRR34ReuseObstruction.lean

```text
   1 import AspisRR32ImmutableCompletion
   2 import AspisRR32ReuseSchedule
   3 
   4 /-! Save consistency does not itself bound a chronological opening union.
   5 This is an interface counterexample, not a counterexample to the protocol. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round34
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisRR.Repaired AspisRR.CampaignAccounting
  11 
  12 def savesAt (id : Repaired.CommitmentId) (root label : State) (positions : List Nat) : Repaired.CompletionTrace :=
  13   positions.map fun i => .save id root i label
  14 
  15 theorem savesAt_root_unique (id : Repaired.CommitmentId) (root label : State) (positions : List Nat) :
  16     SavedRootUnique (savesAt id root label positions) := by
  17   intro other r s i j v w first second
  18   obtain ⟨a,_,ha⟩ := List.mem_map.mp first
  19   obtain ⟨b,_,hb⟩ := List.mem_map.mp second
  20   cases ha
  21   cases hb
  22   rfl
  23 
  24 theorem savesAt_label_unique (id : Repaired.CommitmentId) (root label : State) (positions : List Nat) :
  25     SavedLabelUnique (savesAt id root label positions) := by
  26   intro other r s i v w first second
  27   obtain ⟨a,_,ha⟩ := List.mem_map.mp first
  28   obtain ⟨b,_,hb⟩ := List.mem_map.mp second
  29   cases ha
  30   cases hb
  31   rfl
  32 
  33 /-- Every finite number of different positions can be saved while BOTH
  34 repairs hold, even with the SAME instance id, root, and saved label. -/
  35 theorem unique_saves_unbounded (id : Repaired.CommitmentId) (root label : State) (n : Nat) :
  36     SavedRootUnique (savesAt id root label (List.range n)) ∧
  37     SavedLabelUnique (savesAt id root label (List.range n)) ∧
  38     (Finset.range n).card = n :=
  39   ⟨savesAt_root_unique _ _ _ _, savesAt_label_unique _ _ _ _, Finset.card_range n⟩
  40 
  41 /-- Two disjoint 22-position schedules can share the same immutable saved
  42 instance. Their 44 folded positions pull back to 176 original positions.
  43 Root/label uniqueness does not turn their historical union into m=88. -/
  44 theorem two_schedules_not_m88 (id : Repaired.CommitmentId) (root label : State) :
  45     SavedRootUnique (savesAt id root label (List.range 44)) ∧
  46     SavedLabelUnique (savesAt id root label (List.range 44)) ∧
  47     (Finset.range 22).card = 22 ∧
  48     ((Finset.range 44) \ (Finset.range 22)).card = 22 ∧
  49     88 < (foldedPullback (Finset.range 44)).card := by
  50   refine ⟨savesAt_root_unique _ _ _ _, savesAt_label_unique _ _ _ _, by simp, ?_, ?_⟩
  51   · rw [Finset.card_sdiff_of_subset (Finset.range_mono (by omega))]
  52     simp
  53   · rw [Round32.folded_range]
  54     simp
  55 
  56 #print axioms savesAt_root_unique
  57 #print axioms savesAt_label_unique
  58 #print axioms unique_saves_unbounded
  59 #print axioms two_schedules_not_m88
  60 #check @two_schedules_not_m88
  61 end AspisRR.Round34
  62 end
```

## docs/research/future-version/lean/refine/AspisRR34VerifierTransport.lean

```text
   1 import AspisRR34FreshPrefix
   2 
   3 /-! One charged verifier prefix on the ORIGINAL RR log. Terminal completion
   4 reads stay in that log; they are not scanned as additional verifier starts. -/
   5 set_option autoImplicit false
   6 noncomputable section
   7 namespace AspisRR.Round34
   8 open FS FS2 AspisV8PairedCommitment
   9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  11 open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
  12 open AspisR33 AspisRR.VerifierPrefix
  13 
  14 /-- The prefix used by Round32 is literally a prefix of the original RR log,
  15 with its canonical verifier trace identified by program equality. -/
  16 theorem row_prefix_original (D : LiteralByteProtocol.Decoder) (P : Prover)
  17     (H : Bytes → State) :
  18     ∃ tail, (eval H (HitMass.original D dV_aspisR33 P)).1 =
  19       (eval H (Round32.rowCampaign D P)).1 ++ tail := by
  20   obtain ⟨tail,ht⟩ := FinalRun.original_split D (canon P) H
  21   rw [Round32.rowCampaign_trace, ChargePrefix.charged_eval, ChargePrefix.base_eval]
  22   exact ⟨tail, (canonical_original D dV_aspisR33 P H).1.symm.trans ht⟩
  23 
  24 def rrVerifierScore (D : LiteralByteProtocol.Decoder)
  25     (P : Program Bytes State Outcome) (r : Run) : ℚ :=
  26   score (eval (OracleProgramReplay.oracleOf r.1)
  27     (Round32.rowCampaign D (forgeryProver P))).2
  28 
  29 /-- No restriction on prior simulator, sampler, rejected, or adversary reads.
  30 This is ONE verifierCharge40 for the recovered row-prefix observable. -/
  31 theorem rr_verifier_one_charge (D : LiteralByteProtocol.Decoder)
  32     (P : Program Bytes State Outcome) :
  33     lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable (rrVerifierScore D P) ≤
  34       AspisRowStarts40.verifierCharge40 := by
  35   have law : lazyMean (AspisRR.experiment D dV_aspisR33 P) emptyTable (rrVerifierScore D P) =
  36       lazyMean (Round32.rowCampaign D (forgeryProver P)) emptyTable (fun r => score r.2) := by
  37     apply OracleProgramLawExt.lazyMean_eq_of_eval
  38     intro H
  39     unfold rrVerifierScore
  40     have replay := OracleProgramReplay.eval_oracleOf H
  41       (Round32.rowCampaign D (forgeryProver P))
  42       (eval H (AspisRR.experiment D dV_aspisR33 P)).1
  43       (FS.eval_consistent H _) (by
  44         intro a ha
  45         have logs := congrArg Prod.fst (original_view D dV_aspisR33 P H)
  46         change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
  47           (eval H (HitMass.original D dV_aspisR33 (forgeryProver P))).1 at logs
  48         obtain ⟨tail,ht⟩ := row_prefix_original D (forgeryProver P) H
  49         rw [logs, ht, List.map_append]
  50         exact List.mem_append_left _ ha)
  51     rw [replay]
  52   rw [law]
  53   exact campaign_mass D (canon (forgeryProver P)) _
  54 
  55 #print axioms row_prefix_original
  56 #print axioms rr_verifier_one_charge
  57 #check @rr_verifier_one_charge
  58 end AspisRR.Round34
  59 end
```
