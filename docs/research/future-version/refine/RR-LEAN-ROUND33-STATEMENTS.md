# Round 33 full source statements and line references
All theorems below are model/interpreter or rational/counting theorems. None is an emitted-code refinement or RR_honest endpoint. Full emitted checks and axiom output are in COMPILES.json.

## AspisRR33AcceptedPrefix.lean
SHA256: `636cf4dd6d829f81e4cb934e92c5d9e3a3f7629b32af4bcf500a8666f56cfe87`

```lean
1: import AspisRR33PrefixAttachment
2: 
3: /-! Accepted, collision-clean NEW execution supplies its own Decodes40.
4: No caller-provided final selector or decoding premise is required. -/
5: set_option autoImplicit false
6: set_option backward.isDefEq.respectTransparency true
7: set_option backward.isDefEq.respectTransparency.types true
8: noncomputable section
9: namespace AspisRR.Round33
10: open FS FS2 R0C.V3 AspisV8PairedCommitment
11: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
12: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
13: open AspisV8R19.AdaptiveFirstReadLaw
14: open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
15: open AspisR33 AspisRR.FinalTranscriptClassifier AspisRR.KSSelectedScan
16: attribute [local irreducible] GenericNoHit.hitFrom AspisAcceptance.bad
17:   ChargePrefix.charged transcriptR33 FS2.Protocol.transcript
18: 
19: /-- Derives the existing decoding contract from acceptance, not from an
20: extra simulator-conformance hypothesis. B counts all pre-verifier work. -/
21: theorem accepted_decodes (D : LiteralByteProtocol.Decoder) (P : Prover) (B : Nat)
22:     (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B)
23:     (H : Bytes → State)
24:     (accept : (eval H (FailureBound.expE D P)).2.2 = true)
25:     (clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
26:       (eval H (FailureBound.expE D P))) :
27:     CleanRun.Decodes40 D (eval H (canon P)).2.stored H (eval H (ChargePrefix.charged D P)) := by
28:   obtain ⟨checks⟩ := CleanJoin.accepted_checks40 D P B budget H accept clean
29:   have tag := CleanFacts.accepted_tag D P H accept
30:   have fmt := CleanFacts.format_of_checks D (CleanFacts.stored P H) H _ _ checks
31:   rw [CleanFacts.same_transcript, ChargePrefix.charged_eval] at fmt
32:   have format := RWireCheckedFormat.format_of_enrich _ _ fmt
33:   have late := FinalShape.latePayload_of_checks D (CleanFacts.stored P H) H _ _ checks
34:   rw [CleanFacts.same_transcript, ChargePrefix.charged_eval] at late
35:   have late' := (FinalShape.latePayload_enrich _ _).mp late
36:   obtain ⟨tail, ht⟩ := HitMass.chronological_prefix D dV_aspisR33 P H
37:   have reads : firstReads emptyTable (eval H (ChargePrefix.base D P)).1 ≤ B+1111 := by
38:     have h := TraceAppend.firstReads_le_append emptyTable (eval H (ChargePrefix.charged D P)).1 tail
39:     rw [← ht, ChargePrefix.charged_eval] at h
40:     exact h.trans (projected_first_reads D P B budget H)
41:   have noCollision : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
42:       BinRawByteCollisionTargets.pred (B+1111)) emptyTable (eval H (ChargePrefix.base D P)).1 := by
43:     intro h
44:     apply clean
45:     change hitsBad _ emptyTable (eval H (HitMass.projected D dV_aspisR33 P)).1
46:     rw [ht, ChargePrefix.charged_eval]
47:     exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
48:   exact CleanRun.decodes40_of_final D P H (B+1111) reads noCollision format tag
49:     (ChargedFinalDecoding.final_decodes D P (B+1111) H reads noCollision format tag late')
50: 
51: /-- Every actual bad transcript hit on an accepted clean run has a canonical
52: selected site on the recovered prefix, with EXACT final transcript attachment.
53: This still does not assert that every private-coin extractor failure is a hit. -/
54: theorem accepted_prefix_attached (D : LiteralByteProtocol.Decoder) (P : Prover) (B : Nat)
55:     (budget : ∀ H : Bytes → State, (eval H P).1.length ≤ B)
56:     (H : Bytes → State)
57:     (accept : (eval H (FailureBound.expE D P)).2.2 = true)
58:     (clean : ¬ RecordedBinaryExperimentBin.binaryCollision (B+1111)
59:       (eval H (FailureBound.expE D P)))
60:     (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
61:       (eval H (ChargePrefix.charged D P)).2.1.1 []
62:       (transcriptR33 (pr D) (eval H (canon P)).2.stored H
63:         (eval H (ChargePrefix.charged D P)).2.1.1
64:         (eval H (ChargePrefix.charged D P)).2.1.2 40).rounds) :
65:     ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
66:         (eval H (ChargePrefix.charged D P)).1,
67:       siteHit AspisRows40.FinalStarts.decFinal
68:         (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
69:           (eval H (ChargePrefix.charged D P)).2.1.1
70:           (transcriptR33 (pr D) (eval H (canon P)).2.stored H
71:             (eval H (ChargePrefix.charged D P)).2.1.1
72:             (eval H (ChargePrefix.charged D P)).2.1.2 40).rounds) site :=
73:   prefix_attached D _ H _ (CleanRun.charged_reads D P H)
74:     (accepted_decodes D P B budget H accept clean) hit
75: 
76: #print axioms accepted_decodes
77: #print axioms accepted_prefix_attached
78: #check @accepted_prefix_attached
79: end AspisRR.Round33
80: end
```

## AspisRR33Audit.lean
SHA256: `eca5bc2996943f0ad744a986ebc4ed058843a7c3240d97d3aafd6e07a25a3854`

```lean
1: import AspisRR33AcceptedPrefix
2: import AspisRR33WorkLedger
3: import AspisRR33CoverageKernel
4: import AspisRR33FallbackRegion
5: 
6: /-! Focused round-33 closure audit. No RR_honest theorem is asserted. -/
7: set_option autoImplicit false
8: #check @AspisRR.Round33.accepted_prefix_attached
9: #check @AspisRR.Round33.total_work
10: #check @AspisRR.Round33.conditional_coverage88
11: #check @AspisRR.Round33.coverage_campaign
12: #check @AspisRR.Round33.fallback_region_iff
13: #check @AspisRR.Round33.fallback_normalised_iff
14: #check @AspisRR.Round33.fallback_fails_through_27
15: #check @AspisRR.Round33.baseline_minimum
16: #print axioms AspisRR.Round33.accepted_prefix_attached
17: #print axioms AspisRR.Round33.total_work
18: #print axioms AspisRR.Round33.coverage_campaign
19: #print axioms AspisRR.Round33.fallback_region_iff
20: #print axioms AspisRR.Round33.fallback_fails_through_27
```

## AspisRR33CoverageKernel.lean
SHA256: `2a7ebd521e65e9d86f55d2cadfc5fa74b0e803ab0c2506a59a4947084998114b`

```lean
1: import AspisRR32ReuseSchedule
2: import AspisRRRootCoverage
3: 
4: /-! History-dependent Q22 coverage kernels. A chronological source attachment
5: and the missing-label preimage event remain separate obligations. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round33
9: open AspisRR.RootCoverage
10: 
11: /-- Exact coverage probability for one fresh uniform Q22 subset. -/
12: def coverage88 : ℚ := (Nat.choose 88 22 : ℚ) / Nat.choose 262144 22
13: 
14: theorem coverage88_nonneg : 0 ≤ coverage88 := by unfold coverage88; positivity
15: 
16: /-- A root/tree may be selected from arbitrary prior history. The root's
17: HISTORICAL union, not just the latest call, must have at most 88 positions. -/
18: theorem conditional_coverage88 {History Root : Type} [Fintype History]
19:     (weight : History → ℚ) (nonnegative : ∀ h, 0 ≤ weight h)
20:     (normalized : ∑ h, weight h = 1)
21:     (chosen : History → Root) (opened : History → Root → Finset (Fin 262144))
22:     (cap : ∀ h, (opened h (chosen h)).card ≤ 88) :
23:     (∑ h, weight h *
24:       ((covered 22 (opened h (chosen h))).card : ℚ) /
25:         (choices (Pos := Fin 262144) 22).card) ≤ coverage88 := by
26:   have pointwise (h : History) :
27:       ((covered 22 (opened h (chosen h))).card : ℚ) /
28:         (choices (Pos := Fin 262144) 22).card ≤ coverage88 := by
29:     rw [reused_root_coverage]
30:     unfold coverage88
31:     simp only [Fintype.card_fin]
32:     apply div_le_div_of_nonneg_right _ (by positivity)
33:     exact_mod_cast Nat.choose_le_choose 22 (cap h)
34:   calc
35:     _ = ∑ h, weight h *
36:         (((covered 22 (opened h (chosen h))).card : ℚ) /
37:           (choices (Pos := Fin 262144) 22).card) := by
38:       apply Finset.sum_congr rfl
39:       intro h _
40:       ring
41:     _ ≤ ∑ h, weight h * coverage88 := Finset.sum_le_sum
42:       (fun h _ => mul_le_mul_of_nonneg_left (pointwise h) (nonnegative h))
43:     _ = coverage88 := by rw [← Finset.sum_mul, normalized, one_mul]
44: 
45: /-- Composition of the computed conditional kernels across digest-tested
46: candidates plus the possibly unqueried final submission. No independence
47: between histories is required. This is coverage only, not accepted reuse. -/
48: theorem coverage_campaign {Candidate History Root : Type} [Fintype History]
49:     (candidates : Finset Candidate) (Q_H : Nat) (count : candidates.card ≤ Q_H+1)
50:     (weight : Candidate → History → ℚ)
51:     (nonnegative : ∀ i h, 0 ≤ weight i h)
52:     (normalized : ∀ i, ∑ h, weight i h = 1)
53:     (chosen : Candidate → History → Root)
54:     (opened : Candidate → History → Root → Finset (Fin 262144))
55:     (cap : ∀ i h, (opened i h (chosen i h)).card ≤ 88) :
56:     (∑ i ∈ candidates, ∑ h, weight i h *
57:       ((covered 22 (opened i h (chosen i h))).card : ℚ) /
58:         (choices (Pos := Fin 262144) 22).card) ≤ ((Q_H:ℚ)+1)*coverage88 := by
59:   calc
60:     _ ≤ ∑ _i ∈ candidates, coverage88 := Finset.sum_le_sum (fun i _ =>
61:       conditional_coverage88 (weight i) (nonnegative i) (normalized i) (chosen i) (opened i) (cap i))
62:     _ = (candidates.card:ℚ)*coverage88 := by simp
63:     _ ≤ ((Q_H:ℚ)+1)*coverage88 := mul_le_mul_of_nonneg_right
64:       (by exact_mod_cast count) coverage88_nonneg
65: 
66: #print axioms coverage88_nonneg
67: #print axioms conditional_coverage88
68: #print axioms coverage_campaign
69: #check @conditional_coverage88
70: #check @coverage_campaign
71: end AspisRR.Round33
72: end
```

## AspisRR33FallbackRegion.lean
SHA256: `63cc73edd77fe59beef9afbecaf1813a18e1c9fdba6488e33a81b5a8a0920388`

```lean
1: import AspisRR32CoreRegion
2: import AspisNumeric
3: 
4: /-! Arithmetic of fallback (c), with every unfinished error kept explicit.
5: These are inequalities between rational expressions, NOT an RR endpoint. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round33
9: open AspisR1 AspisRR.Round32
10: 
11: /-- The residuals are separate inputs: no value is asserted for any of them. -/
12: def residual (reuse wh sim erase aliasError : ℚ) : ℚ := reuse + wh + sim + erase + aliasError
13: 
14: def fixedTerms (Q_H Q_P c_sample : Nat) : ℚ :=
15:   coreTerms Q_H + 975 * AspisPerStep.RowStarts.capMax +
16:     ((c_sample*Q_P : Nat) : ℚ) * AspisPerStep.RowStarts.capMax
17: 
18: def workBound (Q_H Q_P c_P c_sample : Nat) : Nat :=
19:   Q_H + c_P*Q_P + c_sample*Q_P + 1111
20: 
21: def fallbackBound (Q_H Q_P c_P c_sample poleCap : Nat)
22:     (reuse wh sim erase aliasError : ℚ) : ℚ :=
23:   campaignPoleFactor poleCap Q_P *
24:     (fixedTerms Q_H Q_P c_sample +
25:       BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) +
26:       residual reuse wh sim erase aliasError)
27: 
28: def remainingMargin (Q_H Q_P c_sample poleCap : Nat)
29:     (reuse wh sim erase aliasError : ℚ) : ℚ :=
30:   (((Q_H : ℚ)+1)/(2:ℚ)^100) / campaignPoleFactor poleCap Q_P -
31:     fixedTerms Q_H Q_P c_sample - residual reuse wh sim erase aliasError
32: 
33: /-- Exact all-term rational test, after subtracting ALL five residuals and
34: both verifier charges. It becomes a four-parameter region only after the
35: residual functions and sampler cost have been established. -/
36: theorem fallback_region_iff (Q_H Q_P c_P c_sample poleCap : Nat)
37:     (reuse wh sim erase aliasError : ℚ)
38:     (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
39:     fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError ≤
40:         ((Q_H : ℚ)+1)/(2:ℚ)^100 ↔
41:       6 * ((workBound Q_H Q_P c_P c_sample : Nat) : ℚ)^2 ≤
42:         (2:ℚ)^256 * remainingMargin Q_H Q_P c_sample poleCap reuse wh sim erase aliasError := by
43:   have positive := campaignPoleFactor_positive poleCap Q_P range
44:   have collision : BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) =
45:       6 * ((workBound Q_H Q_P c_P c_sample : Nat) : ℚ)^2 / (2:ℚ)^256 := by
46:     unfold BinCombinedMerkleCollision.kappa
47:     norm_num
48:   have scaled : BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) ≤
49:       remainingMargin Q_H Q_P c_sample poleCap reuse wh sim erase aliasError ↔
50:       6 * ((workBound Q_H Q_P c_P c_sample : Nat) : ℚ)^2 ≤
51:         (2:ℚ)^256 * remainingMargin Q_H Q_P c_sample poleCap reuse wh sim erase aliasError := by
52:     rw [collision, div_le_iff₀ (show (0:ℚ) < 2^256 by positivity)]
53:     simp only [mul_comm]
54:   rw [← scaled]
55:   unfold fallbackBound remainingMargin
56:   rw [le_sub_iff_add_le, le_sub_iff_add_le, le_div_iff₀ positive]
57:   constructor <;> intro h <;> nlinarith only [h]
58: 
59: theorem fallback_normalised_iff (Q_H Q_P c_P c_sample poleCap : Nat)
60:     (reuse wh sim erase aliasError : ℚ) :
61:     fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError / ((Q_H : ℚ)+1) ≤
62:         1/(2:ℚ)^100 ↔
63:       fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError ≤
64:         ((Q_H : ℚ)+1)/(2:ℚ)^100 := by
65:   rw [div_le_iff₀ (show (0:ℚ) < (Q_H:ℚ)+1 by positivity)]
66:   constructor <;> intro h <;> nlinarith only [h]
67: 
68: /-- Optimistic baseline: no observed calls and zero residuals. Retains the
69: full kappa(Q_H+1111), 975 capMax, verifierCharge40 and both constants. -/
70: def baseline (Q_H : Nat) : ℚ :=
71:   coreTerms Q_H + 975 * AspisPerStep.RowStarts.capMax +
72:     BinCombinedMerkleCollision.kappa (Q_H+1111)
73: 
74: theorem baseline_fails_through_27 (Q_H : Nat) (small : Q_H ≤ 27) :
75:     ((Q_H : ℚ)+1)/(2:ℚ)^100 < baseline Q_H := by
76:   have cap := AspisNumeric.capMax_ge
77:   have ver := AspisNumeric.verifierCharge40_ge
78:   have qbound : (Q_H : ℚ) ≤ 27 := by exact_mod_cast small
79:   have qpos : (0:ℚ) ≤ Q_H := Nat.cast_nonneg _
80:   have multiplied := mul_le_mul_of_nonneg_left cap (show (0:ℚ) ≤ (Q_H:ℚ)+975 by positivity)
81:   have kpos : 0 ≤ BinCombinedMerkleCollision.kappa (Q_H+1111) := by
82:     unfold BinCombinedMerkleCollision.kappa; positivity
83:   have constants : (0:ℚ) < 1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by positivity
84:   unfold baseline coreTerms
85:   nlinarith only [multiplied, ver, qbound, kpos, constants]
86: 
87: theorem baseline_passes_28 : baseline 28 ≤ (29:ℚ)/(2:ℚ)^100 := by
88:   have cap := AspisNumeric.capMax_le_tight
89:   have ver := AspisNumeric.verifierCharge40_le_tight
90:   have scan := AspisNumeric.scan_le
91:   unfold baseline coreTerms BinCombinedMerkleCollision.kappa
92:   norm_num at cap ver scan ⊢
93:   linarith
94: 
95: /-- This is the minimum Q_H for the zero-call, zero-residual baseline.
96: For other costs/errors use fallback_region_iff, not the number 28. -/
97: theorem baseline_minimum :
98:     baseline 28 ≤ (29:ℚ)/(2:ℚ)^100 ∧
99:       ∀ (Q_H : Nat), Q_H < 28 → ((Q_H:ℚ)+1)/(2:ℚ)^100 < baseline Q_H :=
100:   ⟨baseline_passes_28, fun Q_H h => baseline_fails_through_27 Q_H (by omega)⟩
101: 
102: theorem campaignPoleFactor_ge_one (poleCap Q_P : Nat)
103:     (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
104:     1 ≤ campaignPoleFactor poleCap Q_P := by
105:   have positive : 0 < 1-deltaBar poleCap :=
106:     sub_pos.mpr ((deltaBar_lt_one_iff poleCap).2 range)
107:   have inverse := mul_inv_cancel₀ (ne_of_gt positive)
108:   have inversePositive := inv_pos.mpr positive
109:   have factor : 1 ≤ AspisRR.poleFactor (deltaBar poleCap) := by
110:     unfold AspisRR.poleFactor
111:     nlinarith [deltaBar_nonneg poleCap]
112:   exact one_le_pow₀ factor
113: 
114: /-- Every nonnegative residual and every observed-call budget only worsens
115: this small-Q obstruction. It applies in particular at poleCap = 1088. -/
116: theorem fallback_fails_through_27 (Q_H Q_P c_P c_sample poleCap : Nat)
117:     (reuse wh sim erase aliasError : ℚ)
118:     (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount)
119:     (nonnegative : 0 ≤ residual reuse wh sim erase aliasError)
120:     (small : Q_H ≤ 27) :
121:     ((Q_H:ℚ)+1)/(2:ℚ)^100 <
122:       fallbackBound Q_H Q_P c_P c_sample poleCap reuse wh sim erase aliasError := by
123:   have cap := AspisNumeric.capMax_ge
124:   have ver := AspisNumeric.verifierCharge40_ge
125:   have qbound : (Q_H:ℚ) ≤ 27 := by exact_mod_cast small
126:   have capNonnegative := AspisPerStep.RowStarts.capMax_nonneg
127:   have multiplied := mul_le_mul_of_nonneg_left cap (show (0:ℚ) ≤ (Q_H:ℚ)+975 by positivity)
128:   have kpos : 0 ≤ BinCombinedMerkleCollision.kappa (workBound Q_H Q_P c_P c_sample) := by
129:     unfold BinCombinedMerkleCollision.kappa; positivity
130:   have samplerPos : 0 ≤ ((c_sample*Q_P : Nat):ℚ) * AspisPerStep.RowStarts.capMax :=
131:     mul_nonneg (Nat.cast_nonneg _) capNonnegative
132:   have constants : (0:ℚ) < 1/(2:ℚ)^126 + 1/(2:ℚ)^454 := by positivity
133:   have fixedPos : 0 ≤ fixedTerms Q_H Q_P c_sample := by
134:     unfold fixedTerms coreTerms
135:     have vp : 0 ≤ AspisRowStarts40.verifierCharge40 := le_trans (by positivity) ver
136:     positivity
137:   have factor := campaignPoleFactor_ge_one poleCap Q_P range
138:   have envelope := mul_le_mul_of_nonneg_right factor
139:     (add_nonneg (add_nonneg fixedPos kpos) nonnegative)
140:   unfold fallbackBound
141:   unfold fixedTerms coreTerms at envelope ⊢
142:   nlinarith only [multiplied, ver, qbound, constants, kpos, samplerPos, nonnegative, envelope]
143: 
144: #print axioms campaignPoleFactor_ge_one
145: #print axioms fallback_fails_through_27
146: #check @fallback_fails_through_27
147: #print axioms fallback_region_iff
148: #print axioms fallback_normalised_iff
149: #print axioms baseline_fails_through_27
150: #print axioms baseline_passes_28
151: #print axioms baseline_minimum
152: #check @fallback_region_iff
153: end AspisRR.Round33
154: end
```

## AspisRR33PrefixAttachment.lean
SHA256: `e34cb96be28e4c20b6dfee3b80c2928e9e3906c8aa1caf89e176a8a6f766be8b`

```lean
1: import AspisRR32VerifierReduction
2: import AspisRRFinalTranscriptClassifier
3: 
4: /-! Exact transcript attachment on the NEW recovered-prefix route. Decodes40
5: is a library interface, not a FreshKS probability premise. -/
6: set_option autoImplicit false
7: set_option backward.isDefEq.respectTransparency true
8: set_option backward.isDefEq.respectTransparency.types true
9: noncomputable section
10: namespace AspisRR.Round33
11: open FS FS2 R0C.V3 AspisV8PairedCommitment
12: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
13: open AspisV8R19.MemoizedProgramLaw
14: open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
15: open AspisR33 AspisRR.FinalTranscriptClassifier AspisRR.KSSelectedScan
16: attribute [local irreducible] GenericNoHit.hitFrom AspisAcceptance.bad
17:   AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol
18:   FS2.Protocol.transcript
19: 
20: /-- No independently chosen final transcript: its challenges are recovered
21: from this oracle and this charged run's effective proof. -/
22: theorem prefix_attached (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
23:     (v : RawCutProverCompiler.RunView)
24:     (reads : ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
25:       a ∈ v.1.map Prod.fst)
26:     (decodes : CleanRun.Decodes40 D s H v)
27:     (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1 []
28:       (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) :
29:     ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable v.1,
30:       siteHit AspisRows40.FinalStarts.decFinal
31:         (attached (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1
32:           (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) site := by
33:   let e : RawCutProverCompiler.RunView :=
34:     (v.1, ((v.2.1.1, effectiveProof D s H v.2.1.1 v.2.1.2), true))
35:   rw [transcript_effective] at hit ⊢
36:   have connected := hit_reaches_attached_scan (AspisRows40.Protocol.protocol D)
37:     (AspisAcceptance.bad AspisOneTx.decodePairS) AspisRows40.FinalStarts.decFinal H e
38:     (by
39:       intro n a hn hf
40:       exact reads n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn)
41:         (by rw [chain_effective]; exact hf))
42:     (AspisRec40.CleanRun.chains_read D)
43:     (by
44:       intro n a hn hf
45:       have h := decodes n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn)
46:         (by rw [chain_effective]; exact hf)
47:       rw [transcript_effective, effectiveMessage_eq, chain_effective] at h
48:       simpa only [e, AspisRows40.Protocol.protocol_msg, LiteralByteProtocol.protocol, FS2.Protocol.chal] using h)
49:     (by simpa only [AspisRows40.Protocol.protocol_r] using hit)
50:   simpa only [AspisRows40.Protocol.protocol_r] using connected
51: 
52: #print axioms prefix_attached
53: #check @prefix_attached
54: end AspisRR.Round33
55: end
```

## AspisRR33WorkLedger.lean
SHA256: `a199c8dcefa67e0c0b42be4b5a8eff63b7217bcb3653bf2742bc5e368c46ef25`

```lean
1: import AspisRR31SamplerQueryLaw
2: 
3: /-! Issued-query accounting on the actual model interpreter. The entry cost
4: is a call-cost precondition, not a source refinement of the client. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round33
8: open FS AspisV8PairedCommitment
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisR1 OraclePortStoredExperimentC4
12: variable {Seed : Type}
13: attribute [local instance] Classical.propDecidable
14: 
15: def EntryQueryCap (entry : Public → Witness → Seed → Program Bytes State Reply)
16:     (c_P : Nat) : Prop :=
17:   ∀ x w s H, LiteralProtocol.relation x w → (eval H (entry x w s)).1.length ≤ c_P
18: 
19: theorem prove_cost (entry : Public → Witness → Seed → Program Bytes State Reply)
20:     (c_P : Nat) (cap : EntryQueryCap entry c_P) (x : Public) (w : Witness)
21:     (s : Seed) (H : Bytes → State) :
22:     (eval H (Prove entry s x w)).1.length ≤ c_P := by
23:   by_cases valid : LiteralProtocol.relation x w
24:   · simpa only [Prove, if_pos valid] using cap x w s H valid
25:   · simp only [Prove, if_neg valid, eval, List.length_nil]; omega
26: 
27: /-- Rejected explicit calls, sampled calls and repeated/cached reads are all
28: retained. Counters count adversary reads and entered calls separately. -/
29: theorem game_work
30:     (sample : Nat → Seed → Program Bytes State (Public × Witness))
31:     (entry : Public → Witness → Seed → Program Bytes State Reply)
32:     (c_P c_sample : Nat) (entryCap : EntryQueryCap entry c_P)
33:     (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
34:     (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
35:     (j : Nat) (xs hs : List Public) (q : Nat) :
36:     let r := eval H (game sample entry nc pc adv j xs hs q)
37:     r.1.length + q + (c_P+c_sample)*j ≤
38:       r.2.hashCalls + (c_P+c_sample)*r.2.proverCalls := by
39:   induction adv generalizing j xs hs q with
40:   | output f => simp only [game, eval, List.length_nil]; omega
41:   | hash a k ih =>
42:       simpa only [game, eval, List.length_cons, Nat.add_right_comm, Nat.add_assoc,
43:         Nat.add_comm] using ih (H a) j xs hs (q+1)
44:   | prove x w k ih =>
45:       have cost := prove_cost entry c_P entryCap x w (pc j) H
46:       have tail := ih (eval H (Prove entry (pc j) x w)).2 (j+1) (x::xs) hs q
47:       simp only [game, eval_bind, List.length_append]
48:       dsimp only at tail
49:       nlinarith
50:   | prove_h i k ih =>
51:       have sampleCost := sampleCap i (nc j) H
52:       have entryCost := prove_cost entry c_P entryCap
53:         (eval H (sample i (nc j))).2.1 (eval H (sample i (nc j))).2.2 (pc j) H
54:       have tail := ih (eval H (Prove_h sample entry i (nc j) (pc j))).2.2
55:         (j+1) ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::xs)
56:         ((eval H (Prove_h sample entry i (nc j) (pc j))).2.1::hs) q
57:       simp only [Prove_h, eval_bind, eval, List.append_nil] at tail ⊢
58:       simp only [game, Prove_h, eval_bind, eval, List.append_nil, List.length_append]
59:       nlinarith
60: 
61: /-- B for the pre-verifier prover, from ONE runtime adversary budget and a
62: separate call budget. Q_P is not counted as adversary digest work. -/
63: theorem game_budget
64:     (sample : Nat → Seed → Program Bytes State (Public × Witness))
65:     (entry : Public → Witness → Seed → Program Bytes State Reply)
66:     (c_P c_sample Q_H Q_P : Nat) (entryCap : EntryQueryCap entry c_P)
67:     (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
68:     (nc pc : Nat → Seed) (adv : Adversary)
69:     (budget : ∀ H, let r := eval H (game sample entry nc pc adv 0 [] [] 0)
70:       r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P) :
71:     ∀ H, (eval H (game sample entry nc pc adv 0 [] [] 0)).1.length ≤
72:       Q_H + c_P*Q_P + c_sample*Q_P := by
73:   intro H
74:   have work := game_work sample entry c_P c_sample entryCap sampleCap nc pc adv H 0 [] [] 0
75:   have counts := budget H
76:   dsimp only at work counts
77:   have mul := Nat.mul_le_mul_left (c_P+c_sample) counts.2
78:   nlinarith
79: 
80: /-- +1111 is the full model verifier's ISSUED calls (136 transcript + 975
81: terminal); this does not count the replayed projection as new issued calls. -/
82: theorem experiment_work
83:     (D : LiteralByteProtocol.Decoder) (P : Program Bytes State Outcome)
84:     (B : Nat) (budget : ∀ H, (eval H P).1.length ≤ B) :
85:     ∀ H, (eval H (experiment D AspisR33.dV_aspisR33 P)).1.length ≤ B+1111 := by
86:   intro H
87:   have verifier := AspisR33.verifier_issued D (eval H P).2.forgery.stored H
88:     (eval H P).2.forgery.statement (eval H P).2.forgery.proof
89:   simp only [experiment, eval_bind, eval, List.append_nil, List.length_append]
90:   exact Nat.add_le_add (budget H) verifier
91: 
92: /-- Source-to-model attachment of entryCap remains open; the implication
93: itself uses no assumed total-work bound. -/
94: theorem total_work
95:     (sample : Nat → Seed → Program Bytes State (Public × Witness))
96:     (entry : Public → Witness → Seed → Program Bytes State Reply)
97:     (c_P c_sample Q_H Q_P : Nat) (entryCap : EntryQueryCap entry c_P)
98:     (sampleCap : VisitTrace.SamplerQueryCap sample c_sample)
99:     (nc pc : Nat → Seed) (adv : Adversary)
100:     (budget : ∀ H, let r := eval H (game sample entry nc pc adv 0 [] [] 0)
101:       r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P)
102:     (D : LiteralByteProtocol.Decoder) :
103:     ∀ H, (eval H (experiment D AspisR33.dV_aspisR33
104:       (game sample entry nc pc adv 0 [] [] 0))).1.length ≤
105:         Q_H + c_P*Q_P + 1111 + c_sample*Q_P := by
106:   have bound := experiment_work D (game sample entry nc pc adv 0 [] [] 0)
107:     (Q_H+c_P*Q_P+c_sample*Q_P)
108:     (game_budget sample entry c_P c_sample Q_H Q_P entryCap sampleCap nc pc adv budget)
109:   intro H
110:   have h := bound H
111:   omega
112: 
113: theorem empty_entry_cost (c_P : Nat) :
114:     EntryQueryCap (fun (_ : Public) (_ : Witness) (_ : Seed) => .done none) c_P := by
115:   intro x w s H valid
116:   simp only [eval, List.length_nil]; omega
117: 
118: theorem query_entry_fails_zero (a : Bytes) (x : Public) (w : Witness) (s : Seed)
119:     (valid : LiteralProtocol.relation x w) :
120:     ¬ EntryQueryCap (fun (_ : Public) (_ : Witness) (_ : Seed) =>
121:       .ask a (fun _ => .done none)) 0 := by
122:   intro cap
123:   have bound := cap x w s (fun _ => default) valid
124:   simp only [eval, List.length_cons, List.length_nil] at bound
125:   omega
126: 
127: #print axioms total_work
128: #print axioms empty_entry_cost
129: #print axioms query_entry_fails_zero
130: #check @total_work
131: #print axioms prove_cost
132: #print axioms game_work
133: #print axioms game_budget
134: #print axioms experiment_work
135: #check @game_budget
136: #check @experiment_work
137: end AspisRR.Round33
138: end
```
