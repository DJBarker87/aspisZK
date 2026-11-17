# Round 27 complete declaration and audit packet

All results below are MODEL/interpreter theorems, not source helpers, source-to-model refinements, composed security results or release-artifact closure. Every full statement and proof is included with original line numbers; full emitted #checks and axioms follow. No hidden endpoint hypothesis is discharged by this packet.

## Claim index

| Theorem | File:line | Exact scope and limit |
|---|---|---|
| `loggedHit_mono` | `AspisRR27ClassifierResiduals.lean:18` | Predicate monotonicity, retaining the same origin, table and completion. |
| `final_four_way` | `AspisRR27ClassifierResiduals.lean:36` | Exact four-way partition for any classifier, hence for the final-attached classifier fixed after the execution. |
| `final_adversary_sub_paid` | `AspisRR27ClassifierResiduals.lean:74` | Final-attached adversary starts are a subevent of the causal classifier40 paid event. The paid classifier never depends on the final proof. |
| `final_residual_score` | `AspisRR27ClassifierResiduals.lean:78` | Pointwise join: fresh final hit is covered by paid, sampler, fresh simulator, verifier events. |
| `operational_paid_observed_mass` | `AspisRR27ClassifierResiduals.lean:100` | Transfers the existing Q_H cap to the SAME independently observed execution, using HashLimit only on adversary queries. |
| `final_classifier_mass_with_residuals` | `AspisRR27ClassifierResiduals.lean:130` | Quantitative join of Q_H cap and one collision charge; retains EXACT sampler/verifier residual masses. Not a mixed KS bound, reuse bound or RR_honest endpoint. |
| `loggedHit_eq` | `AspisRR27FinalSimulatorMass.lean:28` | Recovers the causal origin event from chronological origins and log; no future marking. |
| `fresh_simulator_start_implies_visit` | `AspisRR27FinalSimulatorMass.lean:56` | Exact final-classifier simulator-origin fresh-root event implies the existing attached FreshVisitHit event. |
| `operational_fresh_simulator_start_mass` | `AspisRR27FinalSimulatorMass.lean:74` | Bounds that actual final-attached simulator-origin event by ONE kappa Q, with existing provider/joint-law/path/budget contracts. No KSFailure assertion. |
| `prefixHit_scan` | `AspisRR27PrefixLocalization.lean:25` | Exact equivalence with the library canonical scan, restricted to a query prefix; full completion suffix retained. No probability assertion. |
| `originHit_seq` | `AspisRR27PrefixLocalization.lean:70` | Exact origin-event split across sequential composition, preserving the advanced table and completion suffix. |
| `originHit_lift` | `AspisRR27PrefixLocalization.lean:92` | Exact origin-event identification for a uniformly marked ordinary query prefix. |
| `visitEvent_iff` | `AspisRR27SimulatorLocalization.lean:27` | Exact identification of the recursive completion event with an actual recorded invocation and suffix. |
| `visitEvent_lift_seq` | `AspisRR27SimulatorLocalization.lean:39` | Ordinary prefix queries create no visit event; the actual continuation is retained. |
| `visitEvent_seq` | `AspisRR27SimulatorLocalization.lean:49` | Exact completion-event split over sequential composition. |
| `localize_invoke` | `AspisRR27SimulatorLocalization.lean:64` | Simulator start in an operational call reaches that call or a later visit, under the existing provider and explicit internal invariants. |
| `localize_game` | `AspisRR27SimulatorLocalization.lean:89` | Derives simulator-start localization through all operational adversary constructors, including honest sampler prefixes and failed relation gates. |
| `operational_simulator_localization` | `AspisRR27SimulatorLocalization.lean:126` | Simulator-marked canonical start reaches an actual visit with the SAME pre-call table, call prefix and full suffix. No support or localization callback. |

## AspisRR27ClassifierResiduals.lean

SHA256 `bd98a208fafd3b99f55f6aac9207160ffdea000b982cd08d7b9af12f9e66883d`; clean attempt `RR27-residuals-2`.

```lean
  1 import AspisRR27FinalSimulatorMass
  2 import AspisRR26PaidAttachment
  3 
  4 /-! Join the proved paid and simulator-origin bounds, retaining the exact
  5 sampler and verifier residual events. This is NOT a KSFailure bound. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.VisitTrace
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisV8R19.CausalFirstHitUnionBound
 13 open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
 14 open AspisR1 OraclePortStoredExperimentC4
 15 variable {Tape O X M C Y : Type}
 16 attribute [local instance] Classical.propDecidable
 17 
 18 theorem loggedHit_mono (origin : Origin) (dec : Dec X M C Bytes State Y)
 19     (bad good : Prefix X M C → M → Table Bytes State → C → Prop)
 20     (implies : ∀ p m t c, bad p m t c → good p m t c)
 21     (origins : List Origin) (t : Table Bytes State) (log : List (Bytes × State)) :
 22     LoggedHit origin dec bad origins t log → LoggedHit origin dec good origins t log := by
 23   induction origins generalizing t log with
 24   | nil => exact False.elim
 25   | cons actual rest ih =>
 26       cases log with
 27       | nil => exact False.elim
 28       | cons av log =>
 29           rcases av with ⟨a,v⟩
 30           rintro (⟨eq,fresh,own,pend,g,p,m,c,decoded,follow,hit⟩ | tail)
 31           · exact Or.inl ⟨eq,fresh,own,pend,g,p,m,c,decoded,follow,implies p m t c hit⟩
 32           · exact Or.inr (ih _ _ tail)
 33 
 34 /-- Same four-way partition for the ACTUAL final classifier, with no
 35 replacement by hits on unrelated successfully decoded transcripts. -/
 36 theorem final_four_way (dec : Dec X M C Bytes State Y)
 37     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 38     (H : Bytes → State) (P : Trace Tape O) :
 39     (∃ site ∈ scan dec 0 emptyTable (run H P).1, siteHit dec bad site) ↔
 40       LoggedHit .adversary dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
 41       LoggedHit .sampler dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
 42       LoggedHit .simulator dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
 43       LoggedHit .verifier dec bad (run H P).2.2.1 emptyTable (run H P).1 := by
 44   rw [← hit_iff]
 45   rw [loggedHit_eq, loggedHit_eq, loggedHit_eq, loggedHit_eq]
 46   simp only [OriginHit, List.append_nil]
 47   rw [congrArg Prod.fst (run_projection H P)]
 48   exact hit_four_way dec bad P H emptyTable
 49 
 50 abbrev FinalWhole := (Outcome × Bool) →
 51   List (LiteralTranscript.Message × LiteralTranscript.Challenge)
 52 
 53 def FinalClassifier (whole : FinalWhole) (o : Outcome × Bool) : AspisRec40.HitMass.Classifier :=
 54   attached (AspisAcceptance.bad AspisOneTx.decodePairS) o.1.forgery.statement (whole o)
 55 
 56 def FinalOriginHit (origin : Origin) (whole : FinalWhole)
 57     (s : Snapshot Tape (Outcome × Bool)) : Prop :=
 58   LoggedHit origin AspisRows40.FinalStarts.decFinal (FinalClassifier whole s.output)
 59     s.origins emptyTable s.log
 60 
 61 def FreshFinalHit (drawn : DrawsObserver Tape) (whole : FinalWhole)
 62     (s : Snapshot Tape (Outcome × Bool)) : Prop :=
 63   (∀ v ∈ s.visits, ∀ root ∈ ParsedAttachment.parsedRoots s.output.1.forgery.stored,
 64     root ∉ (drawn v.publicInput v.history v.call).roots) ∧
 65   ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable s.log,
 66     siteHit AspisRows40.FinalStarts.decFinal (FinalClassifier whole s.output) site
 67 
 68 def PaidHit (s : Snapshot Tape (Outcome × Bool)) : Prop :=
 69   LoggedHit .adversary AspisRows40.FinalStarts.decFinal
 70     (AspisCharge40.classifier40 AspisOneTx.decodePairS) s.origins emptyTable s.log
 71 
 72 /-- The final-adaptive filter is used only as a subevent of the causal paid
 73 classifier; it is never supplied as the classifier in a paid mass premise. -/
 74 theorem final_adversary_sub_paid (whole : FinalWhole) (s : Snapshot Tape (Outcome × Bool)) :
 75     FinalOriginHit .adversary whole s → PaidHit s :=
 76   loggedHit_mono _ _ _ _ (fun _ _ _ _ hit => hit.1) _ _ _
 77 
 78 theorem final_residual_score (drawn : DrawsObserver Tape) (whole : FinalWhole)
 79     (H : Bytes → State) (P : Trace Tape (Outcome × Bool)) :
 80     indicator (FreshFinalHit drawn whole (snapshot H P)) ≤
 81       indicator (PaidHit (snapshot H P)) +
 82         (indicator (FinalOriginHit .sampler whole (snapshot H P)) +
 83           (indicator (FreshSimulatorStart drawn whole (snapshot H P)) +
 84             indicator (FinalOriginHit .verifier whole (snapshot H P)))) := by
 85   have partition := final_four_way AspisRows40.FinalStarts.decFinal
 86     (FinalClassifier whole (run H P).2.1) H P
 87   have inclusion : FreshFinalHit drawn whole (snapshot H P) →
 88       PaidHit (snapshot H P) ∨ FinalOriginHit .sampler whole (snapshot H P) ∨
 89         FreshSimulatorStart drawn whole (snapshot H P) ∨ FinalOriginHit .verifier whole (snapshot H P) := by
 90     rintro ⟨fresh,hit⟩
 91     rcases partition.mp hit with adv | sample | sim | ver
 92     · exact Or.inl (final_adversary_sub_paid whole _ adv)
 93     · exact Or.inr (Or.inl sample)
 94     · exact Or.inr (Or.inr (Or.inl ⟨fresh,sim⟩))
 95     · exact Or.inr (Or.inr (Or.inr ver))
 96   exact (indicator_mono inclusion).trans
 97     ((indicator_or_le _ _).trans (add_le_add (le_refl _) ((indicator_or_le _ _).trans
 98       (add_le_add (le_refl _) (indicator_or_le _ _)))))
 99 
100 theorem operational_paid_observed_mass {n : Nat}
101     (sample : Nat → Fin n → Program Bytes State Public)
102     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
103     (nc pc : Nat → Fin n) (adv : Adversary) (Q_H : Nat)
104     (limit : AspisRR.OperationalOrigins.HashLimit adv Q_H)
105     (D : LiteralByteProtocol.Decoder) (d : Decision) :
106     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
107     lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) ≤
108       (Q_H : ℚ) * AspisPerStep.RowStarts.capMax := by
109   intro P
110   have equality : lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) =
111       lazyMean (AspisRR.MarkedMass.erase (mark (choose .adversary) P)) emptyTable
112         (fun r => indicator (AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
113           (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .adversary) P) emptyTable r.1)) := by
114     apply OracleProgramLawExt.lazyMean_eq_of_eval
115     intro H
116     rw [eval_observe]
117     apply indicator_iff
118     simp only [PaidHit, snapshot]
119     rw [loggedHit_eq]
120     simp only [OriginHit, List.append_nil, erase_mark]
121   rw [equality]
122   apply AspisRR.MarkedMass.paid_hit_count_mass _ _ _ AspisPerStep.RowStarts.capMax_nonneg
123   · intro a T own pend g decoded
124     exact (AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g decoded).trans
125       (AspisRowStarts40.charge40_le_capMax a T)
126   · exact paid_count sample code nc pc adv Q_H limit D d
127 
128 /-- Quantitative join of the proved arms. Sampler and verifier terms are
129 EXACT residual masses; no KS or reuse estimate is hidden in a hypothesis. -/
130 theorem final_classifier_mass_with_residuals (iv : State) (Q Q_H n c : Nat)
131     (sample : Nat → Fin n → Program Bytes State Public)
132     (S : AspisRR.Repaired.Simulator Tape)
133     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
134     (provider : ChronologicalProviderFixed n c code) (law : ConditionalTableLawFixed S n code)
135     (drawn : DrawsObserver Tape) (path : PathsObserver Tape) (source : SourcePathsFixed S drawn path)
136     (nc pc : Nat → Fin n) (adv : Adversary)
137     (limit : AspisRR.OperationalOrigins.HashLimit adv Q_H)
138     (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) :
139     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
140     (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
141     (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
142       DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
143         (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history v.after)) →
144     lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
145       (Q_H : ℚ) * AspisPerStep.RowStarts.capMax +
146         (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
147           (BinCombinedMerkleCollision.kappa Q +
148             lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
149   intro P budget decoder
150   have split : lazyMean (observe P) emptyTable (fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
151       lazyMean (observe P) emptyTable (fun r => indicator (PaidHit r.2)) +
152         (lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .sampler whole r.2)) +
153           (lazyMean (observe P) emptyTable (fun r => indicator (FreshSimulatorStart drawn whole r.2)) +
154             lazyMean (observe P) emptyTable (fun r => indicator (FinalOriginHit .verifier whole r.2)))) := by
155     rw [← lazyMean_add, ← lazyMean_add, ← lazyMean_add]
156     apply AllAddressFiatShamir.lazyMean_mono_of_eval
157     intro H
158     rw [eval_observe]
159     exact final_residual_score drawn whole H P
160   exact split.trans (add_le_add
161     (operational_paid_observed_mass sample code nc pc adv Q_H limit D d)
162     (add_le_add (le_refl _) (add_le_add
163       (operational_fresh_simulator_start_mass iv Q n c sample S code provider law drawn path source
164         nc pc adv D d whole budget decoder) (le_refl _))))
165 
166 #check @loggedHit_mono
167 #print axioms loggedHit_mono
168 #check @final_four_way
169 #print axioms final_four_way
170 #check @final_adversary_sub_paid
171 #print axioms final_adversary_sub_paid
172 #check @final_residual_score
173 #print axioms final_residual_score
174 #check @operational_paid_observed_mass
175 #print axioms operational_paid_observed_mass
176 #check @final_classifier_mass_with_residuals
177 #print axioms final_classifier_mass_with_residuals
178 end AspisRR.VisitTrace
179 end
```

Complete clean compiler stdout, including EVERY #check and #print axioms:

```text
@loggedHit_mono : ∀ {X M C Y : Type} (origin : Origin) (dec : Dec X M C Bytes State Y)
  (bad good : Prefix X M C → M → Table Bytes State → C → Prop),
  (∀ (p : Prefix X M C) (m : M) (t : Table Bytes State) (c : C), bad p m t c → good p m t c) →
    ∀ (origins : List Origin) (t : Table Bytes State) (log : List (Bytes × State)),
      LoggedHit origin dec bad origins t log → LoggedHit origin dec good origins t log
'AspisRR.VisitTrace.loggedHit_mono' depends on axioms: [propext]
@final_four_way : ∀ {Tape O X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (P : Trace Tape O),
  (∃ site ∈ scan dec 0 emptyTable (run H P).1, siteHit dec bad site) ↔
    LoggedHit Origin.adversary dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
      LoggedHit Origin.sampler dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
        LoggedHit Origin.simulator dec bad (run H P).2.2.1 emptyTable (run H P).1 ∨
          LoggedHit Origin.verifier dec bad (run H P).2.2.1 emptyTable (run H P).1
'AspisRR.VisitTrace.final_four_way' depends on axioms: [propext, Classical.choice, Quot.sound]
@final_adversary_sub_paid : ∀ {Tape : Type} (whole : FinalWhole) (s : Snapshot Tape (Outcome × Bool)),
  FinalOriginHit Origin.adversary whole s → PaidHit s
'AspisRR.VisitTrace.final_adversary_sub_paid' depends on axioms: [propext, Classical.choice, Quot.sound]
@final_residual_score : ∀ {Tape : Type} (drawn : DrawsObserver Tape) (whole : FinalWhole) (H : Bytes → State)
  (P : Trace Tape (Outcome × Bool)),
  indicator (FreshFinalHit drawn whole (snapshot H P)) ≤
    indicator (PaidHit (snapshot H P)) +
      (indicator (FinalOriginHit Origin.sampler whole (snapshot H P)) +
        (indicator (FreshSimulatorStart drawn whole (snapshot H P)) +
          indicator (FinalOriginHit Origin.verifier whole (snapshot H P))))
'AspisRR.VisitTrace.final_residual_score' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_paid_observed_mass : ∀ {Tape : Type} {n : ℕ} (sample : ℕ → Fin n → Program Bytes State Public)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Fin n) (adv : Adversary)
  (Q_H : ℕ),
  OperationalOrigins.HashLimit adv Q_H →
    ∀ (D : LiteralByteProtocol.Decoder) (d : Decision),
      have P := experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
      (lazyMean (observe P) emptyTable fun r => indicator (PaidHit r.2)) ≤ ↑Q_H * AspisPerStep.RowStarts.capMax
'AspisRR.VisitTrace.operational_paid_observed_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
@final_classifier_mass_with_residuals : ∀ {Tape : Type} (iv : State) (Q Q_H n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public) (S : Repaired.Simulator Tape)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ConditionalTableLawFixed S n code →
      ∀ (drawn : DrawsObserver Tape) (path : PathsObserver Tape),
        SourcePathsFixed S drawn path →
          ∀ (nc pc : ℕ → Fin n) (adv : Adversary),
            OperationalOrigins.HashLimit adv Q_H →
              ∀ (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole),
                have P :=
                  experiment D d
                    (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
                (∀ (H : Bytes → State), firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
                  (∀ (H : Bytes → State),
                      ∀ v ∈ (run H P).2.2.2,
                        DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
                          (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history
                            v.after)) →
                    (lazyMean (observe P) emptyTable fun r => indicator (FreshFinalHit drawn whole r.2)) ≤
                      ↑Q_H * AspisPerStep.RowStarts.capMax +
                        ((lazyMean (observe P) emptyTable fun r =>
                            indicator (FinalOriginHit Origin.sampler whole r.2)) +
                          (BinCombinedMerkleCollision.kappa Q +
                            lazyMean (observe P) emptyTable fun r =>
                              indicator (FinalOriginHit Origin.verifier whole r.2)))
'AspisRR.VisitTrace.final_classifier_mass_with_residuals' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR27FinalSimulatorMass.lean

SHA256 `01b8d4484924fa3806e3281bef3ed3da7ab7645967746e4623150f4cc38182e0`; clean attempt `RR27-finalsim-1`.

```lean
  1 import AspisRR27SimulatorLocalization
  2 
  3 /-! Actual final-attached simulator-origin event, bounded by one collision
  4 charge. The final transcript never determines a predictable paid mark. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.VisitTrace
  8 open FS FS2 R0C.V3 AspisV8PairedCommitment
  9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 11 open AspisV8R19.CausalFirstHitUnionBound
 12 open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
 13 open AspisR1 OraclePortStoredExperimentC4
 14 variable {Tape O X M C Y : Type}
 15 attribute [local instance] Classical.propDecidable
 16 
 17 /-- Recover the origin-gated KS predicate from the observed chronological
 18 origins and log. No private tape or final-proof field chooses an origin. -/
 19 def LoggedHit (origin : Origin) (dec : Dec X M C Bytes State Y)
 20     (bad : Prefix X M C → M → Table Bytes State → C → Prop) :
 21     List Origin → Table Bytes State → List (Bytes × State) → Prop
 22   | [], _, _ => False
 23   | _::_, _, [] => False
 24   | actual::origins, t, (a,v)::rest =>
 25       (actual = origin ∧ AspisRR.MarkedMass.Start dec bad t a ((a,v)::rest)) ∨
 26         LoggedHit origin dec bad origins (put t a v) rest
 27 
 28 theorem loggedHit_eq (origin : Origin) (dec : Dec X M C Bytes State Y)
 29     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 30     (H : Bytes → State) (P : Trace Tape O) (t : Table Bytes State) :
 31     LoggedHit origin dec bad (run H P).2.2.1 t (run H P).1 ↔
 32       OriginHit origin dec bad H P t [] := by
 33   induction P generalizing t with
 34   | done o => rfl
 35   | ask actual a next ih =>
 36       simp only [LoggedHit, run, OriginHit, mark, erase, eval, List.append_nil,
 37         AspisRR.MarkedMass.Hit, choose, decide_eq_true_eq]
 38       have step := ih (H a) (put t a (H a))
 39       simp only [OriginHit, List.append_nil] at step
 40       rw [step, ← congrArg Prod.fst (run_projection H (next (H a)))]
 41   | visit x h r next ih => exact ih t
 42 
 43 /-- Freshness is relative to every ACTUALLY recorded invocation. This is the
 44 all-fresh root branch, not a restriction on plain KSFailure. -/
 45 def FreshSimulatorStart (drawn : DrawsObserver Tape)
 46     (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge))
 47     (s : Snapshot Tape (Outcome × Bool)) : Prop :=
 48   (∀ v ∈ s.visits, ∀ root ∈ ParsedAttachment.parsedRoots s.output.1.forgery.stored,
 49     root ∉ (drawn v.publicInput v.history v.call).roots) ∧
 50   LoggedHit .simulator AspisRows40.FinalStarts.decFinal
 51     (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
 52       s.output.1.forgery.statement (whole s.output)) s.origins emptyTable s.log
 53 
 54 /-- The former simulator-start-to-visit gap is discharged on the operational
 55 tree, including the exact final classifier and its SAME decoder completion. -/
 56 theorem fresh_simulator_start_implies_visit
 57     (H : Bytes → State) (n c : Nat)
 58     (sample : Nat → Fin n → Program Bytes State Public)
 59     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 60     (provider : ChronologicalProviderFixed n c code)
 61     (drawn : DrawsObserver Tape) (nc pc : Nat → Fin n) (adv : Adversary)
 62     (D : LiteralByteProtocol.Decoder) (d : Decision)
 63     (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
 64     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 65     FreshSimulatorStart drawn whole (snapshot H P) → FreshVisitHit drawn whole (snapshot H P) := by
 66   intro P ⟨fresh,hit⟩
 67   have marked := (loggedHit_eq .simulator AspisRows40.FinalStarts.decFinal _ H P emptyTable).mp hit
 68   obtain ⟨v,member,site,selected,within,bad⟩ := operational_simulator_localization
 69     AspisRows40.FinalStarts.decFinal _ H n c sample code provider nc pc adv D d marked
 70   exact ⟨v,member,fresh v member,site,selected,within,bad⟩
 71 
 72 /-- One kappa Q on the actual final-attached simulator-origin subevent.
 73 No support, completeness or event-inclusion callback is assumed. -/
 74 theorem operational_fresh_simulator_start_mass (iv : State) (Q n c : Nat)
 75     (sample : Nat → Fin n → Program Bytes State Public)
 76     (S : AspisRR.Repaired.Simulator Tape)
 77     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 78     (provider : ChronologicalProviderFixed n c code)
 79     (law : ConditionalTableLawFixed S n code)
 80     (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
 81     (source : SourcePathsFixed S drawn path)
 82     (nc pc : Nat → Fin n) (adv : Adversary)
 83     (D : LiteralByteProtocol.Decoder) (d : Decision)
 84     (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
 85     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 86     (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
 87     (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
 88       DecoderPathsFixed H (run H P).1 v.history v.call
 89         (path v.publicInput v.history v.call)
 90         (ParsedAttachment.finalObserver (run H P).2.1.1.forgery
 91           (whole (run H P).2.1) v.history v.after)) →
 92     lazyMean (observe P) emptyTable (fun r => indicator (FreshSimulatorStart drawn whole r.2)) ≤
 93       BinCombinedMerkleCollision.kappa Q := by
 94   intro P budget decoder
 95   apply le_trans _ (operational_fresh_visit_mass iv Q n c sample S code provider law
 96     drawn path source nc pc adv D d whole budget decoder)
 97   apply AllAddressFiatShamir.lazyMean_mono_of_eval
 98   intro H
 99   apply indicator_mono
100   rw [eval_observe]
101   exact fresh_simulator_start_implies_visit H n c sample code provider drawn nc pc adv D d whole
102 
103 #check @loggedHit_eq
104 #print axioms loggedHit_eq
105 #check @fresh_simulator_start_implies_visit
106 #print axioms fresh_simulator_start_implies_visit
107 #check @operational_fresh_simulator_start_mass
108 #print axioms operational_fresh_simulator_start_mass
109 end AspisRR.VisitTrace
110 end
```

Complete clean compiler stdout, including EVERY #check and #print axioms:

```text
@loggedHit_eq : ∀ {Tape O X M C Y : Type} (origin : Origin) (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (P : Trace Tape O)
  (t : Table Bytes State), LoggedHit origin dec bad (run H P).2.2.1 t (run H P).1 ↔ OriginHit origin dec bad H P t []
'AspisRR.VisitTrace.loggedHit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@fresh_simulator_start_implies_visit : ∀ {Tape : Type} (H : Bytes → State) (n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (drawn : DrawsObserver Tape) (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
      (d : Decision) (whole : Outcome × Bool → List (LiteralTranscript.Message × LiteralTranscript.Challenge)),
      have P := experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
      FreshSimulatorStart drawn whole (snapshot H P) → FreshVisitHit drawn whole (snapshot H P)
'AspisRR.VisitTrace.fresh_simulator_start_implies_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_fresh_simulator_start_mass : ∀ {Tape : Type} (iv : State) (Q n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public) (S : Repaired.Simulator Tape)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ConditionalTableLawFixed S n code →
      ∀ (drawn : DrawsObserver Tape) (path : PathsObserver Tape),
        SourcePathsFixed S drawn path →
          ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision)
            (whole : Outcome × Bool → List (LiteralTranscript.Message × LiteralTranscript.Challenge)),
            have P :=
              experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
            (∀ (H : Bytes → State), firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
              (∀ (H : Bytes → State),
                  ∀ v ∈ (run H P).2.2.2,
                    DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
                      (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history
                        v.after)) →
                (lazyMean (observe P) emptyTable fun r => indicator (FreshSimulatorStart drawn whole r.2)) ≤
                  BinCombinedMerkleCollision.kappa Q
'AspisRR.VisitTrace.operational_fresh_simulator_start_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR27PrefixLocalization.lean

SHA256 `724c615791f551c76448ee1dc30157d45cb550eac88c02b95df7b92a9d49ce8e`; clean attempt `RR27-prefix-3`.

```lean
  1 import AspisRR26OriginPartition
  2 import AspisRR26VisitAssembly
  3 
  4 /-! Prefix-local canonical starts. All suffix reads remain available to
  5 bfollow; only the location of the start is restricted. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.VisitTrace
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisRR.KSSelectedScan
 13 variable {Tape O R X M C Y : Type}
 14 attribute [local instance] Classical.propDecidable
 15 
 16 /-- A recursive view of starts strictly inside pre, with the full suffix. -/
 17 def PrefixHit (dec : Dec X M C Bytes State Y)
 18     (bad : Prefix X M C → M → Table Bytes State → C → Prop) :
 19     Table Bytes State → List (Bytes × State) → List (Bytes × State) → Prop
 20   | _, [], _ => False
 21   | t, (a,v)::rest, after =>
 22       AspisRR.MarkedMass.Start dec bad t a ((a,v)::(rest ++ after)) ∨
 23         PrefixHit dec bad (put t a v) rest after
 24 
 25 theorem prefixHit_scan (dec : Dec X M C Bytes State Y)
 26     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 27     (pre after : List (Bytes × State)) (t : Table Bytes State) (n : Nat) :
 28     PrefixHit dec bad t pre after ↔
 29       ∃ s ∈ scan dec n t (pre ++ after), s.index < n + pre.length ∧ siteHit dec bad s := by
 30   induction pre generalizing t n with
 31   | nil =>
 32       simp only [PrefixHit, List.nil_append, List.length_nil, Nat.add_zero]
 33       constructor
 34       · exact False.elim
 35       · rintro ⟨s,member,small,_⟩
 36         obtain ⟨pre,_,lower,_⟩ := AspisRR.KSSelectedScan.scan_spec dec n t after s member
 37         omega
 38   | cons av rest ih =>
 39       rcases av with ⟨a,v⟩
 40       simp only [PrefixHit, List.cons_append, scan, List.mem_append, List.length_cons]
 41       rw [ih]
 42       constructor
 43       · rintro (head | ⟨s,member,small,hit⟩)
 44         · obtain ⟨fresh,own,pend,g,P,m,c,decoded,follow,badHit⟩ := head
 45           have gate : t a = none ∧ dec a t ≠ none :=
 46             ⟨fresh,by rw [decoded]; exact Option.some_ne_none _⟩
 47           refine ⟨⟨n,t,a,v,rest ++ after⟩,Or.inl ?_,by simp,own,pend,g,P,m,c,decoded,follow,badHit⟩
 48           simp only [if_pos gate, List.mem_singleton]
 49         · exact ⟨s,Or.inr member,by omega,hit⟩
 50       · rintro ⟨s,head | tail,small,hit⟩
 51         · split_ifs at head with gate
 52           · have eq := List.mem_singleton.mp head
 53             subst s
 54             exact Or.inl ⟨gate.1,hit⟩
 55           · cases head
 56         · exact Or.inr ⟨s,tail,by omega,hit⟩
 57 
 58 /-- Fold the same chronological updates; no table reset at a boundary. -/
 59 def advance (t : Table Bytes State) (log : List (Bytes × State)) : Table Bytes State :=
 60   log.foldl (fun tab av => put tab av.1 av.2) t
 61 
 62 def OriginHit (origin : Origin) (dec : Dec X M C Bytes State Y)
 63     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 64     (H : Bytes → State) (P : Trace Tape O) (t : Table Bytes State)
 65     (after : List (Bytes × State)) : Prop :=
 66   AspisRR.MarkedMass.Hit dec bad (mark (choose origin) P) t
 67     ((eval H (erase P)).1 ++ after)
 68 
 69 /-- Splits origins at a causal Program boundary, preserving completion suffix. -/
 70 theorem originHit_seq (origin : Origin) (dec : Dec X M C Bytes State Y)
 71     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 72     (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
 73     (t : Table Bytes State) (after : List (Bytes × State)) :
 74     OriginHit origin dec bad H (seq P k) t after ↔
 75       OriginHit origin dec bad H P t ((eval H (erase (k (eval H (erase P)).2))).1 ++ after) ∨
 76       OriginHit origin dec bad H (k (eval H (erase P)).2)
 77         (advance t (eval H (erase P)).1) after := by
 78   induction P generalizing t with
 79   | done o => simp only [OriginHit, seq, erase, eval, mark, AspisRR.MarkedMass.Hit,
 80       advance, List.foldl_nil, false_or]
 81   | ask actual a next ih =>
 82       simp only [OriginHit, seq, erase, eval, mark, AspisRR.MarkedMass.Hit,
 83         erase_seq, eval_bind, List.cons_append, List.append_assoc, advance, List.foldl_cons]
 84       have step := ih (H a) (put t a (H a))
 85       simp only [OriginHit, advance, erase_seq, eval_bind, List.append_assoc] at step
 86       rw [step]
 87       tauto
 88   | visit x h r next ih => exact ih t
 89 
 90 /-- A uniformly marked ordinary prefix contributes exactly its canonical
 91 prefix starts, followed by the continuation's marked starts. -/
 92 theorem originHit_lift (origin actual : Origin) (dec : Dec X M C Bytes State Y)
 93     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 94     (H : Bytes → State) (P : Program Bytes State O)
 95     (t : Table Bytes State) (after : List (Bytes × State)) :
 96     OriginHit origin dec bad H (lift (Tape := Tape) actual P) t after ↔
 97       actual = origin ∧ PrefixHit dec bad t (eval H P).1 after := by
 98   induction P generalizing t with
 99   | done o => simp [OriginHit, lift, mark, erase, eval, AspisRR.MarkedMass.Hit, PrefixHit]
100   | ask a next ih =>
101       simp only [OriginHit, lift, mark, erase, eval, List.cons_append,
102         AspisRR.MarkedMass.Hit, PrefixHit]
103       have step := ih (H a) (put t a (H a))
104       simp only [OriginHit, erase_lift] at step
105       simp only [erase_lift]
106       rw [step]
107       simp only [choose, decide_eq_true_eq]
108       tauto
109 
110 #check @prefixHit_scan
111 #print axioms prefixHit_scan
112 #check @originHit_seq
113 #print axioms originHit_seq
114 #check @originHit_lift
115 #print axioms originHit_lift
116 end AspisRR.VisitTrace
117 end
```

Complete clean compiler stdout, including EVERY #check and #print axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR27PrefixLocalization.lean:48:21: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
@prefixHit_scan : ∀ {X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (pre after : List (Bytes × State)) (t : Table Bytes State)
  (n : ℕ),
  PrefixHit dec bad t pre after ↔ ∃ s ∈ scan dec n t (pre ++ after), s.index < n + pre.length ∧ siteHit dec bad s
'AspisRR.VisitTrace.prefixHit_scan' depends on axioms: [propext, Classical.choice, Quot.sound]
@originHit_seq : ∀ {Tape O R X M C Y : Type} (origin : Origin) (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
  (t : Table Bytes State) (after : List (Bytes × State)),
  OriginHit origin dec bad H (seq P k) t after ↔
    OriginHit origin dec bad H P t ((eval H (erase (k (eval H (erase P)).2))).1 ++ after) ∨
      OriginHit origin dec bad H (k (eval H (erase P)).2) (advance t (eval H (erase P)).1) after
'AspisRR.VisitTrace.originHit_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
@originHit_lift : ∀ {Tape O X M C Y : Type} (origin actual : Origin) (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (P : Program Bytes State O)
  (t : Table Bytes State) (after : List (Bytes × State)),
  OriginHit origin dec bad H (lift actual P) t after ↔ actual = origin ∧ PrefixHit dec bad t (eval H P).1 after
'AspisRR.VisitTrace.originHit_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR27SimulatorLocalization.lean

SHA256 `e9ce2eba8b43e8d0a1ecb12a16d162a1c0b0d3b01dee9062af5dedc021209c2b`; clean attempt `RR27-localize-1`.

```lean
  1 import AspisRR27PrefixLocalization
  2 import AspisRR26OperationalSimulatorMass
  3 
  4 /-! Simulator-origin starts reach the SAME recorded invocation, prior table,
  5 call prefix and complete later suffix. No localization callback is assumed. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.VisitTrace
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisRR.Repaired AspisRR.Operational AspisRR.KSSelectedScan
 13 open AspisR1 OraclePortStoredExperimentC4
 14 variable {Tape O R X M C Y : Type}
 15 attribute [local instance] Classical.propDecidable
 16 
 17 /-- Analysis event on call completions; no query or causal mark is added. -/
 18 def VisitEvent (dec : Dec X M C Bytes State Y)
 19     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 20     (H : Bytes → State) : Trace Tape O → List (Bytes × State) → Prop
 21   | .done _, _ => False
 22   | .ask _ a next, after => VisitEvent dec bad H (next (H a)) after
 23   | .visit _ h r next, after =>
 24       PrefixHit dec bad h.table r.log ((eval H (erase next)).1 ++ after) ∨
 25         VisitEvent dec bad H next after
 26 
 27 theorem visitEvent_iff (dec : Dec X M C Bytes State Y)
 28     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 29     (H : Bytes → State) (P : Trace Tape O) (after : List (Bytes × State)) :
 30     VisitEvent dec bad H P after ↔ ∃ v ∈ (run H P).2.2.2,
 31       PrefixHit dec bad v.history.table v.call.log (v.after ++ after) := by
 32   induction P with
 33   | done o => simp [VisitEvent, run]
 34   | ask origin a next ih => exact ih (H a)
 35   | visit x h r next ih =>
 36       simp only [VisitEvent, run, List.mem_cons, exists_eq_or_imp, ← ih]
 37       rw [← congrArg Prod.fst (run_projection H next)]
 38 
 39 theorem visitEvent_lift_seq (dec : Dec X M C Bytes State Y)
 40     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 41     (H : Bytes → State) (origin : Origin) (P : Program Bytes State O)
 42     (k : O → Trace Tape R) (after : List (Bytes × State)) :
 43     VisitEvent dec bad H (seq (lift origin P) k) after ↔
 44       VisitEvent dec bad H (k (eval H P).2) after := by
 45   induction P with
 46   | done o => rfl
 47   | ask a next ih => exact ih (H a)
 48 
 49 theorem visitEvent_seq (dec : Dec X M C Bytes State Y)
 50     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 51     (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
 52     (after : List (Bytes × State)) :
 53     VisitEvent dec bad H (seq P k) after ↔
 54       VisitEvent dec bad H P ((eval H (erase (k (eval H (erase P)).2))).1 ++ after) ∨
 55       VisitEvent dec bad H (k (eval H (erase P)).2) after := by
 56   induction P with
 57   | done o => simp [VisitEvent, seq, erase, eval]
 58   | ask origin a next ih => exact ih (H a)
 59   | visit x h r next ih =>
 60       simp only [VisitEvent, seq, erase, erase_seq, eval_bind, List.append_assoc]
 61       rw [ih]
 62       tauto
 63 
 64 theorem localize_invoke (dec : Dec X M C Bytes State Y)
 65     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 66     (H : Bytes → State) (n c : Nat)
 67     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 68     (provider : ChronologicalProviderFixed n c code)
 69     (s : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table)
 70     (k : Reply → History → Trace Tape O) (after : List (Bytes × State))
 71     (tail : ∀ reply hh, TableAgrees H hh.table →
 72       OriginHit .simulator dec bad H (k reply hh) hh.table after →
 73         VisitEvent dec bad H (k reply hh) after) :
 74     OriginHit .simulator dec bad H (invoke (code s) x h k) h.table after →
 75       VisitEvent dec bad H (invoke (code s) x h k) after := by
 76   unfold invoke
 77   rw [originHit_seq, originHit_lift, erase_lift, visitEvent_lift_seq]
 78   have good := track_agrees H (code s x h) h agree
 79   have logged := (provider.2 s x h H).1
 80   rw [complete_agrees H h.table agree] at logged
 81   simp only [track_eval] at good ⊢
 82   simp only [VisitEvent, erase]
 83   rintro (⟨_,head⟩ | next)
 84   · left
 85     simpa only [logged] using head
 86   · right
 87     exact tail _ _ good next
 88 
 89 theorem localize_game (dec : Dec X M C Bytes State Y)
 90     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 91     (H : Bytes → State) (n c : Nat)
 92     (sample : Nat → Fin n → Program Bytes State Public)
 93     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 94     (provider : ChronologicalProviderFixed n c code)
 95     (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
 96     (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table)
 97     (after : List (Bytes × State)) :
 98     OriginHit .simulator dec bad H (game sample code nc pc adv j xs hs q h) h.table after →
 99       VisitEvent dec bad H (game sample code nc pc adv j xs hs q h) after := by
100   induction adv generalizing j xs hs q h with
101   | output f => exact False.elim
102   | hash a k ih =>
103       simp only [game, OriginHit, erase, eval, mark, AspisRR.MarkedMass.Hit,
104         List.cons_append, choose, reduceCtorEq, decide_false, Bool.false_eq_true,
105         false_and, false_or, VisitEvent]
106       exact ih (H a) j xs hs (q+1) _ (agrees_put H h.table agree a)
107   | prove x w k ih =>
108       by_cases rel : LiteralProtocol.relation x w
109       · rw [game, if_pos rel]
110         apply localize_invoke dec bad H n c code provider (pc j) x h agree
111         intro reply hh good
112         exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
113       · rw [game, if_neg rel]
114         exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
115   | prove_h i k ih =>
116       rw [game, originHit_seq, originHit_lift, erase_lift, visitEvent_lift_seq]
117       simp only [reduceCtorEq, false_and, false_or]
118       have good := track_agrees H (sample i (nc j)) h agree
119       simp only [track_eval] at good ⊢
120       apply localize_invoke dec bad H n c code provider (pc j) _ _ good
121       intro reply hh good'
122       exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good'
123 
124 /-- No premise about the classifier or its final transcript is required.
125 It may be chosen AFTER this whole execution, since no budget uses that choice. -/
126 theorem operational_simulator_localization (dec : Dec X M C Bytes State Y)
127     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
128     (H : Bytes → State) (n c : Nat)
129     (sample : Nat → Fin n → Program Bytes State Public)
130     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
131     (provider : ChronologicalProviderFixed n c code)
132     (nc pc : Nat → Fin n) (adv : Adversary)
133     (D : LiteralByteProtocol.Decoder) (d : Decision) :
134     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
135     OriginHit .simulator dec bad H P emptyTable [] →
136       ∃ v ∈ (run H P).2.2.2, ∃ s ∈ scan dec 0 v.history.table (v.call.log ++ v.after),
137         s.index < v.call.log.length ∧ siteHit dec bad s := by
138   intro P hit
139   have localized : VisitEvent dec bad H P [] := by
140     dsimp only [P, experiment] at hit ⊢
141     rw [originHit_seq] at hit
142     rcases hit with head | tail
143     · apply (visitEvent_seq dec bad H _ _ _).mpr
144       exact Or.inl (localize_game dec bad H n c sample code provider nc pc adv
145         0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv) _ head)
146     · rw [originHit_seq, originHit_lift] at tail
147       rcases tail with ⟨eq,_⟩ | impossible
148       · cases eq
149       · exact False.elim impossible
150   obtain ⟨v,member,within⟩ := (visitEvent_iff dec bad H P []).mp localized
151   rw [List.append_nil] at within
152   obtain ⟨s,selected,small,hit⟩ := (prefixHit_scan dec bad v.call.log v.after v.history.table 0).mp within
153   exact ⟨v,member,s,selected,by simpa using small,hit⟩
154 
155 #check @visitEvent_iff
156 #print axioms visitEvent_iff
157 #check @visitEvent_lift_seq
158 #print axioms visitEvent_lift_seq
159 #check @visitEvent_seq
160 #print axioms visitEvent_seq
161 #check @localize_invoke
162 #print axioms localize_invoke
163 #check @localize_game
164 #print axioms localize_game
165 #check @operational_simulator_localization
166 #print axioms operational_simulator_localization
167 end AspisRR.VisitTrace
168 end
```

Complete clean compiler stdout, including EVERY #check and #print axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR27SimulatorLocalization.lean:109:18: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR27SimulatorLocalization.lean:113:18: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
@visitEvent_iff : ∀ {Tape O X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (P : Trace Tape O)
  (after : List (Bytes × State)),
  VisitEvent dec bad H P after ↔ ∃ v ∈ (run H P).2.2.2, PrefixHit dec bad v.history.table v.call.log (v.after ++ after)
'AspisRR.VisitTrace.visitEvent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
@visitEvent_lift_seq : ∀ {Tape O R X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (origin : Origin)
  (P : Program Bytes State O) (k : O → Trace Tape R) (after : List (Bytes × State)),
  VisitEvent dec bad H (seq (lift origin P) k) after ↔ VisitEvent dec bad H (k (eval H P).2) after
'AspisRR.VisitTrace.visitEvent_lift_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
@visitEvent_seq : ∀ {Tape O R X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
  (after : List (Bytes × State)),
  VisitEvent dec bad H (seq P k) after ↔
    VisitEvent dec bad H P ((eval H (erase (k (eval H (erase P)).2))).1 ++ after) ∨
      VisitEvent dec bad H (k (eval H (erase P)).2) after
'AspisRR.VisitTrace.visitEvent_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
@localize_invoke : ∀ {Tape O X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (n c : ℕ)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (s : Fin n) (x : Public) (h : History),
      TableAgrees H h.table →
        ∀ (k : Reply → History → Trace Tape O) (after : List (Bytes × State)),
          (∀ (reply : Reply) (hh : History),
              TableAgrees H hh.table →
                OriginHit Origin.simulator dec bad H (k reply hh) hh.table after →
                  VisitEvent dec bad H (k reply hh) after) →
            OriginHit Origin.simulator dec bad H (invoke (code s) x h k) h.table after →
              VisitEvent dec bad H (invoke (code s) x h k) after
'AspisRR.VisitTrace.localize_invoke' depends on axioms: [propext, Classical.choice, Quot.sound]
@localize_game : ∀ {Tape X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (j : ℕ) (xs hs : List Public) (q : ℕ) (h : History),
      TableAgrees H h.table →
        ∀ (after : List (Bytes × State)),
          OriginHit Origin.simulator dec bad H (game sample code nc pc adv j xs hs q h) h.table after →
            VisitEvent dec bad H (game sample code nc pc adv j xs hs q h) after
'AspisRR.VisitTrace.localize_game' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_simulator_localization : ∀ {Tape X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State) (n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision),
      have P := experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
      OriginHit Origin.simulator dec bad H P emptyTable [] →
        ∃ v ∈ (run H P).2.2.2,
          ∃ s ∈ scan dec 0 v.history.table (v.call.log ++ v.after), s.index < v.call.log.length ∧ siteHit dec bad s
'AspisRR.VisitTrace.operational_simulator_localization' depends on axioms: [propext, Classical.choice, Quot.sound]
```
