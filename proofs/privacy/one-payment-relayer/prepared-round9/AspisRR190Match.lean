import AspisRR190Single

/-! Round 190, step 4: the knowledge-soundness endpoint against FreshKS on
`gen coins post D`. Statement-level comparison and the transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round190
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.jointRun
  Round163Core.indexedLog Round163Core.indexedBuild
  Round168.Fixed.readAll Round168.Fixed.inputs Round168.Fixed.sample Round168.Fixed.callCode
  Round168.Fixed.campaign Round168.campaign

/-- The honest two-call prefix followed by the continuation, as the prover of
the knowledge-soundness endpoint. -/
def ksProver (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input) :
    Prover :=
  Round174.twoCallProgram tape post

theorem pairLog_length (tape : Nat → State) (H : Bytes → State) :
    (Round174.pairLog tape H).length + 1112 ≤ Round168.Fixed.Q := by
  have cap0 := ((Round168.Fixed.call_provider tape).2 0 Round155.fixedPublic
    ((Round168.Fixed.firstHistory tape) H) H).2.2
  have cap1 := ((Round168.Fixed.call_provider tape).2 0 Round155.fixedPublic
    ((Round168.Fixed.nextHistory tape) H) H).2.2
  rw [complete_agrees H _ ((Round168.Fixed.histories_agree tape) H).1] at cap0
  rw [complete_agrees H _ ((Round168.Fixed.histories_agree tape) H).2] at cap1
  simp only [Round174.pairLog,Round168.Fixed.firstTrack,Round168.Fixed.secondTrack,
    track_eval,List.length_append,List.length_cons,
    (Round168.Fixed.sampleLog_length tape)]
  simp only [Round168.Fixed.firstHistory,Round168.Fixed.nextHistory] at cap0 cap1 ⊢
  dsimp only [Round168.Fixed.Q]
  omega

#print axioms pairLog_length

theorem ksProver_length (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (Q_H : Nat) (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H) (H : Bytes → State) :
    (eval H (ksProver tape post)).1.length ≤ (Round168.Fixed.Q - 1112) + Q_H := by
  have h := pairLog_length tape H
  unfold ksProver
  rw [Round174.two_call_eval]
  simp only [List.length_append]
  have := count (Round168.Fixed.firstTrack tape H).2.1.reply
    (Round168.Fixed.secondTrack tape H).2.1.reply H
  omega

/-- Generic verdict bit of the two honest calls and an arbitrary continuation. -/
theorem actual_ok_gen
    (sample : Nat → Fin 1 → Program Bytes State Public)
    (callCode : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (initial : History) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (X : Public)
    (sampleLog : Nat → List (Bytes × State)) (sampled : Nat → History → History)
    (sampled_eval : ∀ a h, eval H (track (sample a 0) h) = (sampleLog a,(X,sampled a h))) :
    let firstHistory := sampled 0 initial
    let firstTrack := eval H (track (callCode 0 X firstHistory) firstHistory)
    let afterFirst : History :=
      ⟨firstTrack.2.2.table,firstTrack.2.2.log,firstTrack.2.2.replies ++ [firstTrack.2.1.reply]⟩
    let nextHistory := sampled 1 afterFirst
    let secondTrack := eval H (track (callCode 0 X nextHistory) nextHistory)
    (run H (VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample callCode Round155.tape Round155.tape (Round188.genAdv post) 0 [] [] 0 initial))).2.1.2 =
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
        (eval H (post firstTrack.2.1.reply secondTrack.2.1.reply)).2)).2 := by
  dsimp only
  rw [Round188.shape_gen]
  simp only [Round97.run_seq,Round155.run_lift,sampled_eval,run,
    Round188.run_experiment_advPart,List.map_nil,List.nil_append]

theorem actual_ok (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (Round188.genFixed tape post D)).2.1.2 =
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33
        (eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
          (Round168.Fixed.secondTrack tape H).2.1.reply)).2)).2 :=
  actual_ok_gen (Round168.Fixed.sample tape) (Round168.Fixed.callCode tape) Round168.Fixed.initial
    post D H Round155.fixedPublic (Round168.Fixed.sampleLog tape H) (Round168.Fixed.sampled tape H)
    (Round168.Fixed.sampled_eval tape H)

#print axioms ksProver_length
#print axioms actual_ok

/-- The extractor view of the RR game's run is exactly the single-pass view of
the prover "two honest calls, then the continuation". -/
theorem gen_run_view (tape : Nat → State) (post : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    AspisRR.extractorView (eval H (erase (Round188.genFixed tape post D))) =
      singleView D (ksProver tape post) H := by
  have proj := run_projection H (Round188.genFixed tape post D)
  obtain ⟨hlog, hout, _⟩ := Round188.actual tape post D H
  have ok := actual_ok tape post D H
  unfold AspisRR.extractorView singleView ksProver
  rw [← proj, AspisR33.HitMass.original_eval, Round174.two_call_eval]
  generalize run H (Round188.genFixed tape post D) = R at hlog hout ok ⊢
  generalize Round174.pairLog tape H = pl at hlog ⊢
  unfold Round188.sfx Round187.advSuffix at hlog
  simp only [eval_bind] at hlog
  generalize eval H (post (Round168.Fixed.firstTrack tape H).2.1.reply
    (Round168.Fixed.secondTrack tape H).2.1.reply) = pp at hlog hout ok ⊢
  rcases R with ⟨R1, ⟨Rout, Rok⟩, Rori, Rinv⟩
  dsimp only at hout ok hlog ⊢
  subst hout
  simp only [view, hlog, ok, List.append_assoc]

#print axioms gen_run_view

theorem queryScan_nonneg : (0:ℚ) ≤ QueryScanModelFailure.failureProbability (2^18) := by
  unfold QueryScanModelFailure.failureProbability
  positivity

/-- FreshKS is inside KSFailure, which is the extraction-failure event of the
run's own extractor view. Generic in the run. -/
theorem freshKS_score_le_view (produced : AspisRR.Run → List State) (r : AspisRR.Run) :
    HonestIdeal.coinScore (RootSplit.FreshKS produced) r ≤
      RawRecordedOracleExtractionMassBin.failureMass (AspisRR.extractorView r) := by
  unfold HonestIdeal.coinScore RawRecordedOracleExtractionMassBin.failureMass
  apply mean_mono
  intro c
  by_cases h : RootSplit.FreshKS produced r c
  · have hk : r.2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract
        (AspisRR.extractorView r) c = none := h.1
    have hk' : (AspisRR.extractorView r).2.2 = true ∧ RawRecordedPublicSpendExtractorBin.extract
        (AspisRR.extractorView r) c = none := hk
    classical
    unfold HonestIdeal.indicator AspisV8R19.CausalFirstHitUnionBound.indicator
    simp only [if_pos h, if_pos hk', le_refl]
  · unfold HonestIdeal.indicator AspisV8R19.CausalFirstHitUnionBound.indicator
    rw [if_neg h]
    split <;> norm_num

theorem freshKS_score_le (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (produced : AspisRR.Run → List State) (H : Bytes → State) :
    HonestIdeal.coinScore (RootSplit.FreshKS produced)
        (eval H (erase (Round188.genFixed tape post D))) ≤
      RawRecordedOracleExtractionMassBin.failureMass
        (singleView D (ksProver tape post) H) := by
  rw [← gen_run_view tape post D H]
  exact freshKS_score_le_view produced _

#print axioms freshKS_score_le_view
#print axioms freshKS_score_le
#print axioms queryScan_nonneg

/-- Generic in the trace: if the extractor views of an RR trace are the
single-pass views of a prover, FreshKS on the trace is bounded by the
single-pass extraction failure of that prover. -/
theorem freshKS_le_single {Tape : Type} (T : Trace Tape (Outcome × Bool))
    (P : Prover) (D : LiteralByteProtocol.Decoder)
    (produced : AspisRR.Run → List State)
    (view_eq : ∀ H, AspisRR.extractorView (eval H (erase T)) = singleView D P H) :
    lazyMean (erase T) FS.emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS produced)) ≤
      lazyMean (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P) FS.emptyTable
        (fun run => RawRecordedOracleExtractionMassBin.failureMass (view run)) := by
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  have h := freshKS_score_le_view produced (eval H (erase T))
  rw [view_eq H] at h
  exact h

/-- The FreshKS mass on `gen coins post D` plus the query-scan term is bounded by
the model KS endpoint at the trace-length budget `Q - 1112 + Q_H`. -/
theorem freshKS_mass_ks (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (Q_H : Nat) (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H) :
    lazyMean (erase (Round188.gen coins post D)) FS.emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round188.gen coins post D)))) +
      QueryScanModelFailure.failureProbability (2^18) ≤
    ksEps ((Round168.Fixed.Q - 1112) + Q_H) := by
  rw [Round188.gen_eq]
  have hq := ksProver_length (Round168.expand (Round168.decodeCoins coins)) post Q_H count
  have ks := single_pass_KS D (ksProver (Round168.expand (Round168.decodeCoins coins)) post) _ hq
  have mono := freshKS_le_single (Round188.genFixed (Round168.expand (Round168.decodeCoins coins)) post D)
    (ksProver (Round168.expand (Round168.decodeCoins coins)) post) D
    (Round47.own (Round188.genFixed (Round168.expand (Round168.decodeCoins coins)) post D))
    (gen_run_view _ post D)
  exact (add_le_add mono (le_refl _)).trans ks

theorem freshKS_mass_ks_noscan (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (Q_H : Nat) (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H) :
    lazyMean (erase (Round188.gen coins post D)) FS.emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round188.gen coins post D)))) ≤
    ksEps ((Round168.Fixed.Q - 1112) + Q_H) := by
  have h := freshKS_mass_ks coins post D Q_H count
  linarith [queryScan_nonneg]

theorem ksEps_eq (Q : Nat) : ksEps Q = AspisRefine.Stage2.RRKS.epsilonKS Q := rfl

#print axioms freshKS_le_single
#print axioms freshKS_mass_ks
#print axioms freshKS_mass_ks_noscan
#print axioms ksEps_eq
end AspisRR.Round190
end
