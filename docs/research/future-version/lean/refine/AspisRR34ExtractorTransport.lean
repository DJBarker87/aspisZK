import AspisRR34ErasureTransport

/-! Transport the original RR extractor, on its entire log and the SAME private
coins, to the existing NEW experiment. No assumption of small FreshKS mass. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round34
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
attribute [local irreducible] transcriptR33 HitMass.original AspisR33.exp
  ChargePrefix.charged RawRecordedPublicSpendExtractorBin.extract

def forgeryProver (P : Program Bytes State Outcome) : Prover :=
  bind P fun o => .done o.forgery

theorem original_view (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Program Bytes State Outcome) (H : Bytes → State) :
    extractorView (eval H (AspisRR.experiment D d P)) =
      view (eval H (HitMass.original D d (forgeryProver P))) := by
  simp only [extractorView, AspisRR.experiment, forgeryProver,
    HitMass.original_eval, eval_bind, eval, List.append_nil, view]

theorem canonical_original (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    (eval H (HitMass.original D d (canon P))).1 =
      (eval H (HitMass.original D d P)).1 ∧
    (eval H (HitMass.original D d (canon P))).2.2 =
      (eval H (HitMass.original D d P)).2.2 := by
  rw [HitMass.original_eval, HitMass.original_eval, canon_eval, verifier_canon]
  exact ⟨rfl,rfl⟩

theorem original_projected_accept (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) :
    (eval H (AspisR33.exp D P)).2.2 =
      (eval H (HitMass.original D dV_aspisR33 P)).2.2 :=
  (CleanFacts.accepts_eq D P H).trans (canonical_original D dV_aspisR33 P H).2

/-- Exact equality of recovered words; the repeated verifier changes neither
commitment cut. Validity here is DERIVED from acceptance. -/
theorem original_projected_words (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D dV_aspisR33 P)).2.2 = true) :
    RawCutWordsFromRunExecutableBin.wordsFromRun
        (view (eval H (HitMass.original D dV_aspisR33 P))) =
      RawCutWordsFromRunExecutableBin.wordsFromRun (eval H (AspisR33.exp D P)) := by
  let raw := view (eval H (HitMass.original D dV_aspisR33 P))
  let can := view (eval H (HitMass.original D dV_aspisR33 (canon P)))
  let out := eval H (AspisR33.exp D P)
  have same := canonical_original D dV_aspisR33 P H
  have ac : (eval H (HitMass.original D dV_aspisR33 (canon P))).2.2 = true :=
    same.2.trans accepted
  have valid := Checked.canonical_valid40 D P H ac
  have wraw : RawCutWordsFromRunExecutableBin.wordsFromRun raw =
      RawCutWordsFromRunExecutableBin.wordsFromRun can := by
    apply raw_words_erasure _ _ same.1.symm
    · simp only [raw, can, view, HitMass.original_eval, canon_eval, canonInput]
    · intro n
      simp only [raw, can, view, HitMass.original_eval, canon_eval, canonInput]
      exact (R16CanonReduction.erase_proof (eval H P).2.proof n).symm
  have vcan : RawCutWordsFromRunExecutableBin.ValidPrefix can := by
    intro n hn
    simpa only [can, view, HitMass.original_eval, AspisR33.Run.input] using valid n (by omega)
  have vout : RawCutWordsFromRunExecutableBin.ValidPrefix out := by
    intro n hn
    rw [FinalDecoding.exp_output]
    change LiteralTranscript.valid n (CanonicalCutEnrichedTranscript.enrichMessage _ _)
    have hv := valid n (by omega)
    change LiteralTranscript.valid n ((eval H (canon P)).2.proof n) at hv
    generalize (eval H (canon P)).2.proof n = m at hv ⊢
    unfold LiteralTranscript.valid at hv
    split at hv <;> simp_all [CanonicalCutEnrichedTranscript.enrichMessage, LiteralTranscript.valid]
  rw [wraw, RawCutWordsFromRunExecutableBin.wordsFromRun_eq_buildWords D can vcan,
    RawCutWordsFromRunExecutableBin.wordsFromRun_eq_buildWords D out vout]
  exact (CleanFacts.words_recorded D P H).symm

/-- Original and NEW extraction agree for EVERY private coin tape on accepted
runs. No private coins, old log entries or rejected-call reads are discarded. -/
theorem original_projected_extract (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (accepted : (eval H (HitMass.original D dV_aspisR33 P)).2.2 = true)
    (c : GSConcreteByteDecoderBank.RawCoins) :
    RawRecordedPublicSpendExtractorBin.extract
        (view (eval H (HitMass.original D dV_aspisR33 P))) c =
      RawRecordedPublicSpendExtractorBin.extract (eval H (AspisR33.exp D P)) c := by
  apply extract_of_words_eq
  · rw [FinalDecoding.exp_output, HitMass.original_eval, canon_eval]
    rfl
  · exact original_projected_words D P H accepted

/-- The exact RR FreshKS event implies the NEW accepted extraction-failure
event, on the same private coins. The root-fresh conjunct stays on RR's run. -/
theorem freshKS_transport (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (produced : Run → List State)
    (H : Bytes → State) (c : HonestIdeal.Coins)
    (fresh : RootSplit.FreshKS produced
      (eval H (AspisRR.experiment D dV_aspisR33 P)) c) :
    (eval H (AspisR33.exp D (forgeryProver P))).2.2 = true ∧
      RawRecordedPublicSpendExtractorBin.extract
        (eval H (AspisR33.exp D (forgeryProver P))) c = none := by
  have accept : (eval H (HitMass.original D dV_aspisR33 (forgeryProver P))).2.2 = true := by
    have h := congrArg (fun v : RawCutProverCompiler.RunView => v.2.2) (original_view D dV_aspisR33 P H)
    exact h.symm.trans fresh.1.1
  refine ⟨(original_projected_accept D _ H).trans accept, ?_⟩
  rw [← original_projected_extract D _ H accept c, ← original_view]
  exact fresh.1.2

#check @freshKS_transport
#print axioms original_view
#print axioms canonical_original
#print axioms original_projected_accept
#print axioms original_projected_words
#print axioms original_projected_extract
#print axioms freshKS_transport
end AspisRR.Round34
end
