import AspisR33Experiment
import RawRecordedPublicSpendExtractorCompletenessBin

/-! R33 phase 2b: ignored submitted slot through recording and extraction.
Model only, deployed packed `verify_hooked`, two-fold schedule; the external
certificate path and one-fold variant excluded. The returned submitted proof
can still differ at 33; the extractor's actual public and recovered words do not. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open FS FS2
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
attribute [local irreducible] transcriptR33 LiteralByteSampler.samp
  RawCutWordsFromRunExecutableBin.extractFromRun GSByteJointSpendExtractor.extract

/-- No constraint on slot 33, its constructor, or the prover's oracle queries. -/
def SameInput33 (i j : Input) : Prop :=
  i.stored = j.stored ∧ i.statement = j.statement ∧ ∀ n, n ≠ 33 → i.proof n = j.proof n

def SameView33 (v v' : RawCutProverCompiler.RunView) : Prop :=
  v.1 = v'.1 ∧ v.2.1.1 = v'.2.1.1 ∧
    (∀ n, n ≠ 33 → v.2.1.2 n = v'.2.1.2 n) ∧ v.2.2 = v'.2.2

theorem r1_chain_ignore33 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (hpf : ∀ i, i ≠ 33 → pf i = pf' i) (n : Nat) (hn : n < 33) :
    (LiteralByteProtocol.protocol D).chain H pub pf n =
      (LiteralByteProtocol.protocol D).chain H pub pf' n := by
  have hfirst (p : LiteralByteProtocol.Proof) : chainR33 (pr D) [] H pub p n =
      (LiteralByteProtocol.protocol D).chain H pub p n := by
    simpa only [pr, AspisRows40.Protocol.protocol] using
      chain_first33 D (AspisRows40.Protocol.protocol D).extract [] H pub p n hn
  rw [← hfirst pf, ← hfirst pf']
  unfold chainR33
  rw [transcript_ignore33 D [] H pub pf pf' hpf]
  dsimp only
  exact congrArg ((pr D).samp n _) (message_ignore33 D
    (AspisRows40.Protocol.protocol D).extract [] pf pf' hpf n _)

theorem builder_congr (D : LiteralByteProtocol.Decoder) (v v' : RawCutProverCompiler.RunView)
    (h : SameView33 v v') :
    BinCompiledRunWordStability.wordsFromRun D v = BinCompiledRunWordStability.wordsFromRun D v' := by
  have frames (n : Nat) (hn : n < 33) :
      RawCutWordsFromView.frameFromView D v n = RawCutWordsFromView.frameFromView D v' n := by
    unfold RawCutWordsFromView.frameFromView RawCutWordsFromView.frame
    rw [h.1, h.2.1, r1_chain_ignore33 D _ _ _ _ h.2.2.1 n hn]
  unfold BinCompiledRunWordStability.wordsFromRun
  rw [frames 0 (by decide), frames 2 (by decide), frames 30 (by decide), h.1]

/-- The executable commitment-cut replay also never inspects submitted 33. -/
theorem extractor_words_congr (v v' : RawCutProverCompiler.RunView) (h : SameView33 v v') :
    RawCutWordsFromRunExecutableBin.wordsFromRun v = RawCutWordsFromRunExecutableBin.wordsFromRun v' := by
  have states (H : Bytes → State) (n : Nat) (hn : n ≤ 33) :
      RawCommitmentFrameReplay.stateBefore H v.2.1.1 v.2.1.2 n =
        RawCommitmentFrameReplay.stateBefore H v'.2.1.1 v'.2.1.2 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [RawCommitmentFrameReplay.stateBefore]
      rw [ih (by omega), h.2.1, h.2.2.1 n (by omega)]
  have frames (n : Nat) (hn : n < 33) :
      RawCommitmentFrameReplay.frameFromView v n = RawCommitmentFrameReplay.frameFromView v' n := by
    unfold RawCommitmentFrameReplay.frameFromView RawCommitmentFrameReplay.frame
    rw [h.1, states _ n (by omega), h.2.1, h.2.2.1 n (by omega)]
  unfold RawCutWordsFromRunExecutableBin.wordsFromRun
  rw [frames 0 (by decide), frames 2 (by decide), frames 30 (by decide), h.1]

/-- Exactly the public parser input and the two fixed word arguments consumed
by the extractor are invariant, for every recorded view satisfying SameView33. -/
theorem extractor_input_congr (v v' : RawCutProverCompiler.RunView) (h : SameView33 v v') :
    v.2.1.1 = v'.2.1.1 ∧
    RawCutWordsFromRunExecutableBin.initialWordsFromRun v =
      RawCutWordsFromRunExecutableBin.initialWordsFromRun v' ∧
    RawCutWordsFromRunExecutableBin.finalWordFromRun v =
      RawCutWordsFromRunExecutableBin.finalWordFromRun v' := by
  have hw := extractor_words_congr v v' h
  refine ⟨h.2.1, ?_, ?_⟩
  · unfold RawCutWordsFromRunExecutableBin.initialWordsFromRun
    rw [hw]
  · unfold RawCutWordsFromRunExecutableBin.finalWordFromRun
    rw [hw]

theorem verifier_input_congr (D : LiteralByteProtocol.Decoder) (d : Decision)
    (i j : Input) (h : SameInput33 i j) : HitMass.verifier D d i = HitMass.verifier D d j := by
  unfold HitMass.verifier
  rw [h.1, h.2.1]
  exact Decision.verifier_ignore33 D j.stored (d j.stored) j.statement i.proof j.proof h.2.2

/-- A relational law for arbitrary oracle-program provers; equal original
oracle traces plus an arbitrary slot-33 replacement preserve the full run law. -/
theorem original_ignore33 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P P' : Prover) (H : Bytes → State)
    (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    SameView33 (view (eval H (HitMass.original D d P)))
      (view (eval H (HitMass.original D d P'))) := by
  rw [HitMass.original_eval, HitMass.original_eval]
  have hv := congrArg (eval H) (verifier_input_congr D d _ _ hi)
  exact ⟨by simp only [view, ht, hv], hi.2.1, hi.2.2, by simp only [view, hv]⟩

theorem recorded_ignore33 (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P P' : Prover) (H : Bytes → State)
    (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    SameView33 (view (eval H (HitMass.annotated D d P)))
      (view (eval H (HitMass.annotated D d P'))) := by
  have ho := original_ignore33 D d P P' H ht hi
  have hw := builder_congr D _ _ ho
  have hs : SameInput33 (eval H (HitMass.original D d P)).2.1
      (eval H (HitMass.original D d P')).2.1 := by
    simpa only [HitMass.original_eval] using hi
  have hv := congrArg (eval H) (verifier_input_congr D d _ _ hs)
  change SameView33 (view (eval H (HitMass.recorded D d _ P)))
    (view (eval H (HitMass.recorded D d _ P')))
  rw [HitMass.recorded_eval, HitMass.recorded_eval]
  dsimp only [SameView33, view] at ho
  refine ⟨by change _ ++ _ = _ ++ _; rw [ho.1, hv], ho.2.1, ?_, ho.2.2.2⟩
  intro n hn
  change CanonicalCutEnrichedTranscript.enrichMessage _ _ =
    CanonicalCutEnrichedTranscript.enrichMessage _ _
  rw [hw, ho.2.2.1 n hn]

/-- Whole experiment: same trace and acceptance, same submitted output off 33.
The output carrier itself still retains the unused submitted slot. -/
theorem exp_ignore33 (D : LiteralByteProtocol.Decoder) (P P' : Prover) (H : Bytes → State)
    (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    SameView33 (eval H (exp D P)) (eval H (exp D P')) := by
  have hc : SameInput33 (eval H (canon P)).2 (eval H (canon P')).2 := by
    rw [canon_eval, canon_eval]
    exact ⟨hi.1, hi.2.1, fun n hn => congrArg (R16CanonReduction.message n) (hi.2.2 n hn)⟩
  have hct : (eval H (canon P)).1 = (eval H (canon P')).1 := by
    rw [canon_eval, canon_eval]; exact ht
  have h := recorded_ignore33 D dV_aspisR33 (canon P) (canon P') H hct hc
  simpa only [exp, HitMass.projected, eval_bind, eval, List.append_nil, view] using h

theorem exp_extractor_input_ignore33 (D : LiteralByteProtocol.Decoder) (P P' : Prover)
    (H : Bytes → State) (ht : (eval H P).1 = (eval H P').1)
    (hi : SameInput33 (eval H P).2 (eval H P').2) :
    (eval H (exp D P)).2.1.1 = (eval H (exp D P')).2.1.1 ∧
    RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D P')) ∧
    RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D P')) :=
  extractor_input_congr _ _ (exp_ignore33 D P P' H ht hi)

/-- Pure postprocessing of an arbitrary prover output; no oracle call is added. -/
def replaceSlot33 (m : LiteralTranscript.Message) (P : Prover) : Prover :=
  bind P fun i => .done { i with proof := fun n => if n = 33 then m else i.proof n }

theorem exp_replaceSlot33 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (m : LiteralTranscript.Message) (H : Bytes → State) :
    SameView33 (eval H (exp D P)) (eval H (exp D (replaceSlot33 m P))) := by
  apply exp_ignore33
  · simp only [replaceSlot33, eval_bind, eval, List.append_nil]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [replaceSlot33, eval_bind, eval]
    · simp only [replaceSlot33, eval_bind, eval]
    · intro n hn
      simp only [replaceSlot33, eval_bind, eval, if_neg hn]

/-- Unconditional all-prover version for the actual extractor inputs. -/
theorem exp_replaceSlot33_extractor (D : LiteralByteProtocol.Decoder) (P : Prover)
    (m : LiteralTranscript.Message) (H : Bytes → State) :
    (eval H (exp D P)).2.1.1 = (eval H (exp D (replaceSlot33 m P))).2.1.1 ∧
    RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.initialWordsFromRun (eval H (exp D (replaceSlot33 m P))) ∧
    RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D P)) =
      RawCutWordsFromRunExecutableBin.finalWordFromRun (eval H (exp D (replaceSlot33 m P))) :=
  extractor_input_congr _ _ (exp_replaceSlot33 D P m H)

#print axioms exp_replaceSlot33
#print axioms exp_replaceSlot33_extractor
#print axioms builder_congr
#print axioms extractor_words_congr
#print axioms extractor_input_congr
#print axioms original_ignore33
#print axioms recorded_ignore33
#print axioms exp_ignore33
#print axioms exp_extractor_input_ignore33
end AspisR33
end
