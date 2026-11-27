import AspisRR35SnapshotOrigins

/-! Recover the exact enriched final transcript by replaying public reads in
the recorded complete log. The observer is a function of the snapshot, not H. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round35
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33 CanonicalCutEnrichedTranscript AspisRR.VisitTrace
variable {Tape : Type}
attribute [local irreducible] transcriptR33

/-- Collect the actual causal row transcript without an oracle-valued input. -/
def collectRows (D : LiteralByteProtocol.Decoder) (P : Prover) :
    Program Bytes State (Input × LiteralTranscript.Prefix) :=
  bind (canon P) fun i =>
    bind (rowsR33 (pr D) i.stored i.proof 40 0 ⟨i.statement,[]⟩) fun tr => .done (i,tr)

theorem collect_trace (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (collectRows D P)).1 = (eval H (ChargePrefix.base D P)).1 := by
  simp only [collectRows, ChargePrefix.base, HitMass.original_eval, eval_bind,
    HitMass.verifier, Decision.verifier, ChargePrefix.pureDecision, eval, List.append_nil]

theorem collect_output (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (collectRows D P)).2 =
      ((eval H (canon P)).2,
        transcriptR33 (pr D) (eval H (canon P)).2.stored H
          (eval H (canon P)).2.statement (eval H (canon P)).2.proof 40) := by
  have rows := congrArg Prod.snd (rows_eval (pr D) (eval H (canon P)).2.stored H
    (eval H (canon P)).2.statement (eval H (canon P)).2.proof 40 0)
  have start : transcriptR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement (eval H (canon P)).2.proof 0 =
        ⟨(eval H (canon P)).2.statement,[]⟩ := by simp only [transcriptR33]
  simp only [start, Nat.zero_add] at rows
  simp only [collectRows, eval_bind, eval]
  rw [rows]

/-- Reconstruct the enriched transcript from the collected input and log. -/
def recordedWhole (D : LiteralByteProtocol.Decoder) (P : Prover) :
    Program Bytes State (List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :=
  bind (OracleProgramRecording.record (collectRows D P)) fun r =>
    let v : RawCutProverCompiler.RunView := (r.1,((r.2.1.statement,r.2.1.proof),true))
    .done (enrichPrefix (BinCompiledRunWordStability.wordsFromRun D v) r.2.2).rounds

theorem recorded_trace (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (eval H (recordedWhole D P)).1 = (eval H (ChargePrefix.charged D P)).1 := by
  simp only [recordedWhole, eval_bind, OracleProgramRecording.eval_record, eval,
    List.append_nil, ChargePrefix.charged_eval, collect_trace]

theorem recorded_output (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (o : AspisRR.Outcome × Bool) :
    (eval H (recordedWhole D P)).2 = Round34.finalWholeAt D P H o := by
  simp only [recordedWhole, eval_bind, OracleProgramRecording.eval_record, eval]
  rw [collect_trace, collect_output]
  unfold Round34.finalWholeAt
  rw [ChargePrefix.charged_eval, ChargePrefix.base_eval]
  rw [transcript_enrich]

/-- Public complete-log observer; no private execution is re-sampled. -/
def exactWhole (D : LiteralByteProtocol.Decoder) (P : Prover) : SnapshotWhole Tape :=
  fun s => (eval (OracleProgramReplay.oracleOf s.log) (recordedWhole D P)).2

/-- Exact identity at the actual original RR run. This supplies the observer
needed by the snapshot origin bounds, without output-only factorisation. -/
theorem exactWhole_at (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State) :
    exactWhole D (Round34.forgeryProver P) (snapshot H T) =
      Round34.finalWholeAt D (Round34.forgeryProver P) H (run H T).2.1 := by
  unfold exactWhole
  have logs := congrArg Prod.fst (Round34.original_view D dV_aspisR33 P H)
  change (eval H (AspisRR.experiment D dV_aspisR33 P)).1 =
    (eval H (HitMass.original D dV_aspisR33 (Round34.forgeryProver P))).1 at logs
  have trace := congrArg Prod.fst (run_projection H T)
  rw [same, logs] at trace
  have replay := OracleProgramReplay.eval_oracleOf H
    (recordedWhole D (Round34.forgeryProver P)) (snapshot H T).log
    (by rw [show (snapshot H T).log = (run H T).1 from rfl, trace]; exact FS.eval_consistent H _)
    (by
      intro a ha
      rw [recorded_trace] at ha
      obtain ⟨tail,ht⟩ := Round34.row_prefix_original D (Round34.forgeryProver P) H
      rw [Round32.rowCampaign_trace] at ht
      rw [show (snapshot H T).log = (run H T).1 from rfl, trace, ht, List.map_append]
      exact List.mem_append_left _ ha)
  rw [replay]
  exact recorded_output D _ H _

/-- Exact final attachment used by the four-origin partition, now as a
single observable on the completed snapshot, with the same statement. -/
theorem classifier_at (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State) :
    FinalTranscriptClassifier.attached (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (ChargePrefix.charged D (Round34.forgeryProver P))).2.1.1
      (Round34.finalWholeAt D (Round34.forgeryProver P) H (run H T).2.1) =
    FinalClassifier (fun _ => exactWhole D (Round34.forgeryProver P) (snapshot H T))
      (snapshot H T).output := by
  unfold FinalClassifier
  rw [exactWhole_at D P T same H]
  have out := congrArg Prod.snd (run_projection H T)
  change (run H T).2.1 = (eval H (erase T)).2 at out
  rw [same] at out
  congr 1
  simp only [snapshot, out, AspisRR.experiment, eval_bind, eval,
    ChargePrefix.charged_eval, ChargePrefix.base_eval, canon_eval,
    Round34.forgeryProver, canonInput, List.append_nil]

/-- The exact Round34 prefix hit reaches the repaired origin partition on
one observable, with the actual final statement and enriched transcript. -/
theorem exact_prefix_origins (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State AspisRR.Outcome) (T : Trace Tape (AspisRR.Outcome × Bool))
    (same : erase T = AspisRR.experiment D dV_aspisR33 P) (H : Bytes → State)
    (hit : Round34.AttachedPrefixAt D (Round34.forgeryProver P) H) :
    let s := snapshot H T
    let whole : FinalWhole := fun _ => exactWhole D (Round34.forgeryProver P) s
    FinalOriginHit .adversary whole s ∨ FinalOriginHit .sampler whole s ∨
      FinalOriginHit .simulator whole s ∨ FinalOriginHit .verifier whole s := by
  have split := attached_prefix_four_origins D P T same H hit
  dsimp only at split
  have cls := classifier_at D P T same H
  dsimp only [Round34.finalWholeAt] at cls split
  rw [cls] at split
  exact split

#print axioms exact_prefix_origins
#check @exact_prefix_origins
#print axioms classifier_at
#check @classifier_at
#print axioms collect_trace
#print axioms collect_output
#print axioms recorded_trace
#print axioms recorded_output
#print axioms exactWhole_at
#check @exactWhole_at
end AspisRR.Round35
end
