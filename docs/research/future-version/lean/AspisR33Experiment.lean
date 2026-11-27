import AspisR33Execution

/-! R33 phase 2b recorded causal experiment, model only. Deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variant excluded. No hit weighting, follow, FailureBound or top theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.HitMass
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisV8PairedCommitment

/-- Copy of `OraclePortStoredExperimentC4.verifier` with the 40-row verifier. -/
def verifier (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input) :
    Program Bytes State Bool :=
  AspisR33.Decision.verifier D i.stored (d i.stored) i.statement i.proof

def original (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :
    Program Bytes State (Input × Bool) :=
  bind P fun i => bind (verifier D d i) fun ok => .done (i,ok)

def compiled (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) :
    Prover :=
  bind (OracleProgramRecording.record (original D d P)) fun v =>
    .done (enrich (build (view v)) v.2.1)

def recorded (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words) (P : Prover) :=
  original D d (compiled D d build P)

/-- Copy of `OraclePortStoredAdmissionC4.annotated`. -/
abbrev annotated (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :=
  recorded D d (BinCompiledRunWordStability.wordsFromRun D) P

/-- Copy of `OraclePortFrozen2Consumer.projected`, with the decision a parameter. -/
def projected (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment :=
  bind (annotated D d (canon P)) fun v => .done ((v.1.statement,v.1.proof),v.2)

theorem original_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    eval H (original D d P) =
      ((eval H P).1 ++ (eval H (verifier D d (eval H P).2)).1,
        ((eval H P).2,(eval H (verifier D d (eval H P).2)).2)) := by
  simp only [original,eval_bind,eval,List.append_nil]

theorem compiled_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    eval H (compiled D d build P) =
      let v := eval H (original D d P)
      (v.1,enrich (build (view v)) v.2.1) := by
  simp only [compiled,eval_bind,OracleProgramRecording.eval_record,eval,List.append_nil]

/-- The full trace begins with the trace of the first (recorded) run. -/
theorem projected_trace (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    ∃ tail, (eval H (projected D d P)).1 = (eval H (original D d (canon P))).1 ++ tail := by
  refine ⟨(eval H (verifier D d (eval H (compiled D d
    (BinCompiledRunWordStability.wordsFromRun D) (canon P))).2)).1, ?_⟩
  simp only [projected, annotated, recorded, eval_bind, eval, List.append_nil]
  rw [original_eval, compiled_eval]


theorem verifier_enrich (D : LiteralByteProtocol.Decoder) (d : Decision)
    (w : CanonicalCutEnrichedTranscript.Words) (i : Input) :
    verifier D d (enrich w i) = verifier D d i :=
  AspisR33.Decision.verifier_enrich D i.stored (d i.stored) w i.statement i.proof

theorem recorded_eval (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    eval H (recorded D d build P) =
      let v := eval H (original D d P)
      (v.1 ++ (eval H (verifier D d v.2.1)).1,
        (enrich (build (view v)) v.2.1, v.2.2)) := by
  rw [recorded, original_eval, compiled_eval]
  dsimp only
  rw [verifier_enrich]
  have same : (eval H (verifier D d (eval H (original D d P)).2.1)).2 =
      (eval H (original D d P)).2.2 := by rw [original_eval]
  rw [same]

theorem first_reads (D : LiteralByteProtocol.Decoder) (d : Decision)
    (build : RawCutProverCompiler.RunView → CanonicalCutEnrichedTranscript.Words)
    (P : Prover) (H : Bytes → State) :
    firstReads emptyTable (eval H (recorded D d build P)).1 =
      firstReads emptyTable (eval H (original D d P)).1 := by
  rw [recorded_eval, original_eval]
  exact OracleProgramRecording.firstReads_repeat_suffix _ _
end AspisR33.HitMass

namespace AspisR33
open FS FS2
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4 OraclePortCompactDraft OraclePortSelectedDraft
open AspisFuture.StageD
attribute [local irreducible] transcriptR33
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8PairedCommitment

def exp (D : LiteralByteProtocol.Decoder) (P : Prover) :
    RawRecordedOracleExtractionMassBin.Experiment := HitMass.projected D dV_aspisR33 P

theorem verifier_issued (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    (eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).1.length ≤ 1111 := by
  simp only [Decision.verifier, eval_bind, List.length_append]
  exact Nat.add_le_add (transcript_budget D _ s H pub pf) (decision_budgetSR33 s H _ _)

theorem original_length (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (Q : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    (eval H (HitMass.original D dV_aspisR33 P)).1.length ≤ Q+1111 := by
  rw [HitMass.original_eval, List.length_append]
  exact Nat.add_le_add (hq H) (verifier_issued D _ H _ _)

/-- Repeat execution adds no distinct first reads. The collision size stays Q+1111. -/
theorem projected_first_reads (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) (H : Bytes → State) :
    firstReads emptyTable (eval H (exp D P)).1 ≤ Q+1111 := by
  unfold exp HitMass.projected
  simp only [eval_bind, eval, List.append_nil]
  rw [HitMass.annotated, HitMass.first_reads]
  apply (AspisRec40.CallBudget.firstReads_le_length _ _).trans
  apply original_length D (canon P) H Q
  intro H'
  rw [canon_eval]
  exact hq H'

/-- Read failure still forces rejection with the strengthened decision. -/
theorem fallback_rejectsR33 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (hf : read33 s (transcriptR33 (pr D) s H pub pf 33) = none) :
    (eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).2 = false := by
  apply Bool.eq_false_iff.mpr
  intro ha
  rw [Decision.verifier_eval] at ha
  obtain ⟨_, _, p, q, i, hp, hq, _, hi, _⟩ := accepted_detailsSR33 _ _ _ H ha
  have hread := read33Bytes_of_input s _ p q i hp hq hi
  change read33 s (transcriptR33 (pr D) s H pub pf 40) = _ at hread
  rw [read33_end, hf] at hread
  contradiction

/-- The accepted decision's own parsed values supply the literal row-33 bytes.
This uses typed agreement, not a hypothesis about the prover's slot or queries. -/
theorem accepted_derived33 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (p : OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (i : RecordedBinaryExperimentBin.SourceInputs)
    (hp : AspisOneTx.parseReachedS s
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf 40)) = some p)
    (hq : queries (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf 40))) = some q)
    (hi : OraclePortStoredDecisionDraftC4.input p q (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf 40))) = some i) :
    ∃ c, (transcriptR33 (pr D) s H pub pf 40).rounds[33]? =
      some (claimsMessage (i.data.p1.eval i.data.alpha1)
        (rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data q)), c) := by
  have parsed := AspisOneTx.parsedS s _ p hp
  have hr := (read33Bytes_typed_agreement s _ p q i parsed.1 parsed.2.2.1 hq hi).1
  change read33 s (transcriptR33 (pr D) s H pub pf 40) = _ at hr
  rw [read33_end] at hr
  refine ⟨(eval H (chainR33 (pr D) s H pub pf 33).toProgram).2, ?_⟩
  rw [transcript_index D s H pub pf 40 33 (by decide)]
  rw [message_33, derived33_success s _ _ _ hr]

#print axioms HitMass.original_eval
#print axioms HitMass.compiled_eval
#print axioms HitMass.projected_trace
#print axioms HitMass.verifier_enrich
#print axioms HitMass.recorded_eval
#print axioms HitMass.first_reads
#print axioms verifier_issued
#print axioms original_length
#print axioms projected_first_reads
#print axioms fallback_rejectsR33
#print axioms accepted_derived33
end AspisR33
end
