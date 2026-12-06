import AspisR33FinalBridgeStatement
import AspisR33Experiment
import RawBoundedProgram

/-! R33 phase 2c address run and actual prover-prefix correspondence. Model
only: deployed packed `verify_hooked`, two-fold schedule; `verify_with_certificate`
and one-fold variants are excluded. Prior queries are retained exactly. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalRun
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

abbrev L := SelectedTranscriptParams.L
abbrev p := SelectedTranscriptParams.params
abbrev hD := AspisRec40.FinalLegacy.hD

/-- Address proof, a pointwise mathematical view of the effective proof. -/
abbrev addressProof (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) :=
  LiteralLegacyRun.proof (effectiveProof D stored H pub pf)

/-- The old arbitrary-payload address run instantiated pointwise. -/
def trace {W : Type} (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W)
    (decision : UnifiedSampler.Prefix LiteralTranscript.BytesMessage AspisWideTower.WideExact L →
      TranscriptView.Message LiteralTranscript.BytesMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (prior : List (Addr L × State)) :=
  AspisRec40.FinalRun.trace p hD extract decision (fun a => H a.toBytes) pub
    (addressProof D stored H pub pf).1 (addressProof D stored H pub pf).2 prior

theorem restricted_trace_eq40 {W : Type} (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (draw : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (extract : UnifiedSampler.Public L → Table (Addr L) State → Option W)
    (decision : UnifiedSampler.Prefix LiteralTranscript.BytesMessage AspisWideTower.WideExact L →
      TranscriptView.Message LiteralTranscript.BytesMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (hv : FinalLegacy.Valid40 pf) (prior : List (Bytes × State)) :
    RawBoundedTrace.trace L (FinalBridgeStatement.rawTrace40 D stored draw H pub pf prior) =
      trace D stored extract decision H pub pf (RawBoundedTrace.trace L prior) := by
  unfold FinalBridgeStatement.rawTrace40 trace AspisRec40.FinalRun.trace
  rw [RawBoundedProgram.trace_append, FinalLegacy.restricted_trace_eq40 D stored draw
    extract decision H pub pf hv]

/-- The actual causal experiment's row prefix, including the entire actual
prover trace. This is not an executable effective-proof transformation. -/
def proverPrefix (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) : List (Bytes × State) :=
  let i := (eval H P).2
  FinalBridgeStatement.rawTrace40 D i.stored (fun _ _ => true) H i.statement i.proof (eval H P).1

theorem original_split (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) :
    ∃ terminal, (eval H (HitMass.original D dV_aspisR33 P)).1 = proverPrefix D P H ++ terminal := by
  rw [HitMass.original_eval]
  unfold proverPrefix FinalBridgeStatement.rawTrace40 Starts.verifier
  dsimp only
  rw [eval_bind]
  change ∃ terminal, (eval H P).1 ++
    (eval H (Decision.verifier D (eval H P).2.stored (dV_aspisR33 (eval H P).2.stored)
      (eval H P).2.statement (eval H P).2.proof)).1 = _
  rw [Decision.verifier, eval_bind]
  simp only [eval, List.append_nil]
  exact ⟨_, (List.append_assoc ..).symm⟩

theorem exp_prefix (D : LiteralByteProtocol.Decoder) (P : OraclePortStoredExperimentC4.Prover)
    (H : Bytes → State) :
    ∃ tail, (eval H (exp D P)).1 =
      proverPrefix D (OraclePortStoredAdmissionC4.canon P) H ++ tail := by
  obtain ⟨suffix, hr⟩ := HitMass.projected_trace D dV_aspisR33 P H
  obtain ⟨terminal, ht⟩ := original_split D (OraclePortStoredAdmissionC4.canon P) H
  exact ⟨terminal ++ suffix, by rw [exp, hr, ht, List.append_assoc]⟩

#print axioms restricted_trace_eq40
#print axioms original_split
#print axioms exp_prefix
end AspisR33.FinalRun
end
