import AspisRRSalt152End

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt152
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt149 AspisRR.RoundSalt151

/-- The complete actual END Run is retained exactly, including every honest,
adversary and terminal read. Diagnostics append only after that run. -/
theorem end_prefix_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (endObservation D s m k post dec)).2.2 = eval H (localEnd D s m post dec) ∧
    (eval H (endObservation D s m k post dec)).1 =
      (eval H (localEnd D s m post dec)).1 ++
        (eval H (forcedBuild D m.val (tapeOf s m.val) k.val)).1 := by
  simp only [endObservation,localEnd,AspisRR.experiment,eval_bind,
    Round87.capture_eval,eval,List.nil_append,List.append_nil,List.append_assoc]
  exact ⟨True.intro,True.intro⟩

/-- At the first call this is the corrected orderedEnd itself, rather than
the legacy sampler-then-code campaign. The submission program is arbitrary. -/
theorem local_end_one {Private : Type} (D : OrderedData Private)
    (s : Fin (8*1) → NZ) (post : Reply → Program Bytes State Input)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    eval H (localEnd D s (0 : Fin 1) post dec) =
      eval H (orderedEnd D s (.call (fun r => .submit (post r))) dec) := by
  simp only [localEnd,orderedEnd,campaign,AspisRR.experiment,eval_bind,
    Round87.capture_eval,eval,localOutcome,List.append_nil]
  rfl

#print axioms end_prefix_at
#print axioms local_end_one
end AspisRR.RoundSalt152
end
