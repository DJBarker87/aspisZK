import AspisRRKS108Frames

/-! An adversary can prequery a chosen frame without changing the verifier result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS109
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisR33 AspisR33.Run AspisRR.RoundKS14

def prequery (a : Bytes) (i : Input) : Prover := .ask a (fun _ => .done i)

theorem prequery_preserves (D : LiteralByteProtocol.Decoder) (d : Decision)
    (H : Bytes → State) (i : Input) (a : Bytes) :
    (eval H (HitMass.original D d (prequery a i))).1 =
      (a, H a) :: (eval H (HitMass.verifier D d i)).1 ∧
    (eval H (HitMass.original D d (prequery a i))).2.2 =
      (eval H (HitMass.verifier D d i)).2 := by
  rw [HitMass.original_eval]
  simp [prequery, eval]

theorem accepted_prequery_frame (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (row : Nat) (hrow : row < 40)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ (a : Bytes) (P' : Prover),
      firstCell (chainR33 (pr D) (input P' H).stored H
        (input P' H).statement (input P' H).proof row) = some a ∧
      (eval H P').1 = [(a,H a)] ∧
      (eval H (HitMass.original D (decision separatedNode) P')).2.2 = true := by
  obtain ⟨a,hframe,_⟩ := AspisRR.RoundKS105.actual_frame_exists40 separatedNode D P H row hrow
  let P' := prequery a (input P H)
  refine ⟨a,P',?_,?_,?_⟩
  · simpa [P',prequery,input,eval] using hframe
  · simp [P',prequery,eval]
  · have hs := (prequery_preserves D (decision separatedNode) H (input P H) a).2
    change (eval H (HitMass.original D (decision separatedNode) (prequery a (input P H)))).2.2 = true
    rw [hs]
    rw [HitMass.original_eval] at ha
    exact ha

#print axioms prequery_preserves
#print axioms accepted_prequery_frame
end AspisRR.RoundKS109
end
