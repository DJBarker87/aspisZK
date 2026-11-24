import AspisRR266Selected

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round270
open FS AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.VisitTrace AspisRR.Round226 AspisRR.RoundKS2

/-- The complete zero-submission trace can have a trailing adversary read. -/
theorem trailing_read_shape (tape : Nat → State)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (a : Bytes) :
    (run H (genNK tape (.ask a (fun _ => .stop)) D)).1 = [(a, H a)] ∧
    (run H (genNK tape (.ask a (fun _ => .stop)) D)).2.1.subs = [] := by
  simp [genNK, gameNK, run]

/-- A zero-submission campaign may still issue an oracle query. -/
theorem trailing_read_not_in_ks_campaign (tape : Nat → State)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (H : Bytes → State) (a : Bytes) :
    (run H (genNK tape (.ask a (fun _ => .stop)) D)).1 ≠
      (eval H (camp D d A 0 [] [])).1 := by
  simp [genNK, gameNK, run, camp, eval]

#print axioms trailing_read_shape
#print axioms trailing_read_not_in_ks_campaign
end AspisRR.Round270
end
