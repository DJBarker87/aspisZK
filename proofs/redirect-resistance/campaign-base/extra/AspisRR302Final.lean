import AspisRR301Prefix

/-! The final recorded campaign boundary contains the complete ordered read log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round302
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4

/-- The last campaign entry contains the initial log followed by every read. -/
theorem camp_last_log (D : LiteralByteProtocol.Decoder) (d : Decision)
    (A : AspisRR.RoundKS2.Adv) (H : Bytes → State) :
    ∀ n (L : List (Bytes × State)) (h : List (Input × Bool)),
      ∃ r, (eval H (AspisRR.RoundKS2.camp D d A (n+1) L h)).2[n]? =
        some (L ++ (eval H (AspisRR.RoundKS2.camp D d A (n+1) L h)).1, r) := by
  intro n
  induction n with
  | zero =>
    intro L h
    simp only [AspisRR.RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
      eval, List.append_nil, List.getElem?_cons_zero]
    exact ⟨_, rfl⟩
  | succ n ih =>
    intro L h
    obtain ⟨r, hr⟩ := ih (L ++ (eval H (AspisR33.HitMass.original D d (A L h))).1)
      (h ++ [(eval H (AspisR33.HitMass.original D d (A L h))).2])
    refine ⟨r, ?_⟩
    simp only [AspisRR.RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
      eval, List.append_nil, List.getElem?_cons_succ]
    simp only [AspisRR.RoundKS2.camp, eval_bind, OracleProgramRecording.eval_record,
      eval, List.append_nil] at hr
    simpa only [List.append_assoc] using hr

#print axioms camp_last_log
end AspisRR.Round302
end
