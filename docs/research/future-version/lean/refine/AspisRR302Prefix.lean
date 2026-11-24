import AspisRR302Final

/-! The complete campaign log is an ordered prefix of the model run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round302
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round297

/-- The full KS campaign log, with occurrence order and answers, prefixes genNK. -/
theorem campaign_log_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ tail, (run H (genNK tape C D)).1 =
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).1 ++ tail := by
  cases k with
  | zero =>
    exact ⟨(run H (genNK tape C D)).1, by simp [RoundKS2.camp, eval]⟩
  | succ k =>
    obtain ⟨r, hr⟩ := camp_last_log D AspisR33.dV_aspisR33 (prodNK tape C D fallback) H k [] []
    obtain ⟨L, inp, verdict, tail, hc, hp, _⟩ :=
      Round301.campaign_entry_prefix tape C D fallback H k (by omega)
    simp only [List.nil_append] at hr
    rw [hc] at hr
    have he : L = (eval H (RoundKS2.camp D AspisR33.dV_aspisR33
      (prodNK tape C D fallback) (k+1) [] [])).1 := by
      exact congrArg Prod.fst (Option.some.inj hr)
    exact ⟨tail, he ▸ hp⟩

/-- The corresponding answer sequence is the same prefix, including repeats. -/
theorem campaign_answer_prefix {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ tail, ((run H (genNK tape C D)).1.map Prod.snd) =
      ((eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).1.map Prod.snd) ++ tail := by
  obtain ⟨tail, h⟩ := campaign_log_prefix tape C D fallback H
  exact ⟨tail.map Prod.snd, by rw [h, List.map_append]⟩

#print axioms campaign_log_prefix
#print axioms campaign_answer_prefix
end AspisRR.Round302
end
