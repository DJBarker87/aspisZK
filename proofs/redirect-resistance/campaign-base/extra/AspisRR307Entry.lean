import AspisRR306Fresh

/-! The indexed campaign record for a selected block. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round307
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round297

/-- The selected block's record has the index given by preceding submission blocks. -/
theorem selected_block_record (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) :
    ((pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec)[(pre.filter KBlk.isSub).length]? = some (inp, ok) := by
  have hc : (pre.filterMap KBlk.subRec).length = (pre.filter KBlk.isSub).length := by
    induction pre with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  rw [← hc]
  simp [List.filterMap_append]

/-- A selected genNK block and its campaign entry have the same input and verdict. -/
theorem campaign_selected_record {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (hs : (run H (genNK tape C D)).2.1.subs =
      (pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec)
    (hi : (pre.filter KBlk.isSub).length < k) :
    ∃ log tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        k [] [])).2[(pre.filter KBlk.isSub).length]? = some (log, (inp, ok)) ∧
      (run H (genNK tape C D)).1 = log ++ tail := by
  obtain ⟨log, inp', ok', tail, he, hl, hr⟩ :=
    Round301.campaign_entry_prefix tape C D fallback H _ hi
  rw [hs, selected_block_record] at hr
  have eq : (inp', ok') = (inp, ok) := Option.some.inj hr.symm
  cases eq
  exact ⟨log, tail, he, hl⟩

#print axioms selected_block_record
#print axioms campaign_selected_record
end AspisRR.Round307
end
