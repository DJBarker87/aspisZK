import AspisRR302Final
import AspisRR304Last

/-! The last campaign entry carries the full campaign log and the matching model record. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round305
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round297

theorem campaign_final_record {n k : Nat} (tape : Nat → State) (C : CampNK n (k+1))
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    ∃ inp verdict tail,
      (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
        (k+1) [] [])).2[k]? =
        some ((eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
          (k+1) [] [])).1, (inp, verdict)) ∧
      (run H (genNK tape C D)).1 =
        (eval H (RoundKS2.camp D AspisR33.dV_aspisR33 (prodNK tape C D fallback)
          (k+1) [] [])).1 ++ tail ∧
      (run H (genNK tape C D)).2.1.subs[k]? = some (inp, verdict) := by
  obtain ⟨r, hr⟩ := Round302.camp_last_log D AspisR33.dV_aspisR33
    (prodNK tape C D fallback) H k [] []
  obtain ⟨L, inp, verdict, tail, hc, hp, hs⟩ :=
    Round301.campaign_entry_prefix tape C D fallback H k (by omega)
  simp only [List.nil_append] at hr
  rw [hc] at hr
  have he : L = (eval H (RoundKS2.camp D AspisR33.dV_aspisR33
      (prodNK tape C D fallback) (k+1) [] [])).1 :=
    congrArg Prod.fst (Option.some.inj hr)
  exact ⟨inp, verdict, tail, he ▸ hc, he ▸ hp, hs⟩

theorem no_sub_no_record (bs : List Round228.KBlk)
    (h : bs.filter Round228.KBlk.isSub = []) :
    bs.filterMap Round228.KBlk.subRec = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | adv L => simpa using ih (by simpa using h)
    | call S CL v => simpa using ih (by simpa using h)
    | sub L inp ok V => simp at h

theorem final_block_record (pre post : List Round228.KBlk)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (h : post.filter Round228.KBlk.isSub = []) :
    ((pre ++ Round228.KBlk.sub L inp ok V :: post).filterMap Round228.KBlk.subRec)[(pre.filterMap Round228.KBlk.subRec).length]? = some (inp, ok) := by
  have hz := no_sub_no_record post h
  simp [List.filterMap_append, hz]

#print axioms no_sub_no_record
#print axioms final_block_record
#print axioms campaign_final_record
end AspisRR.Round305
end
