import AspisRRSalt28Inventory
import AspisRRSalt7Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt29
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6 AspisRR.RoundSalt7
open AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- Every campaign save is contained in the evaluated call at its campaign index. -/
theorem campaign_save_origin {n : Nat} (cc : CodeFam) (P : PubData) (acc : AccFn)
    (tape : RTape) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game (sampleR P acc tape) (cc tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).2.2.2 t l) :
    ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
      Round49.Saved (stepCG cc tape H h).2.privateRun t l := by
  obtain ⟨lg, og, vis, cnt, g⟩ := genG_blocks cc P acc tape C dec H
  obtain ⟨v, mem, sv⟩ := saved
  rw [vis] at mem
  obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pre, post, S, CL, eq⟩ := mem_vis_split _ v0 mem0
  have mc : Blk.call S CL v0 ∈ canonG cc P acc tape H 0 C Round168.Fixed.initial := by
    rw [eq]; simp
  obtain ⟨m, h0, _, hlt, hr0, hS, hh, hc⟩ :=
    canonG_call_hist cc P acc tape H C 0 Round168.Fixed.initial rfl S CL v0 mc
  have hrep : v0.history.replies.length = m := by
    rw [hh]; exact hxG_replies P acc tape H m h0 hr0
  have sv0 : Round49.Saved v0.call.privateRun t l := sv
  exact ⟨m, v0.history, by omega, hrep, by rw [← hc]; exact sv0⟩

#print axioms campaign_save_origin
end AspisRR.RoundSalt29
end
