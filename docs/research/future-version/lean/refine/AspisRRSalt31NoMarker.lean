import AspisRRSalt29Inventory
import AspisRRSalt24Vacuity

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt31
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6 AspisRR.RoundSalt7
open AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- Stage instrumentation contains commits only, never completed-tree markers. -/
theorem stage_no_marker (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (s : RoundSalt26.Stage) (id : CommitmentId) (t : Tree) (height e : Nat) (root : State) :
    SEvent.treeBuilt id t height e root ∉ RoundSalt26.saves D tape h m s := by
  simp [RoundSalt26.saves, stageSaves]

/-- No instrumented call chain contains a completed-tree marker. -/
theorem chain_no_marker (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (k : Nat) (y : Yc) (id : CommitmentId) (t : Tree)
    (height e : Nat) (root : State) :
    SEvent.treeBuilt id t height e root ∉
      (eval K (RoundSalt28.chain D tape x h k y [])).2.privateRun.events := by
  rw [RoundSalt28.chain_events]
  simp only [List.nil_append, List.mem_flatMap, not_exists]
  intro s hs
  exact stage_no_marker D tape h h.replies.length s id t height e root hs.2

/-- Every invocation in the campaign lacks completed-tree markers. -/
theorem campaign_no_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : Invocation SRun)
    (mem : v ∈ (run H (RoundSalt28.genR3S' D tape C dec)).2.2.2)
    (id : CommitmentId) (t : Tree) (height e : Nat) (root : State) :
    SEvent.treeBuilt id t height e root ∉ v.call.privateRun.events := by
  let cc : CodeFam := fun tp => RoundSalt28.callCode D tp
  obtain ⟨lg, og, vis, cnt, g⟩ := genG_blocks cc D.P D.acc tape C dec H
  change v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game (sampleR D.P D.acc tape) (cc tape) Round155.tape Round155.tape
        (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial))).2.2.2 at mem
  rw [vis] at mem
  obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pre, post, S, CL, eq⟩ := mem_vis_split _ v0 mem0
  have mc : Blk.call S CL v0 ∈ canonG cc D.P D.acc tape H 0 C Round168.Fixed.initial := by
    rw [eq]; simp
  obtain ⟨m, h0, _, hlt, hr0, hS, hh, hc⟩ :=
    canonG_call_hist cc D.P D.acc tape H C 0 Round168.Fixed.initial rfl S CL v0 mc
  change SEvent.treeBuilt id t height e root ∉ v0.call.privateRun.events
  rw [hc]
  dsimp only [stepCG, cc, RoundSalt28.callCode]
  exact chain_no_marker D tape Round155.fixedPublic v0.history H _ _ id t height e root

/-- Both semantic missing-label arms are empty: neither has an instance marker. -/
theorem missing_absent {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ Round64.MissingLabelSHA2 dec (run H (RoundSalt28.genR3S' D tape C dec)) := by
  rintro (⟨p, q, kind, k, v, id, t, cand, inst, rest⟩ |
    ⟨p, q, kind, k, v, id, t, cand, inst, rest⟩)
  all_goals
    obtain ⟨done, height, e, marker⟩ := inst
    have nm := campaign_no_marker D tape C dec H v (List.mem_of_getElem? cand.2.2.2.1) id t height e (OraclePortBatchDraft.committedRoot p kind)
    exact nm (List.mem_of_getElem? marker)

#print axioms stage_no_marker
#print axioms chain_no_marker
#print axioms campaign_no_marker
#print axioms missing_absent
end AspisRR.RoundSalt31
end
