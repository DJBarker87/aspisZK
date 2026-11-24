import AspisRRSalt100Sampler

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt100
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt6 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- Each installed visit has the post-sampler history of a call in the campaign. -/
theorem visit_sampler_visible {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
      v.history = stepHx (eval K (sampleR D.P D.acc tape m 0)) h ∧
      ∀ e ∈ (eval K (sampleR D.P D.acc tape m 0)).1,
        e ∈ (run K (RoundSalt74.genI nodeC D tape C dec)).1 := by
  let smp := sampleR D.P D.acc tape
  let cd := RoundSalt74.callCode nodeC D tape
  let game := VisitTrace.game smp cd Round155.tape Round155.tape
    (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial
  let bs := canonS smp cd K 0 C Round168.Fixed.initial
  obtain ⟨lg, orig, vis, cnt, good⟩ := canonS_facts smp cd K
    (fun k => sampleR_public D.P D.acc tape K k 0) C 0 0 [] [] 0
    Round168.Fixed.initial rfl
  have visits_eq : (run K game).2.2.2 = bs.flatMap Blk.vis := vis
  have full : (run K (RoundSalt74.genI nodeC D tape C dec)).2.2.2 =
      (bs.flatMap Blk.vis).map (Round97.extendCall
        (eval K (AspisR33.HitMass.verifier dec (RoundSalt68.terminal nodeC) (run K game).2.1.forgery)).1) := by
    simp only [RoundSalt74.genI, VisitTrace.experiment, Round97.run_seq,
      Round155.run_lift, run, List.append_nil, List.map_nil]
    rw [visits_eq]
  have fullLog : (run K (RoundSalt74.genI nodeC D tape C dec)).1 =
      bs.flatMap Blk.log ++
        (eval K (AspisR33.HitMass.verifier dec (RoundSalt68.terminal nodeC) (run K game).2.1.forgery)).1 := by
    simp only [RoundSalt74.genI, VisitTrace.experiment, Round97.run_seq,
      Round155.run_lift, run, List.append_nil]
    exact congrArg (fun x => x ++ _) lg
  rw [RoundSalt82.visits, full] at hv
  obtain ⟨v0, mem, eq⟩ := List.mem_map.mp hv
  obtain ⟨pre, post, S, CL, split⟩ := mem_vis_split _ v0 mem
  have block : Blk.call S CL v0 ∈ bs := by rw [split]; simp
  obtain ⟨m,h,lo,hi,hr,hs,hh,hc⟩ :=
    canonS_call_hist smp cd K C 0 Round168.Fixed.initial rfl S CL v0 block
  refine ⟨m,h,by omega,hr,?_,?_⟩
  · rw [← eq]
    exact hh
  · intro e he
    rw [fullLog]
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨Blk.call S CL v0,block,?_⟩
    simp only [Blk.log, List.mem_append]
    left
    rw [hs]
    exact he

#print axioms visit_sampler_visible
end AspisRR.RoundSalt100
end
