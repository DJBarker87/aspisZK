import AspisRR56EventDiagnostics

/-! Decoder/candidate attachment for the canonical experiment. No partition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round56
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortCompactDraft OraclePortBatchDraft
open AspisRR.VisitTrace

/-- ReusedAccept supplies the actual common candidate, with the challenge
vector decoded from the SAME recorded experiment, never a caller's vector. -/
theorem accepted_candidate (D : LiteralByteProtocol.Decoder)
    (G : Trace SRun Outcome) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
      ∃ p q kind k v, Candidate D z p q kind k v := by
  intro T z accepted
  let J := oracle z
  have replay : eval J (VisitTrace.erase T) = eval H (VisitTrace.erase T) := by
    rw [← run_projection J T,← run_projection H T]
    exact congrArg (fun w : Observation => view w) (Round37.replay_run T H)
  have out : (eval J (VisitTrace.erase G)).2 = z.2.1.1 := by
    have projected := congrArg (fun w : AspisRR.Run => w.2.1) (run_projection H T).symm
    have unchanged : (eval J (VisitTrace.erase T)).2.1 = (eval J (VisitTrace.erase G)).2 := by
      simp only [T,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
    rw [← unchanged,replay]
    exact projected.symm
  let F := Round51.forgeryProgram (VisitTrace.erase G)
  have input : AspisR33.Run.input F J = z.2.1.1.forgery := by
    simp only [AspisR33.Run.input,F,Round51.forgeryProgram,eval_bind,eval]
    rw [out]
  have accept40 : (AspisR33.Run.run40 D F J).2.2 = true := by
    rw [Round51.accepted_projection]
    change (eval J (AspisRR.experiment D AspisR33.dV_aspisR33 (VisitTrace.erase G))).2.2 = true
    rw [← VisitTrace.erase_experiment D AspisR33.dV_aspisR33 G,replay]
    exact accepted.1
  obtain ⟨_,_,p',q,_,_,query,_,_,_⟩ :=
    AspisR33.accepted_detailsSR33 _ _ _ J (AspisR33.Run.accepted40 D F J accept40)
  have decoded : queries D z = some q := by
    simpa only [queries,AspisR33.Run.reached40,input,J] using query
  obtain ⟨p,parsed,kind,bound,member⟩ := accepted.2.2
  change committedRoot p kind ∈ Round37.produced T Round47.drawn (eval H (VisitTrace.erase T)) at member
  rw [Round37.produced_at] at member
  obtain ⟨v,invoked,drawn⟩ := List.mem_flatMap.mp member
  obtain ⟨k,atCall⟩ := List.mem_iff_getElem?.mp invoked
  refine ⟨p,q,kind,k,v,?_,decoded,bound,atCall,drawn⟩
  have projection := congrArg Prod.snd (run_projection H T)
  rw [← projection] at parsed
  exact parsed

#print axioms accepted_candidate
end AspisRR.Round56
end
