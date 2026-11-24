import AspisRRSalt95Paths

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt95
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open BinMerkle32Path AspisOneTx AspisRR.RoundSalt46
attribute [local instance] Classical.propDecidable

def terminalReads (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    List (VisitTrace.Origin × Bytes) :=
  (RoundSalt94.terminalReplay nodeC D z).1.map (fun av => (.verifier,av.1))

/-- A nonempty nodeC path reads a parent containing its initial digest. -/
theorem path_parent_window (H : Bytes → State) (log : List (Bytes × State))
    (label : State) {ss : List (Fin 2)} (path : Path ss)
    (nonempty : ss ≠ [])
    (recorded : ∀ a ∈ RoundKS23.trace path label H, (a,H a) ∈ log) :
    ∃ input value, (input,value) ∈ log ∧ Round56.SuppliedLabel input label := by
  cases path with
  | nil => exact False.elim (nonempty rfl)
  | @cons slot slots siblings tail =>
    let children := fillChild slot siblings label
    let input := RoundKS23.node children
    refine ⟨input,H input,recorded input (by simp [RoundKS23.trace,input,children]),?_⟩
    have hit := RoundSalt68.nodeC_contains children slot
    simpa [input,children,RoundKS23.node,RoundKS9.nodeC,RoundSalt46.nodeC,fillChild] using hit

/-- The nodeC terminal-preimage arm implies the same-instance hidden-label query. -/
theorem semantic_preimage_included (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation)
    (arm : Round56.Semantic D z (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC D z p kind v id t)) :
    ∃ id, Round133.HiddenLabelQuery (terminalReads D z)
      (fun _ => Round133.honestFor z id)
      (fun _ => Round132.shownFor z.2.2.2 id) := by
  obtain ⟨p,q,kind,k,v,id,t,candidate,_,_,accepted,pos,event,l,bound,read,hi,_,address,mem,unseen⟩ := arm
  obtain ⟨p',q',parsed,paths⟩ := accepted_paths D (.done z.2.1.1) (Round56.oracle z) accepted
  have same : p' = p := Option.some.inj (parsed.symm.trans candidate.1)
  subst p'
  obtain ⟨path,_,recorded⟩ := paths kind candidate.2.2.1 pos bound
  have answer : Round56.oracle z (leaf p kind pos) = l.label := by
    exact (FS.eval_consistent (Round56.oracle z) _ _ mem).symm
  have nonempty : BinMultiproof.slots 18 (index q' kind pos) ≠ [] := by simp [BinMultiproof.slots]
  have recorded' : ∀ a ∈ RoundKS23.trace path l.label (Round56.oracle z),
      (a,Round56.oracle z a) ∈ (RoundSalt94.terminalReplay nodeC D z).1 := by
    intro a ha
    apply recorded a
    simp only [List.mem_cons]
    right
    simpa only [answer] using ha
  obtain ⟨input,value,logged,window⟩ := path_parent_window (Round56.oracle z)
    (RoundSalt94.terminalReplay nodeC D z).1 l.label path nonempty recorded'
  have hit : (VisitTrace.Origin.verifier,input) ∈ terminalReads D z :=
    List.mem_map.mpr ⟨(input,value),logged,rfl⟩
  obtain ⟨i,hitAt⟩ := List.mem_iff_getElem?.mp hit
  refine ⟨id,i,.verifier,input,l.label,hitAt,Or.inr rfl,?_,?_,window⟩
  · simp only [Round133.honestFor,List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]
    exact ⟨v,event,t,l,read,hi,rfl⟩
  · rw [Round132.mem_shownFor,← hi]
    exact unseen

#print axioms path_parent_window
#print axioms semantic_preimage_included
end AspisRR.RoundSalt95
end
