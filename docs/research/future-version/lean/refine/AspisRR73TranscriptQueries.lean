import AspisRR73QueryOccurrences

/-! The actual row-31 sampler reads reach chronological cuts. This attachment
includes every query of the chain, without a paid-origin assertion. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round73
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Round50 AspisRR.Round51
attribute [local instance] Classical.propDecidable

/-- The complete actual Q22 sampler chain, not a freely supplied decoder. -/
def queryChain (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (G : Trace SRun Outcome) :=
  (LiteralByteProtocol.protocol D).chain H (eval H (VisitTrace.erase G)).2.forgery.statement
    (eval H (VisitTrace.erase G)).2.forgery.proof 31

/-- Each read in the actual Q22 chain has an actual query occurrence and its
strict prior log/call inventory. No acceptance or new conformance premise. -/
theorem transcript_query_attachment (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (G : Trace SRun Outcome) (a : Bytes)
    (query : a ∈ (eval H (queryChain D H G).toProgram).1.map Prod.fst) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    ∃ (i : Nat) (f : Round72.QueryCut), (Round72.cuts H T [] [])[i]? = some f ∧
      f.address = a ∧ f.answer = H a ∧ f.beforeLog.length = i ∧
      (VisitTrace.run H T).2.2.1[i]? = some f.origin ∧
      (∃ suffix, (VisitTrace.run H T).1 = f.beforeLog ++ (a,H a) :: suffix) ∧
      (∃ suffix, (VisitTrace.run H T).2.2.2 = f.beforeCalls ++ suffix) := by
  intro T
  let P := VisitTrace.erase G
  let F := forgeryProgram P
  have chainRead : a ∈ (eval H ((LiteralByteProtocol.protocol D).chain H
      (AspisR33.Run.input F H).statement (AspisR33.Run.input F H).proof 31).toProgram).1.map Prod.fst := by
    simpa only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval,P,queryChain] using query
  have inRun := AspisR33.Run.chain_reads40 D F H 31 (by omega) a chainRead
  rw [accepted_projection] at inRun
  have actual : a ∈ (VisitTrace.run H T).1.map Prod.fst := by
    rw [congrArg Prod.fst (VisitTrace.run_projection H T)]
    simpa only [T,VisitTrace.erase_experiment,P] using inRun
  obtain ⟨av,mem,addr⟩ := List.mem_map.mp actual
  have consistent : av.2 = H av.1 := by
    have proj := congrArg Prod.fst (VisitTrace.run_projection H T)
    exact FS.eval_consistent H _ av (by rw [← proj]; exact mem)
  have pair : av = (a,H a) := Prod.ext addr (consistent.trans (congrArg H addr))
  obtain ⟨i,atRead⟩ := List.mem_iff_getElem?.mp mem
  rw [pair] at atRead
  obtain ⟨f,atCut,fa,fv,len,origin,log,calls⟩ := read_attachment H T i a (H a) atRead
  exact ⟨i,f,atCut,fa,fv,len,origin,log,calls⟩

#print axioms transcript_query_attachment
end AspisRR.Round73
end
