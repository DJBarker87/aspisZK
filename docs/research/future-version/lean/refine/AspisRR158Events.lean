import AspisRR158Budgets
import AspisRR158Witness
import AspisRR158Atom

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round157.indexedValue Round157.jointRun Round157.jointLog

def T (D : LiteralByteProtocol.Decoder) := campaign (acceptedInput D) D

theorem finish_decision (H : Bytes → State) (o : Outcome) (P : Program Bytes State Bool) :
    (run H (Round154.Toy.finish o P)).2.1.2 = (eval H P).2 := by
  simp only [Round154.Toy.finish_eq,Round97.run_seq,Round155.run_lift,run]

theorem decision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign f D))).2.2 = (eval H (terminal f D H)).2 := by
  rw [← run_projection,shape]
  simp only [run,Round97.run_seq,Round155.run_lift,finish_decision]
  rfl

theorem off_gate_stored (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (off : H probe ≠ 0) : (eval H (erase (campaign f D))).2.1.forgery.stored = [] := by
  rw [← run_projection,(actual f D H).2.1]
  simp only [outcome,if_neg off]
  rw [(Round157.tracked_source H).2.2.2]
  rfl

theorem accepts_gate (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (eval H (erase (campaign f D))).2.2 = true) : H probe = 0 := by
  by_contra off
  let G := VisitTrace.game (Round155.sample Round155.fixedPublic) callCode Round155.tape Round155.tape
    (adv f) 0 [] [] 0 ⟨emptyTable,[],[]⟩
  have projection : (eval H (erase (campaign f D))).2.1 = (eval H (erase G)).2 := by
    simp only [campaign,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
    rfl
  rw [campaign,VisitTrace.erase_experiment] at ok
  obtain ⟨p,q,parsed,_⟩ := Round51.accepted_paths D (erase G) H ok
  rw [← projection,off_gate_stored f D H off] at parsed
  have header := AspisOneTx.parseSummed_header [] p parsed
  have len := ((AspisOneTx.acceptsSummed_iff []).mp header.1).1
  simp at len

theorem gate_forgery (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) : (eval H (erase (campaign f D))).2.1.forgery = f := by
  rw [← run_projection,(actual f D H).2.1]
  simp only [outcome,if_pos gate]

theorem accepts_witness (D : LiteralByteProtocol.Decoder) :
    (eval HonestCausalSchedule.H (erase (T D))).2.2 = true := by
  rw [T,decision]
  have gate : HonestCausalSchedule.H probe = 0 := indexed_leaf_zero (Round157.base 0) 0
  simpa only [Transport.ModelAccepts,terminal,outcome,if_pos gate] using acceptedInput_accepts D

/-- A received structured leaf answer belongs to the unchanged drawn observer. -/
theorem commit_drawn (x : Public) (h : History) (r : SRun) (j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt j = some (.commit t l v p c o)) :
    Round50.receivedAt x h r j l.address v ∈
      (Round47.drawn x h (Round47.replay x h r)).roots := by
  obtain ⟨before,after,split,len⟩ := Round50.eventAt_split r j _ hit
  have take : r.events.take j = before := by rw [split,← len]; simp
  change _ ∈ receivedRoots x ⟨h.table,[],[],[],false⟩ r.erase.events
  rw [Round50.receivedAt,take]
  simp only [SRun.erase,split,List.flatMap_append,List.flatMap_cons,SEvent.erase]
  exact Round157.received_query_mem x ⟨h.table,[],[],[],false⟩ (before.flatMap SEvent.erase)
    (.save l :: after.flatMap SEvent.erase) (.leaf l.tag l.payload l.salt) v p c o

theorem probe_drawn (H : Bytes → State) :
    H probe ∈ (Round47.drawn Round155.fixedPublic (firstHistory H) (firstTrack H).2.1).roots := by
  rw [(Round157.tracked_source H).2.2.1]
  let r := {Round157.jointRun (Round157.base 0) 18 H Round155.fixedPublic with
    result := some (Round155.proofInput Round155.fixedPublic (Round157.indexedValue (Round157.base 0) H 18 0))}
  let l := Round157.indexedLeaf (Round157.base 0) 0 (H probe) (Round157.indexedValue (Round157.base 0) H 18 0)
  have saved : Round49.Saved r .C1 l :=
    Round157.joint_saved _ H 18 _ (firstHistory H) (histories_agree H).1 0 l
      (Round157.indexed_first _ H _ 18)
  obtain ⟨v,p,c,o,mem⟩ := saved
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have wf := Round157.call_classified.1.1.1.1 0 Round155.fixedPublic (firstHistory H) H
  have wc : Round49.WellFormedCommit Round155.fixedPublic (firstHistory H) r := by
    simpa only [callCode,Round157.callCode,(ledger_lengths H).1,Round157.publishedCode,
      Round157.source_eval _ _ _ _ _ Round155.fixed_public_source,
      complete_agrees H _ (histories_agree H).1,Round47.replay] using wf.1
  obtain ⟨before,after,split,len⟩ := Round50.eventAt_split r j _ hit
  have value := wc before after .C1 l v p c o split
  have take : r.events.take j = before := by rw [split,← len]; simp
  have recv : Round50.receivedAt Round155.fixedPublic (firstHistory H) r j l.address v = H probe := by
    rw [Round50.receivedAt,take]
    exact value.symm
  rw [← recv]
  exact commit_drawn _ _ r j .C1 l v p c o hit

theorem accepts_reused (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (coins : HonestIdeal.Coins) (ok : (eval H (erase (T D))).2.2 = true) :
    Round154.reused (T D) coins (run H (T D)) := by
  have gate := accepts_gate (acceptedInput D) D H ok
  have forgery : (eval H (erase (T D))).2.1.forgery = acceptedInput D :=
    gate_forgery (acceptedInput D) D H gate
  obtain ⟨p,parsed,root⟩ := acceptedInput_parse D
  rw [Round154.reused,run_projection]
  refine ⟨ok,?_,p,?_,1,by omega,?_⟩
  · rw [NewStatement,forgery,T,← run_projection,(actual (acceptedInput D) D H).2.1]
    simp only [outcome,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨acceptedInput_new D,acceptedInput_new D⟩
  · rw [forgery]; exact parsed
  · change OraclePortBatchDraft.committedRoot p 1 ∈
      Round37.produced (T D) Round47.drawn (eval H (erase (T D)))
    rw [Round37.produced_at,T,(actual (acceptedInput D) D H).2.2]
    apply List.mem_flatMap.mpr
    refine ⟨_,List.mem_cons_self,?_⟩
    rw [root,← gate]
    exact probe_drawn H

#print axioms finish_decision
#print axioms decision
#print axioms off_gate_stored
#print axioms accepts_gate
#print axioms gate_forgery
#print axioms accepts_witness
#print axioms commit_drawn
#print axioms probe_drawn
#print axioms accepts_reused
end AspisRR.Round158
end
