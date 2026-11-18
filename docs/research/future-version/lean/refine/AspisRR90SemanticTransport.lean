import AspisRR61SemanticComposition
import AspisRR89OperationalCore

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round90
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50 Round61
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

section Actual
variable (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round50.HonestCodeWellFormed code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
include x0 honest provider law

/-- Every original commit has the unchanged LeafRead predicate, including
cache hits; its label is checked by the existing honest-code row. -/
theorem actual_leaf_read :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v →
    ∀ j t l fallback pole commit origin,
      v.call.privateRun.eventAt j = some (.commit t l fallback pole commit origin) →
      Round56.LeafRead (VisitTrace.run H T) v j t l := by
  intro T k v hit j t l fallback pole commit origin event
  have good : Round51.WellFormedVisits H T := by
    apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code honest nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
    apply Round51.wellformed_lift; trivial
  have wf := (Round51.wellformed_member H T good v (List.mem_of_getElem? hit)).1
  obtain ⟨pre,post,events,len⟩ := eventAt_split v.call.privateRun j _ event
  have label : receivedAt v.publicInput v.history v.call.privateRun j l.address fallback = l.label := by
    simpa [receivedAt,events,← len] using (wf pre post t l fallback pole commit origin events).symm
  obtain ⟨m,coord,reads⟩ := operational_leaf_coordinate H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v hit
  have included := Round50.commit_logged v.publicInput v.history v.call.privateRun j t l fallback pole commit origin event
  have actual := (Round50.operational_shared_log H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 v (List.mem_of_getElem? hit)).subset included
  have value := FS.eval_consistent H (VisitTrace.erase T) _ actual
  rw [label] at value
  have labelH : l.label = H l.address := value
  refine ⟨fallback,pole,commit,origin,event,label,?_⟩
  rw [labelH]
  exact (reads j t l fallback pole commit origin event).2

/-- Indexed inverse ownership. Neither the invocation nor readOffset equality
is a caller hypothesis. -/
theorem owned_first_coordinate :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let es := scan H T
    ∀ (i : Nat) (r : Read) (m j : Nat) (key : Tag), (drive x0 0 Provenance.empty es).ledger[i]? = some r →
      r.origin = .owned m j key →
      ∃ (k : Nat) (v : Invocation SRun) (t : Tree) (l : Leaf), (VisitTrace.run H T).2.2.2[k]? = some v ∧
        Round56.LeafRead (VisitTrace.run H T) v j t l ∧
        l.instanceId = key.instanceId ∧ l.address = r.address ∧ Round56.readOffset v j = i := by
  intro T es i r m j key hit owner
  rcases indexed_location x0 es i r hit with outside | inside
  · obtain ⟨before,after,source,eq,idx,origin⟩ := outside
    rw [owner] at origin; cases origin
  obtain ⟨before,after,x,h,call,pre,e,post,offset,eq,events,idx,read,origin⟩ := inside
  rw [owner] at origin
  cases e with
  | ordinary e => cases origin
  | treeBuilt id t height rootEvent root => simp [eventLedger,SEvent.erase] at read
  | buildNode id t level index le re left right v pole commit o => cases origin
  | commit t l fallback pole commit o =>
    have ids : m = before.length ∧ j = pre.length ∧ key = ⟨l.instanceId,t,l.position⟩ := by
      simpa [eventOrigin] using origin
    obtain ⟨rfl,rfl,rfl⟩ := ids
    have narrow : offset = 0 ∧ ⟨l.address,fallback,.owned before.length pre.length ⟨l.instanceId,t,l.position⟩⟩ = r := by
      simpa [eventLedger,SEvent.erase,eventReads,eventOrigin,frameAddress,Leaf.address,List.getElem?_cons] using read
    obtain ⟨off,rEq⟩ := narrow
    subst offset
    obtain ⟨k,v,atCall,vx,vh,vc⟩ := cell_invocation H T before after x h call eq
    have event : v.call.privateRun.eventAt pre.length = some (.commit t l fallback pole commit o) := by
      simp [vc,SRun.eventAt,events]
    have linear := (operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).1
    have consistent : ∀ av ∈ raw es, av.2 = H av.1 := by
      rw [(operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2,congrArg Prod.fst (run_projection H T)]
      exact FS.eval_consistent H _
    have prior := (invocation_prefix H x0 es before after x h call linear consistent eq).2.1
    have widths := congrArg List.length (call_addresses x before.length 0 pre)
    have lengths := congrArg List.length (drive_addresses x0 0 Provenance.empty before rfl)
    refine ⟨k,v,t,l,atCall,actual_leaf_read H x0 n c sample runs code honest provider law nc pc adv D k v atCall _ _ _ _ _ _ _ event,rfl,congrArg Read.address rEq,?_⟩
    simp only [List.length_map] at widths lengths
    have preLen : (drive x0 0 Provenance.empty before).ledger.length = h.log.length := by
      simpa only [prior] using lengths
    simpa [Round56.readOffset,vh,vc,vx,events,widths,preLen,allReads] using idx.symm
end Actual

section Actual
variable (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round50.HonestCodeWellFormed code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
include honest provider law

theorem leaf_classification :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    ∀ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v →
    ∀ j t l, Round56.LeafRead (VisitTrace.run H T) v j t l →
      ClassifiedLeaf x0 (scan H T) (VisitTrace.run H T) v l.instanceId t l.address := by
  intro T k v atCall j t l read
  obtain ⟨fallback,pole,commit,origin,event,received,logged⟩ := read
  have leafRead : Round56.LeafRead (VisitTrace.run H T) v j t l :=
    ⟨fallback,pole,commit,origin,event,received,logged⟩
  obtain ⟨m,coord,leaves,nodes⟩ := operational_event_first H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v atCall
  obtain ⟨receipt,r,first,firstAt,table,report⟩ := leaves j t l fallback pole commit origin event
  have mapped : (drive x0 0 Provenance.empty (scan H T)).ledger.map (Round57.received H) = (VisitTrace.run H T).1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact (operational_replay H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2.2.1
  refine ⟨r,firstAt,?_⟩
  rcases leaf_definer_cases x0 (scan H T) l r firstAt with same | cross | ordinary | outside
  · exact Or.inl same
  · obtain ⟨other,different,defined⟩ := cross
    obtain ⟨before,after,x,h,call,pre,post,tree,leaf,value,p,bCommit,o,eq,events,idEq,addr,answer,owner⟩ := defined
    obtain ⟨i,hit,log,transport⟩ := Round60.reuse_transport H (VisitTrace.run H T) _ mapped l.address r firstAt
    obtain ⟨k',v',t',l',callHit,leafRead',instanceEq,addr',offset⟩ := owned_first_coordinate H x0 n c sample runs code honest provider law nc pc adv D i r before.length pre.length ⟨other,tree,leaf.position⟩ hit (by simpa only [idEq] using owner)
    have firstAddr := (Round60.first_index _ l.address r firstAt)
    obtain ⟨_,_,rAddr,_,_⟩ := firstAddr
    have semantic := transport l.instanceId k' v' pre.length t' l' callHit leafRead' offset
      (by simpa only [instanceEq] using different) (addr'.trans rAddr)
    exact Or.inr (Or.inl ⟨other,different,⟨before,after,x,h,call,pre,post,tree,leaf,value,p,bCommit,o,eq,events,idEq,addr,answer,owner⟩,semantic⟩)
  · exact Or.inr (Or.inr (Or.inl ordinary))
  · obtain ⟨before,after,source,split,owner⟩ := outside
    obtain ⟨i,hit,log,transport⟩ := Round60.outside_transport H (VisitTrace.run H T) _ mapped l.address r firstAt
    rcases indexed_location x0 (scan H T) i r hit with out | inside
    · obtain ⟨before',after',source',split',idx,owner'⟩ := out
      refine Or.inr (Or.inr (Or.inr ⟨before',after',source',split',owner',?_⟩))
      intro adversary
      have linear := (operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).1
      have consistent : ∀ av ∈ raw (scan H T), av.2 = H av.1 := by
        rw [(operational_linear H n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33).2,congrArg Prod.fst (run_projection H T)]
        exact FS.eval_consistent H _
      obtain ⟨width,tags⟩ := prefix_width H x0 (scan H T) before' _ linear consistent split'
      have sourceHit : (VisitTrace.run H T).2.2.1[i]? = some .adversary := by
        rw [← operational_tags H n c sample code provider nc pc adv D AspisR33.dV_aspisR33,split']
        rw [idx,width,← tags]
        simp [sourceTags,List.flatMap_append,adversary]
      obtain ⟨m',coord',reads⟩ := operational_leaf_coordinate H x0 n c sample runs code provider law nc pc adv D AspisR33.dV_aspisR33 k v atCall
      exact transport v j l.instanceId t l _ leafRead rfl rfl
        (reads j t l fallback pole commit origin event).1 rfl
        (by rw [owner']; intro impossible; cases impossible) sourceHit
    · obtain ⟨b,a,x,h,call,pre,e,post,offset,eq,events,idx,atEvent,originEq⟩ := inside
      rw [owner] at originEq
      cases e <;> cases originEq
end Actual

#print axioms leaf_classification
#print axioms actual_leaf_read
#print axioms owned_first_coordinate
end AspisRR.Round90
end
