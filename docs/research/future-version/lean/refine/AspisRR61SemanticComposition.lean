import AspisRR61WitnessCoordinates

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round61
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- This conclusion retains residual cases; it supplies no information or
recovered-label implication. Only cross-instance leaves and adversarial
outside first reads imply the original semantic events. -/
def ClassifiedLeaf (x0 : Public) (es : List Cell) (z : Round56.Observation)
    (v : Invocation SRun) (id : CommitmentId) (t : Tree) (address : Bytes) : Prop :=
  ∃ r, FirstAt (drive x0 0 Provenance.empty es).ledger address r ∧
    (LeafDefinition es r id ∨
      (∃ other, other ≠ id ∧ LeafDefinition es r other ∧ Round56.ReuseAt z id address) ∨
      OrdinaryDefinition es r ∨
      (∃ before after source, es = before ++ .outside source r.address r.answer :: after ∧
        r.origin = .outside before.length ∧
        (source = .adversary → Round56.OutsideAt z v id t address)))

section Actual
variable (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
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
end AspisRR.Round61
end
