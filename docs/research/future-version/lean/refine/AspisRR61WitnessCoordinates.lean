import AspisRR61SourceTags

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

/-- Inverse indexed location retains the offset inside the original event. -/
theorem indexed_location (x0 : Public) (es : List Cell) (i : Nat) (r : Read)
    (hit : (drive x0 0 Provenance.empty es).ledger[i]? = some r) :
    (∃ before after source, es = before ++ .outside source r.address r.answer :: after ∧
      i = (drive x0 0 Provenance.empty before).ledger.length ∧ r.origin = .outside before.length) ∨
    (∃ before after x h c pre e post offset,
      es = before ++ .call x h c :: after ∧ c.privateRun.events = pre ++ e :: post ∧
      i = (drive x0 0 Provenance.empty before).ledger.length +
        (callLedger x before.length 0 pre).length + offset ∧
      (eventLedger x before.length pre.length e)[offset]? = some r ∧
      r.origin = eventOrigin before.length pre.length e) := by
  rcases Round60.drive_index_location x0 0 Provenance.empty es i r hit with empty | located
  · cases empty
  obtain ⟨before,e,after,offset,eq,idx,atEvent⟩ := located
  cases e with
  | outside source a v =>
    have narrow : offset = 0 ∧ ⟨a,v,.outside before.length⟩ = r := by
      simpa [Cell.publicInput,Cell.occurrence,occurrenceLedger,List.getElem?_cons] using atEvent
    obtain ⟨off,same⟩ := narrow
    subst r; subst offset
    exact Or.inl ⟨before,after,source,eq,by simpa using idx,rfl⟩
  | call x h c =>
    obtain ⟨pre,e,post,j,events,off,read⟩ := Round60.call_index_location x before.length 0
      c.privateRun.events offset r (by simpa [Cell.publicInput,Cell.occurrence,occurrenceLedger] using atEvent)
    have origin : r.origin = eventOrigin before.length pre.length e := by
      obtain ⟨av,_,same⟩ := List.mem_map.mp (List.mem_of_getElem? read)
      simpa using congrArg Read.origin same.symm
    exact Or.inr ⟨before,after,x,h,c,pre,e,post,j,eq,events,by omega,by simpa using read,origin⟩

theorem cell_invocation {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (before after : List Cell) (x : Public) (h : History) (c : JointCall SRun)
    (split : scan H T = before ++ .call x h c :: after) :
    ∃ (k : Nat) (v : Invocation SRun), (VisitTrace.run H T).2.2.2[k]? = some v ∧
      v.publicInput = x ∧ v.history = h ∧ v.call = c := by
  have mem : (x,h,c) ∈ calls (scan H T) := by
    rw [split]
    simp [Round57.calls,List.filterMap_append]
  rw [calls_scan] at mem
  obtain ⟨v,mem,eq⟩ := List.mem_map.mp mem
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k,v,hit,congrArg Prod.fst eq,congrArg (fun d => d.2.1) eq,congrArg (fun d => d.2.2) eq⟩

/-- Prefix widths and source tags are derived from the actual linear replay. -/
theorem prefix_width (H : Bytes → State) (x0 : Public) (es before after : List Cell)
    (linear : Linear H emptyTable [] es) (consistent : ∀ av ∈ raw es, av.2 = H av.1)
    (split : es = before ++ after) :
    (drive x0 0 Provenance.empty before).ledger.length = (raw before).length ∧
      (sourceTags before).length = (raw before).length := by
  have head := ((linear_append H emptyTable [] before after).mp (split ▸ linear)).1
  have projected := drive_projection H x0 0 Provenance.empty before head
    (by intro a v hv; cases hv) (fun av mem => consistent av (by rw [split,raw_append]; exact List.mem_append_left _ mem))
  have len := congrArg List.length (drive_addresses x0 0 Provenance.empty before rfl)
  have tags : ∀ bs : List Cell, (sourceTags bs).length = (raw bs).length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons e bs ih =>
      cases e <;> simpa only [sourceTags,raw,List.flatMap_cons,List.length_append,List.length_singleton,List.length_replicate] using congrArg (fun z => _ + z) ih
  rw [List.length_map,List.length_map,projected.2] at len
  exact ⟨by simpa only [Provenance.empty,List.nil_append] using len,tags before⟩

section Actual
variable (H : Bytes → State) (x0 : Public) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round54.HonestCodeWellFormed2 code)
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
    apply Round51.wellformed_seq H _ _ (Round51.wellformed_game H sample code honest.1 nc pc adv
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

#print axioms indexed_location
#print axioms cell_invocation
#print axioms prefix_width
#print axioms actual_leaf_read
#print axioms owned_first_coordinate
end AspisRR.Round61
end
