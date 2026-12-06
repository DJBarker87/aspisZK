import CausalEval

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge
open AspisRR.Round84 AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem member_eventAt (r : SRun) (e : SEvent) (he : e ∈ r.events) :
    ∃ j, r.eventAt j = some e := by
  obtain ⟨before,after,he⟩ := List.mem_iff_append.mp he
  exact ⟨before.length,by simp [SRun.eventAt,he]⟩

/-- Ownership is attached to the same projected events, with received labels. -/
theorem c1_owned (x : Public) (pub : SourcePublic x) (h : History) (H : Hash)
    (d : PModel.Input) (call : JointCall SRun) (log : List (Bytes × State))
    (events : call.privateRun.events = (PModel.run x (complete h.table H) d 18).events)
    (widths : ∀ i, i < PModel.width 18 0 → (d.payload i).length = 480)
    (i : Nat) (a : Bytes) (v : State) (hit : log[i]? = some (a,v))
    (e : SEvent) (he : e ∈ (PModel.run x (complete h.table H) d 18).events)
    (hv : (a,v) ∈ e.erase.flatMap (PVSim.Round23.eventReads x)) :
    ∃ k, ReadOfKind x h call log i a v k := by
  let K := complete h.table H
  let root := PModel.foldRow x K d 18 0
  have sound : ∀ e ∈ call.privateRun.events, PModel.HashSound x K e := by
    rw [events]
    exact PModel.reads_hash x K d 18
  have ownmem : e ∈ call.privateRun.events := by rw [events]; exact he
  rw [PModel.events_exact] at he
  simp only [PModel.closed,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (⟨j,hj,rfl⟩ | ⟨l,hl,j,hj,rfl⟩) | (rfl | rfl)
  · have eq : (a,v) = (frameAddress x (.leaf 0x71 (d.payload j) (d.salt j)),PModel.leafWord x K d j) := by
      simpa [PModel.leafEvent,PModel.leaf,SEvent.erase,PVSim.Round23.eventReads,K] using hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    let leaf := PModel.leaf x K d root j
    have src : SourceLeaf .C1 leaf := ⟨by simp [leaf,PModel.leaf,treeTag],widths j (List.mem_range.mp hj)⟩
    refine ⟨.leaf,Frame.leaf .C1 leaf src,.C1,leaf,src,?_,rfl,?_⟩
    · rfl
    · exact ⟨_,false,false,(root,[]),ownmem⟩
  · have eq : (a,v) = (frameAddress x (.node (PModel.foldRow x K d l (2*j))
        (PModel.foldRow x K d l (2*j+1))),PModel.parentRow x K (PModel.foldRow x K d l) j) := by
      simpa [PModel.nodeEvent,SEvent.erase,PVSim.Round23.eventReads,K] using hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨idx,hat⟩ := member_eventAt call.privateRun _ ownmem
    refine ⟨.node,Frame.node _ _,idx,PModel.id d,.C1,l,j,
      PModel.offset 18 l+2*j,PModel.offset 18 l+2*j+1,
      PModel.foldRow x K d l (2*j),PModel.foldRow x K d l (2*j+1),
      PModel.parentRow x K (PModel.foldRow x K d l) j,false,false,
      (PModel.foldRow x K d l (2*j),[]),hat,rfl,?_⟩
    exact received_sound x h H call.privateRun sound idx _
  · simp [SEvent.erase] at hv
  · have eq : (a,v) = (frameAddress x (.start root),K (frameAddress x (.start root))) := by
      simpa [SEvent.erase,PVSim.Round23.eventReads,K,root] using hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨.initial,Frame.initial root pub,root,AspisRR.Round87.payload,0,
      AspisRR.Round87.source_payloads,?_,Or.inl ?_⟩
    · refine ⟨(PModel.closed x K d 18 root 18).length,PModel.id d,18,PModel.offset 18 18,?_⟩
      simpa only [SRun.eventAt,events] using model_marker x K d 18
    · exact AspisRR.Round77.ChainAt.start i _ hit

/-- Frame census together with the explicit leaf/node/start ownership witnesses. -/
theorem joined_owned (x : Public) (pub : SourcePublic x) (h : History) (H : Hash)
    (a : Nat) (coins : Coins) (p : Prelude.Result)
    (operands : PreludeOperands x p) (widths : C1Widths p)
    (i : Nat) (addr : Bytes) (v : State)
    (hit : (joinedReads x (complete h.table H) (join x (complete h.table H) a coins p 18))[i]? = some (addr,v)) :
    ∃ k, ReadOfKind x h
      (toCall x h (complete h.table H) p.trace.length (join x (complete h.table H) a coins p 18))
      (joinedReads x (complete h.table H) (join x (complete h.table H) a coins p 18)) i addr v k := by
  let K := complete h.table H
  have mem := List.mem_of_getElem? hit
  obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp mem
  simp only [join,List.mem_append,List.mem_map] at he
  rcases he with ⟨f,hf,rfl⟩ | he
  · have eq : (addr,v) = (f.address,answer K f) := by simpa [PreludeJoin.eventReads,K] using hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨extraKind f,extra_frame x pub f (operands f hf),?_⟩
    cases f <;> trivial
  · cases hp : p.outcome with
    | Rejected why => simp [hp] at he
    | Accepted r =>
      simp only [hp,List.mem_map] at he
      obtain ⟨e,he,rfl⟩ := he
      have ev := projection_events x K a coins p
      simp only [hp] at ev
      apply c1_owned x pub h H (input a r) _ _ ev (widths r hp) i addr v hit e he
      simpa only [PreludeJoin.eventReads,relocate_erases] using hv

#print axioms c1_owned
#print axioms joined_owned
end PVSim.Causal
end
