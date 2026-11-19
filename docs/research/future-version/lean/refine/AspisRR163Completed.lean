import AspisRR163Coverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

def indexedRun (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) : SRun :=
  ⟨[],(indexedEvents σ) base K ((indexedValue σ) base K n 0) n 0 0 ++
    [.treeBuilt base.instanceId .C1 n
      ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event ((indexedValue σ) base K n 0)],none⟩

theorem indexed_marker (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedRun σ) base K n).eventAt (cellCount n) =
      some (.treeBuilt base.instanceId .C1 n
        ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event ((indexedValue σ) base K n 0)) := by
  simp [(indexedRun σ),SRun.eventAt,List.getElem?_append_right,(indexed_events_length σ)]

theorem indexed_run_lookup (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n j : Nat) (e : SEvent)
    (hit : ((indexedRun σ) base K n).eventAt j = some e) :
    (IndexedReceipt σ) base K ((indexedValue σ) base K n 0) n 0 0 j e ∨
      j = cellCount n ∧ e = .treeBuilt base.instanceId .C1 n
        ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).event ((indexedValue σ) base K n 0) := by
  change ((indexedRun σ) base K n).events[j]? = some e at hit
  by_cases bound : j < cellCount n
  · rw [(indexedRun σ),List.getElem?_append_left (by rw [(indexed_events_length σ)]; exact bound)] at hit
    exact Or.inl ((indexed_lookup σ) base K _ n 0 0 j e hit)
  · rw [(indexedRun σ),List.getElem?_append_right (by rw [(indexed_events_length σ)]; omega),(indexed_events_length σ)] at hit
    have len := (List.getElem?_eq_some_iff.mp hit).1
    have eq : j-cellCount n = 0 := by change _ < 1 at len; omega
    rw [eq] at hit
    exact Or.inr ⟨by omega,(Option.some.inj hit).symm⟩

theorem indexed_run_reads (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    allReads x ((indexedRun σ) base K n).erase.events = (indexedLog σ) base K n 0 := by
  simpa only [(indexedRun σ),SRun.erase,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,SEvent.erase,List.nil_append,List.append_nil] using
    (indexed_raw_reads σ) base K ((indexedValue σ) base K n 0) n 0 0 x

theorem indexed_run_wellformed (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat)
    (x : Public) (h : History) (agree : TableAgrees K h.table) :
    WellFormedTree x h ((indexedRun σ) base K n) := by
  let b := (indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0
  have consistent : ∀ av ∈ allReads x ((indexedRun σ) base K n).erase.events, av.2 = K av.1 := by
    rw [(indexed_run_reads σ)]; exact (indexed_log_consistent σ) base K n 0
  have valid : b.valid x h ((indexedRun σ) base K n) base.instanceId .C1 ((indexedValue σ) base K n 0) 0 :=
    (indexed_valid σ) base K _ x h _ agree consistent n 0 0 [] _ rfl rfl
  have prior : b.event < cellCount n := by
    have ev := (indexed_build_event σ) base K ((indexedValue σ) base K n 0) n 0 0
    change b.event+1 = 0+cellCount n at ev
    omega
  have root : b.root = (indexedValue σ) base K n 0 := (indexed_build_root σ) ..
  refine ⟨?_,?_,?_⟩
  · intro t l saved
    obtain ⟨v,p,c,o,mem⟩ := saved
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rcases (indexed_run_lookup σ) base K n j _ hit with own | ⟨_,bad⟩
    · obtain ⟨rfl,id,rt,lmem⟩ := own
      refine ⟨n,b,cellCount n,root.trans rt.symm,?_,prior,?_,?_⟩
      · simpa only [id,rt] using valid
      · simpa only [id,rt] using (indexed_marker σ) base K n
      · intro k q
        constructor
        · rintro ⟨v,p,c,o,hit,_⟩
          rcases (indexed_run_lookup σ) base K n k _ hit with own | ⟨_,bad⟩
          · simpa only [Nat.zero_add] using own.2.2.2
          · cases bad
        · intro mem
          obtain ⟨ids,_,v,p,c,o,hit,_⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ b 0 k q valid mem
          exact ⟨v,p,c,o,hit,ids.trans id.symm⟩
    · cases bad
  · intro j id t level index le re left right v p c o hit
    rcases (indexed_run_lookup σ) base K n j _ hit with own | ⟨_,bad⟩
    · obtain ⟨rfl,rfl,mem⟩ := own
      exact ⟨n,b,cellCount n,(indexedValue σ) base K n 0,root,valid,prior,(indexed_marker σ) base K n,by simpa using mem⟩
    · cases bad
  · intro done id t height e rootValue hit
    rcases (indexed_run_lookup σ) base K n done _ hit with own | ⟨idx,eq⟩
    · exact False.elim own
    · subst done
      cases eq
      exact ⟨b,rfl,root,valid,prior⟩

#print axioms indexed_marker
#print axioms indexed_run_lookup
#print axioms indexed_run_reads
#print axioms indexed_run_wellformed
end AspisRR.Round163Core
end
