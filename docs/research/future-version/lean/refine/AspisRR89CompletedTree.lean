import AspisRR89TreeCoverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

def uniformRun (base : Leaf) (K : Bytes → State) (n : Nat) : SRun :=
  ⟨[],uniformEvents base K (uniformValue base K n) n 0 0 ++
    [.treeBuilt base.instanceId .C1 n
      (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n)],none⟩

theorem uniform_marker (base : Leaf) (K : Bytes → State) (n : Nat) :
    (uniformRun base K n).eventAt (cellCount n) =
      some (.treeBuilt base.instanceId .C1 n
        (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n)) := by
  simp [uniformRun,SRun.eventAt,List.getElem?_append_right,uniform_events_length]

theorem uniform_run_lookup (base : Leaf) (K : Bytes → State) (n j : Nat) (e : SEvent)
    (hit : (uniformRun base K n).eventAt j = some e) :
    UniformReceipt base K (uniformValue base K n) n 0 0 j e ∨
      j = cellCount n ∧ e = .treeBuilt base.instanceId .C1 n
        (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n) := by
  change (uniformRun base K n).events[j]? = some e at hit
  by_cases bound : j < cellCount n
  · rw [uniformRun,List.getElem?_append_left (by rw [uniform_events_length]; exact bound)] at hit
    exact Or.inl (uniform_lookup base K _ n 0 0 j e hit)
  · rw [uniformRun,List.getElem?_append_right (by rw [uniform_events_length]; omega),uniform_events_length] at hit
    have len := (List.getElem?_eq_some_iff.mp hit).1
    have eq : j-cellCount n = 0 := by change _ < 1 at len; omega
    rw [eq] at hit
    exact Or.inr ⟨by omega,(Option.some.inj hit).symm⟩

theorem uniform_run_reads (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    allReads x (uniformRun base K n).erase.events = uniformLog base K n := by
  simpa only [uniformRun,SRun.erase,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,SEvent.erase,List.nil_append,List.append_nil] using
    uniform_raw_reads base K (uniformValue base K n) n 0 0 x

theorem uniform_run_wellformed (base : Leaf) (K : Bytes → State) (n : Nat)
    (x : Public) (h : History) (agree : TableAgrees K h.table) :
    WellFormedTree x h (uniformRun base K n) := by
  let b := uniformBuild base K (uniformValue base K n) n 0 0
  have consistent : ∀ av ∈ allReads x (uniformRun base K n).erase.events, av.2 = K av.1 := by
    rw [uniform_run_reads]; exact uniform_log_consistent base K n
  have valid : b.valid x h (uniformRun base K n) base.instanceId .C1 (uniformValue base K n) 0 :=
    uniform_valid base K _ x h _ agree consistent n 0 0 [] _ rfl rfl
  have prior : b.event < cellCount n := by
    have ev := uniform_build_event base K (uniformValue base K n) n 0 0
    change b.event+1 = 0+cellCount n at ev
    omega
  have root : b.root = uniformValue base K n := uniform_build_root ..
  refine ⟨?_,?_,?_⟩
  · intro t l saved
    obtain ⟨v,p,c,o,mem⟩ := saved
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rcases uniform_run_lookup base K n j _ hit with own | ⟨_,bad⟩
    · obtain ⟨rfl,id,rt,lmem⟩ := own
      refine ⟨n,b,cellCount n,root.trans rt.symm,?_,prior,?_,?_⟩
      · simpa only [id,rt] using valid
      · simpa only [id,rt] using uniform_marker base K n
      · intro k q
        constructor
        · rintro ⟨v,p,c,o,hit,_⟩
          rcases uniform_run_lookup base K n k _ hit with own | ⟨_,bad⟩
          · simpa only [Nat.zero_add] using own.2.2.2
          · cases bad
        · intro mem
          obtain ⟨ids,_,v,p,c,o,hit,_⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ b 0 k q valid mem
          exact ⟨v,p,c,o,hit,ids.trans id.symm⟩
    · cases bad
  · intro j id t level index le re left right v p c o hit
    rcases uniform_run_lookup base K n j _ hit with own | ⟨_,bad⟩
    · obtain ⟨rfl,rfl,mem⟩ := own
      exact ⟨n,b,cellCount n,uniformValue base K n,root,valid,prior,uniform_marker base K n,by simpa using mem⟩
    · cases bad
  · intro done id t height e rootValue hit
    rcases uniform_run_lookup base K n done _ hit with own | ⟨idx,eq⟩
    · exact False.elim own
    · subst done
      cases eq
      exact ⟨b,rfl,root,valid,prior⟩

#print axioms uniform_marker
#print axioms uniform_run_lookup
#print axioms uniform_run_reads
#print axioms uniform_run_wellformed
end AspisRR.Round89
end
