import AspisRR157Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

theorem raw_received (K : Bytes → State) (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
    (j : Nat) (a : Bytes) : receivedAt x h r j a (K a) = K a := by
  have sub : (allReads x ((r.events.take j).flatMap SEvent.erase)).Sublist
      (allReads x r.erase.events) := by
    exact ((List.take_sublist j r.events).flatMap SEvent.erase).flatMap (eventReads x)
  have ag := (Round87.events_exact K x ⟨h.table,[],[],[],false⟩
    ((r.events.take j).flatMap SEvent.erase) agree
    (fun av mem => consistent av (sub.subset mem))).1
  change ((((r.events.take j).flatMap SEvent.erase).foldl (PVSim.Round23.step x)
    ⟨h.table,[],[],[],false⟩).table a).getD (K a) = K a
  cases hit : (((r.events.take j).flatMap SEvent.erase).foldl (PVSim.Round23.step x)
    ⟨h.table,[],[],[],false⟩).table a with
  | none => rfl
  | some v => exact ag a v hit

theorem slice_event (r : SRun) (before after : List SEvent) (e : SEvent)
    (eq : r.events = before ++ e :: after) : r.eventAt before.length = some e := by
  simp [SRun.eventAt,eq]

theorem indexed_valid (base : Leaf) (K : Bytes → State) (root : State)
    (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = K av.1)
    (n i off : Nat) (before after : List SEvent) (offset : before.length = off)
    (eq : r.events = before ++ indexedEvents base K root n i off ++ after) :
    (indexedBuild base K root n i off).valid x h r base.instanceId .C1 root i := by
  induction n generalizing i off before after with
  | zero =>
    refine ⟨rfl,rfl,rfl,indexedValue base K 0 i,false,false,(indexedValue base K 0 i,[]),?_,?_⟩
    · rw [← offset]
      exact slice_event r before after _ (by simpa only [indexedEvents,List.append_assoc,List.singleton_append] using eq)
    · exact raw_received K x h r agree consistent off (indexedAddress base i)
  | succ n ih =>
    have leftLen := indexed_events_length base K root n (2*i) off
    have rightLen := indexed_events_length base K root n (2*i+1) (off+cellCount n)
    have countPos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    have leftEvent := indexed_build_event base K root n (2*i) off
    have rightEvent := indexed_build_event base K root n (2*i+1) (off+cellCount n)
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (indexedBuild base K root n (2*i) off).event < off+cellCount n+cellCount n
      omega
    · change (indexedBuild base K root n (2*i+1) (off+cellCount n)).event < off+cellCount n+cellCount n
      omega
    · refine ⟨indexedValue base K (n+1) i,false,false,(indexedValue base K (n+1) i,[]),?_,?_⟩
      · change r.eventAt (off+cellCount n+cellCount n) = some
          (.buildNode base.instanceId .C1 n i
            (indexedBuild base K root n (2*i) off).event
            (indexedBuild base K root n (2*i+1) (off+cellCount n)).event
            (indexedBuild base K root n (2*i) off).root
            (indexedBuild base K root n (2*i+1) (off+cellCount n)).root
            (indexedValue base K (n+1) i) false false (indexedValue base K (n+1) i,[]))
        rw [indexed_build_root,indexed_build_root]
        have hit := slice_event r
          (before ++ indexedEvents base K root n (2*i) off ++
            indexedEvents base K root n (2*i+1) (off+cellCount n)) after _
          (by simpa only [indexedEvents,List.append_assoc,List.singleton_append] using eq)
        simpa only [List.length_append,leftLen,rightLen,offset] using hit
      · simpa only [indexedBuild,indexed_build_root,indexedValue] using
          raw_received K x h r agree consistent (off+cellCount n+cellCount n)
            (Fixed.nodeAddress (indexedValue base K n (2*i)) (indexedValue base K n (2*i+1)))
    · exact ih (2*i) off before
        (indexedEvents base K root n (2*i+1) (off+cellCount n) ++
          [SEvent.buildNode base.instanceId .C1 n i
            (indexedBuild base K root n (2*i) off).event
            (indexedBuild base K root n (2*i+1) (off+cellCount n)).event
            (indexedValue base K n (2*i)) (indexedValue base K n (2*i+1)) (indexedValue base K (n+1) i)
            false false (indexedValue base K (n+1) i,[])] ++ after) offset
        (by simpa only [indexedEvents,List.append_assoc] using eq)
    · exact ih (2*i+1) (off+cellCount n)
        (before ++ indexedEvents base K root n (2*i) off)
        ([SEvent.buildNode base.instanceId .C1 n i
            (indexedBuild base K root n (2*i) off).event
            (indexedBuild base K root n (2*i+1) (off+cellCount n)).event
            (indexedValue base K n (2*i)) (indexedValue base K n (2*i+1)) (indexedValue base K (n+1) i)
            false false (indexedValue base K (n+1) i,[])] ++ after)
        (by simp only [List.length_append,leftLen,offset])
        (by simpa only [indexedEvents,List.append_assoc] using eq)

#print axioms raw_received
#print axioms slice_event
#print axioms indexed_valid
end AspisRR.Round157
end
