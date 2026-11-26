import AspisRR321ReplayFacts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round321
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.ReadScope AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320
attribute [local instance] Classical.propDecidable

open AspisRR.Round50 AspisRR.VisitTrace

open AspisRR.Round84
open Round89 (cellCount)

/-- Field notation for the parameterised validity predicate on the existing data carrier. -/
def _root_.AspisRR.Round50.TreeBuild.validAt {n : Nat} (b : TreeBuild n)
    (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) (i : Nat) : Prop :=
  treeValid node x h r id t root i b

def WellFormedTree (node : NodeAddress) (x : Public) (h : History) (r : SRun) : Prop :=
  (∀ t l, Round49.Saved r t l → ∃ (n : Nat) (b : TreeBuild n) (done : Nat),
    b.root = l.root ∧ b.validAt node x h r l.instanceId t l.root 0 ∧
    b.event < done ∧ r.eventAt done = some (.treeBuilt l.instanceId t n b.event l.root) ∧
    ∀ j q, (∃ v p c o, r.eventAt j = some (.commit t q v p c o) ∧
      q.instanceId = l.instanceId) ↔ (j,q) ∈ b.leaves) ∧
  (∀ j id t level index le re left right answer pole commit origin,
    r.eventAt j = some (.buildNode id t level index le re left right answer pole commit origin) →
    ∃ (n : Nat) (b : TreeBuild n) (done : Nat) (root : State),
      b.root = root ∧ b.validAt node x h r id t root 0 ∧ b.event < done ∧
      r.eventAt done = some (.treeBuilt id t n b.event root) ∧
      NodeReceipt.mk 0 j id t level index left right ∈ b.nodes 0 id t 0) ∧
  (∀ done id t n rootEvent root,
    r.eventAt done = some (.treeBuilt id t n rootEvent root) →
    ∃ b : TreeBuild n, b.event = rootEvent ∧ b.root = root ∧
      b.validAt node x h r id t root 0 ∧ rootEvent < done)


theorem wellFormedTree_old (x : Public) (h : History) (r : SRun) :
    WellFormedTree Fixed.nodeAddress x h r = Round50.WellFormedTree x h r := by
  simp only [WellFormedTree, Round50.WellFormedTree, TreeBuild.validAt, treeValid_old]

theorem indexed_raw_reads (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) :
    allReads node x (((indexedEvents node σ) base K root n i off).flatMap SEvent.erase) = (indexedLog node σ) base K n i := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [indexedEvents,List.flatMap_append,allReads,List.flatMap_append] at ih ⊢
    simp only [ih,indexedLog,List.flatMap_cons,List.flatMap_nil,SEvent.erase,
      Round320.eventReads,Round320.frameAddress,indexedValue,List.singleton_append]


theorem raw_received (node : NodeAddress) (σ : Leaf → Nat → State) (K : Bytes → State) (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads node x r.erase.events, av.2 = K av.1)
    (j : Nat) (a : Bytes) : receivedAt node x h r j a (K a) = K a := by
  have sub : (allReads node x ((r.events.take j).flatMap SEvent.erase)).Sublist
      (allReads node x r.erase.events) := by
    exact ((List.take_sublist j r.events).flatMap SEvent.erase).flatMap (Round320.eventReads node x)
  have ag := (events_exact node K x ⟨h.table,[],[],[],false⟩
    ((r.events.take j).flatMap SEvent.erase) agree
    (fun av mem => consistent av (sub.subset mem))).1
  change ((((r.events.take j).flatMap SEvent.erase).foldl (Round320.eventStep node x)
    ⟨h.table,[],[],[],false⟩).table a).getD (K a) = K a
  cases hit : (((r.events.take j).flatMap SEvent.erase).foldl (Round320.eventStep node x)
    ⟨h.table,[],[],[],false⟩).table a with
  | none => rfl
  | some v => exact ag a v hit

theorem slice_event (node : NodeAddress) (σ : Leaf → Nat → State) (r : SRun) (before after : List SEvent) (e : SEvent)
    (eq : r.events = before ++ e :: after) : r.eventAt before.length = some e := by
  simp [SRun.eventAt,eq]

theorem indexed_valid (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (x : Public) (h : History) (r : SRun)
    (agree : TableAgrees K h.table)
    (consistent : ∀ av ∈ allReads node x r.erase.events, av.2 = K av.1)
    (n i off : Nat) (before after : List SEvent) (offset : before.length = off)
    (eq : r.events = before ++ (indexedEvents node σ) base K root n i off ++ after) :
    ((indexedBuild node σ) base K root n i off).validAt node x h r base.instanceId .C1 root i := by
  induction n generalizing i off before after with
  | zero =>
    refine ⟨rfl,rfl,rfl,(indexedValue node σ) base K 0 i,false,false,((indexedValue node σ) base K 0 i,[]),?_,?_⟩
    · rw [← offset]
      exact (slice_event node σ) r before after _ (by simpa only [indexedEvents,List.append_assoc,List.singleton_append] using eq)
    · exact (raw_received node σ) K x h r agree consistent off ((indexedAddress σ) base i)
  | succ n ih =>
    have leftLen := (indexed_events_length node σ) base K root n (2*i) off
    have rightLen := (indexed_events_length node σ) base K root n (2*i+1) (off+cellCount n)
    have countPos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    have leftEvent := (indexed_build_event node σ) base K root n (2*i) off
    have rightEvent := (indexed_build_event node σ) base K root n (2*i+1) (off+cellCount n)
    refine ⟨?_,?_,?_,?_,?_⟩
    · change ((indexedBuild node σ) base K root n (2*i) off).event < off+cellCount n+cellCount n
      omega
    · change ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)).event < off+cellCount n+cellCount n
      omega
    · refine ⟨(indexedValue node σ) base K (n+1) i,false,false,((indexedValue node σ) base K (n+1) i,[]),?_,?_⟩
      · change r.eventAt (off+cellCount n+cellCount n) = some
          (.buildNode base.instanceId .C1 n i
            ((indexedBuild node σ) base K root n (2*i) off).event
            ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)).event
            ((indexedBuild node σ) base K root n (2*i) off).root
            ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)).root
            ((indexedValue node σ) base K (n+1) i) false false ((indexedValue node σ) base K (n+1) i,[]))
        rw [(indexed_build_root node σ),(indexed_build_root node σ)]
        have hit := (slice_event node σ) r
          (before ++ (indexedEvents node σ) base K root n (2*i) off ++
            (indexedEvents node σ) base K root n (2*i+1) (off+cellCount n)) after _
          (by simpa only [indexedEvents,List.append_assoc,List.singleton_append] using eq)
        simpa only [List.length_append,leftLen,rightLen,offset] using hit
      · simpa only [indexedBuild,(indexed_build_root node σ),indexedValue] using
          (raw_received node σ) K x h r agree consistent (off+cellCount n+cellCount n)
            (node ((indexedValue node σ) base K n (2*i)) ((indexedValue node σ) base K n (2*i+1)))
    · exact ih (2*i) off before
        ((indexedEvents node σ) base K root n (2*i+1) (off+cellCount n) ++
          [SEvent.buildNode base.instanceId .C1 n i
            ((indexedBuild node σ) base K root n (2*i) off).event
            ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)).event
            ((indexedValue node σ) base K n (2*i)) ((indexedValue node σ) base K n (2*i+1)) ((indexedValue node σ) base K (n+1) i)
            false false ((indexedValue node σ) base K (n+1) i,[])] ++ after) offset
        (by simpa only [indexedEvents,List.append_assoc] using eq)
    · exact ih (2*i+1) (off+cellCount n)
        (before ++ (indexedEvents node σ) base K root n (2*i) off)
        ([SEvent.buildNode base.instanceId .C1 n i
            ((indexedBuild node σ) base K root n (2*i) off).event
            ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)).event
            ((indexedValue node σ) base K n (2*i)) ((indexedValue node σ) base K n (2*i+1)) ((indexedValue node σ) base K (n+1) i)
            false false ((indexedValue node σ) base K (n+1) i,[])] ++ after)
        (by simp only [List.length_append,leftLen,offset])
        (by simpa only [indexedEvents,List.append_assoc] using eq)


def IndexedReceipt (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off j : Nat) (e : SEvent) : Prop :=
  match e with
  | .commit t l _ _ _ _ => t = .C1 ∧ l.instanceId = base.instanceId ∧ l.root = root ∧
      (off+j,l) ∈ ((indexedBuild node σ) base K root n i off).leaves
  | .buildNode id t level index _ _ left right _ _ _ _ =>
      id = base.instanceId ∧ t = .C1 ∧
        NodeReceipt.mk 0 (off+j) id t level index left right ∈
          ((indexedBuild node σ) base K root n i off).nodes 0 base.instanceId .C1 i
  | _ => False

theorem indexed_lookup (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off j : Nat) (e : SEvent)
    (hit : ((indexedEvents node σ) base K root n i off)[j]? = some e) :
    (IndexedReceipt node σ) base K root n i off j e := by
  induction n generalizing i off j with
  | zero =>
    cases j with
    | zero => cases Option.some.inj hit; exact ⟨rfl,rfl,rfl,by simp [indexedBuild,TreeBuild.leaves]⟩
    | succ j => simp [indexedEvents] at hit
  | succ n ih =>
    have lenL := (indexed_events_length node σ) base K root n (2*i) off
    have lenR := (indexed_events_length node σ) base K root n (2*i+1) (off+cellCount n)
    simp only [indexedEvents,List.append_assoc] at hit
    by_cases first : j < cellCount n
    · rw [List.getElem?_append_left (by omega)] at hit
      have receipt := ih (2*i) off j hit
      cases e <;> simp only [IndexedReceipt] at receipt ⊢
      · obtain ⟨rfl,id,rt,mem⟩ := receipt
        exact ⟨rfl,id,rt,List.mem_append_left _ mem⟩
      · obtain ⟨rfl,rfl,mem⟩ := receipt
        exact ⟨rfl,rfl,List.mem_cons_of_mem _ (List.mem_append_left _ mem)⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      simp only [lenL] at hit
      by_cases second : j-cellCount n < cellCount n
      · rw [List.getElem?_append_left (by omega)] at hit
        have receipt := ih (2*i+1) (off+cellCount n) (j-cellCount n) hit
        have idx : off+cellCount n+(j-cellCount n) = off+j := by omega
        cases e <;> simp only [IndexedReceipt] at receipt ⊢
        · obtain ⟨rfl,id,rt,mem⟩ := receipt
          rw [idx] at mem
          exact ⟨rfl,id,rt,List.mem_append_right _ mem⟩
        · obtain ⟨rfl,rfl,mem⟩ := receipt
          rw [idx] at mem
          exact ⟨rfl,rfl,List.mem_cons_of_mem _ (List.mem_append_right _ mem)⟩
      · rw [List.getElem?_append_right (by omega)] at hit
        simp only [lenR] at hit
        have bound := (List.getElem?_eq_some_iff.mp hit).1
        have atEnd : j-cellCount n-cellCount n = 0 := by change _ < 1 at bound; omega
        rw [atEnd] at hit
        cases Option.some.inj hit
        have idx : off+j = off+cellCount n+cellCount n := by omega
        refine ⟨rfl,rfl,?_⟩
        change NodeReceipt.mk 0 (off+j) base.instanceId .C1 n i
          ((indexedValue node σ) base K n (2*i)) ((indexedValue node σ) base K n (2*i+1)) ∈
          NodeReceipt.mk 0 (off+cellCount n+cellCount n) base.instanceId .C1 n i
            ((indexedBuild node σ) base K root n (2*i) off).root
            ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)).root :: _
        rw [idx,(indexed_build_root node σ),(indexed_build_root node σ)]
        exact List.mem_cons_self


theorem indexed_marker (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedRun node σ) base K n).eventAt (cellCount n) =
      some (.treeBuilt base.instanceId .C1 n
        ((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event ((indexedValue node σ) base K n 0)) := by
  simp [indexedRun,SRun.eventAt,List.getElem?_append_right,(indexed_events_length node σ)]

theorem indexed_run_lookup (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n j : Nat) (e : SEvent)
    (hit : ((indexedRun node σ) base K n).eventAt j = some e) :
    (IndexedReceipt node σ) base K ((indexedValue node σ) base K n 0) n 0 0 j e ∨
      j = cellCount n ∧ e = .treeBuilt base.instanceId .C1 n
        ((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event ((indexedValue node σ) base K n 0) := by
  change ((indexedRun node σ) base K n).events[j]? = some e at hit
  by_cases bound : j < cellCount n
  · rw [indexedRun,List.getElem?_append_left (by rw [(indexed_events_length node σ)]; exact bound)] at hit
    exact Or.inl ((indexed_lookup node σ) base K _ n 0 0 j e hit)
  · rw [indexedRun,List.getElem?_append_right (by rw [(indexed_events_length node σ)]; omega),(indexed_events_length node σ)] at hit
    have len := (List.getElem?_eq_some_iff.mp hit).1
    have eq : j-cellCount n = 0 := by change _ < 1 at len; omega
    rw [eq] at hit
    exact Or.inr ⟨by omega,(Option.some.inj hit).symm⟩

theorem indexed_run_reads (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) :
    allReads node x ((indexedRun node σ) base K n).erase.events = (indexedLog node σ) base K n 0 := by
  simpa only [indexedRun,SRun.erase,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,SEvent.erase,List.nil_append,List.append_nil] using
    (indexed_raw_reads node σ) base K ((indexedValue node σ) base K n 0) n 0 0 x

theorem indexed_run_wellformed (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat)
    (x : Public) (h : History) (agree : TableAgrees K h.table) :
    WellFormedTree node x h ((indexedRun node σ) base K n) := by
  let b := (indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0
  have consistent : ∀ av ∈ allReads node x ((indexedRun node σ) base K n).erase.events, av.2 = K av.1 := by
    rw [(indexed_run_reads node σ)]; exact (indexed_log_consistent node σ) base K n 0
  have valid : b.validAt node x h ((indexedRun node σ) base K n) base.instanceId .C1 ((indexedValue node σ) base K n 0) 0 :=
    (indexed_valid node σ) base K _ x h _ agree consistent n 0 0 [] _ rfl rfl
  have prior : b.event < cellCount n := by
    have ev := (indexed_build_event node σ) base K ((indexedValue node σ) base K n 0) n 0 0
    change b.event+1 = 0+cellCount n at ev
    omega
  have root : b.root = (indexedValue node σ) base K n 0 := indexed_build_root node σ ..
  refine ⟨?_,?_,?_⟩
  · intro t l saved
    obtain ⟨v,p,c,o,mem⟩ := saved
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rcases (indexed_run_lookup node σ) base K n j _ hit with own | ⟨_,bad⟩
    · obtain ⟨rfl,id,rt,lmem⟩ := own
      refine ⟨n,b,cellCount n,root.trans rt.symm,?_,prior,?_,?_⟩
      · simpa only [id,rt] using valid
      · simpa only [id,rt] using (indexed_marker node σ) base K n
      · intro k q
        constructor
        · rintro ⟨v,p,c,o,hit,_⟩
          rcases (indexed_run_lookup node σ) base K n k _ hit with own | ⟨_,bad⟩
          · simpa only [Nat.zero_add] using own.2.2.2
          · cases bad
        · intro mem
          obtain ⟨ids,_,v,p,c,o,hit,_⟩ := covered_leaf_receipt node x h _ base.instanceId .C1 _ b 0 k q valid mem
          exact ⟨v,p,c,o,hit,ids.trans id.symm⟩
    · cases bad
  · intro j id t level index le re left right v p c o hit
    rcases (indexed_run_lookup node σ) base K n j _ hit with own | ⟨_,bad⟩
    · obtain ⟨rfl,rfl,mem⟩ := own
      exact ⟨n,b,cellCount n,(indexedValue node σ) base K n 0,root,valid,prior,(indexed_marker node σ) base K n,by simpa using mem⟩
    · cases bad
  · intro done id t height e rootValue hit
    rcases (indexed_run_lookup node σ) base K n done _ hit with own | ⟨idx,eq⟩
    · exact False.elim own
    · subst done
      cases eq
      exact ⟨b,rfl,root,valid,prior⟩


/-- Concrete honest item-29 tree: receipt validity is established rather than assumed. -/
theorem item29_indexed_valid (σ : Leaf → Nat → State) (base : Leaf) (H : Bytes → State)
    (n : Nat) (x : Public) (h : History) :
    WellFormedTree item29Node x h (indexedRun item29Node σ base (complete h.table H) n) := by
  apply indexed_run_wellformed
  intro a v hit
  simp [complete, hit]

#print axioms wellFormedTree_old
#print axioms indexed_raw_reads
#print axioms raw_received
#print axioms slice_event
#print axioms indexed_valid
#print axioms indexed_lookup
#print axioms indexed_marker
#print axioms indexed_run_lookup
#print axioms indexed_run_reads
#print axioms indexed_run_wellformed
#print axioms item29_indexed_valid
end AspisRR.Round321
end
