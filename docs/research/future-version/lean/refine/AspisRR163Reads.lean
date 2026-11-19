import AspisRR163Joint

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount SourceHeights ReadOfKind)
attribute [local instance] Classical.propDecidable

theorem indexed_first (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (0,(indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) root) ∈
      ((indexedBuild σ) base K root n 0 0).leaves := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih => exact List.mem_append_left _ ih

theorem indexed_second (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (1,(indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) root) ∈
      ((indexedBuild σ) base K root (n+1) 0 0).leaves := by
  induction n with
  | zero => exact List.mem_append_right _ List.mem_cons_self
  | succ n ih => exact List.mem_append_left _ ih

theorem indexed_log_receipts (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) (a : Bytes) (v : State) (mem : (a,v) ∈ (indexedLog σ) base K n i) :
    (∃ j l, (j,l) ∈ ((indexedBuild σ) base K root n i off).leaves ∧
      SourceLeaf .C1 l ∧ a = l.address ∧ v = l.label) ∨
      ∃ q : NodeReceipt, q ∈ ((indexedBuild σ) base K root n i off).nodes 0 base.instanceId .C1 i ∧
        a = q.address x ∧ v = K a := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    cases eq
    exact Or.inl ⟨off,(indexedLeaf σ) base i (K ((indexedAddress σ) base i)) root,
      List.mem_cons_self,(indexed_leaf_source σ) ..,rfl,rfl⟩
  | succ n ih =>
    rcases List.mem_append.mp mem with old | last
    · rcases List.mem_append.mp old with left | right
      · rcases ih (2*i) off left with ⟨j,l,lmem,src,addr,value⟩ | ⟨q,qmem,addr,value⟩
        · exact Or.inl ⟨j,l,List.mem_append_left _ lmem,src,addr,value⟩
        · exact Or.inr ⟨q,List.mem_cons_of_mem _ (List.mem_append_left _ qmem),addr,value⟩
      · rcases ih (2*i+1) (off+cellCount n) right with ⟨j,l,lmem,src,addr,value⟩ | ⟨q,qmem,addr,value⟩
        · exact Or.inl ⟨j,l,List.mem_append_right _ lmem,src,addr,value⟩
        · exact Or.inr ⟨q,List.mem_cons_of_mem _ (List.mem_append_right _ qmem),addr,value⟩
    · have eq := List.mem_singleton.mp last
      cases eq
      refine Or.inr ⟨⟨0,off+cellCount n+cellCount n,base.instanceId,.C1,n,i,
        (indexedValue σ) base K n (2*i),(indexedValue σ) base K n (2*i+1)⟩,?_,rfl,rfl⟩
      change _ ∈ NodeReceipt.mk _ _ _ _ _ _
        ((indexedBuild σ) base K root n (2*i) off).root
        ((indexedBuild σ) base K root n (2*i+1) (off+cellCount n)).root :: _
      rw [(indexed_build_root σ),(indexed_build_root σ)]
      exact List.mem_cons_self

theorem indexed_no_challenge (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ (indexedLog σ) base K n 0 := by
  intro mem
  rcases (indexed_log_receipts σ) base K ((indexedValue σ) base K n 0) n 0 0 x _ _ mem with leaf | ⟨q,_,eq,_⟩
  · obtain ⟨j,l,_,src,eq,_⟩ := leaf
    have len := congrArg List.length eq
    have leaflen : l.address.length = 514 := by
      change ([16,l.tag] ++ l.payload ++ bytes l.salt).length = 514
      simp only [List.length_append,List.length_cons,List.length_nil,src.2,bytes_length,valueWidth]
    simp only [Fixed.challengeInput,List.length_append,List.length_singleton,bytes_length,leaflen] at len
    omega
  · have len := congrArg List.length eq
    simp [Fixed.challengeInput,NodeReceipt.address,Fixed.nodeAddress,Repaired.frameAddress,bytes_length] at len

theorem joint_heights (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (x : Public) (n : Nat) (eq : n = 18) :
    SourceHeights ((jointRun σ) base n K x) := by
  intro done id t height e root hit
  have old := (Round87.extended_structure ((indexedRun σ) base K n) _ done _
    (by intro a bad; cases bad)).mp hit
  rcases (indexed_run_lookup σ) base K n done _ old with own | ⟨_,marker⟩
  · exact False.elim own
  · cases marker
    exact eq

theorem joint_tree_read (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (mem : (a,v) ∈ (indexedLog σ) base (complete h.table H) n 0) :
    ∃ k, Round89.ReadOfKind x h (Round47.replay x h ((jointRun σ) base n (complete h.table H) x))
      ((jointLog σ) base n (complete h.table H) x) i a v k := by
  let K := complete h.table H
  let r := (indexedRun σ) base K n
  have agree : TableAgrees K h.table := by intro a v hit; simp [K,complete,hit]
  have wf := (indexed_run_wellformed σ) base K n x h agree
  have valid : ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).valid x h r
      base.instanceId .C1 ((indexedValue σ) base K n 0) 0 :=
    (indexed_valid σ) base K _ x h r agree (by rw [(indexed_run_reads σ)]; exact (indexed_log_consistent σ) base K n 0)
      n 0 0 [] _ rfl rfl
  let tail : List Event :=
    (Round77.buildLog K x ((indexedValue σ) base K n 0) Round87.payload 71).map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput
          (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload 71))),
       .opening ((indexedLeaf σ) base 0 (K ((indexedAddress σ) base 0)) ((indexedValue σ) base K n 0)),
       .opening ((indexedLeaf σ) base 1 (K ((indexedAddress σ) base 1)) ((indexedValue σ) base K n 0))]
  have validFull : ((indexedBuild σ) base K ((indexedValue σ) base K n 0) n 0 0).valid x h ((jointRun σ) base n K x)
      base.instanceId .C1 ((indexedValue σ) base K n 0) 0 :=
    Round87.extended_valid x h r tail base.instanceId .C1 _ _ 0 valid
  have heights := (joint_heights σ) base K x n height
  rcases (indexed_log_receipts σ) base K ((indexedValue σ) base K n 0) n 0 0 x a v mem with leaf | ⟨q,qmem,addr,value⟩
  · obtain ⟨j,l,lmem,src,addr,value⟩ := leaf
    obtain ⟨_,_,f,p,c,o,hit,recv⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ _ 0 j l
      validFull lmem
    have saved : Round49.Saved ((jointRun σ) base n K x) .C1 l :=
      ⟨f,p,c,o,List.mem_of_getElem? hit⟩
    exact ⟨.leaf,⟨⟨by rw [addr]; exact Frame.leaf .C1 l src,
      .C1,l,src,addr,value,saved⟩,heights⟩⟩
  · obtain ⟨_,le,re,f,p,c,o,hit⟩ := covered_node_event x h _ 0 base.instanceId .C1 _ _ 0 q validFull qmem
    obtain ⟨_,id,tree⟩ := Round55.nodes_metadata _ 0 base.instanceId .C1 0 q qmem
    have recv : receivedAt x h ((jointRun σ) base n K x) q.event (q.address x) f = v := by
      have old := (Round87.extended_structure r tail q.event _ (by intro a bad; cases bad)).mp hit
      change receivedAt x h (Round87.extend r tail) q.event (q.address x) f = v
      rw [Round87.extended_received x h r tail q.event (by
        have := (List.getElem?_eq_some_iff.mp old).1; omega)]
      have rr := (raw_received σ) K x h r agree
        (by rw [(indexed_run_reads σ)]; exact (indexed_log_consistent σ) base K n 0) q.event (q.address x)
      have fallback : f = K (q.address x) := by
        have rawmem : (q.address x,f) ∈ allReads x r.erase.events := by
          obtain ⟨pre,post,split,len⟩ := eventAt_split r q.event _ old
          simp only [SRun.erase,split,List.flatMap_append,SEvent.erase,List.flatMap_cons,
            allReads,List.flatMap_append,List.flatMap_cons,eventReads]
          exact List.mem_append_right _ (List.mem_cons_self)
        exact (by rw [(indexed_run_reads σ)] at rawmem; exact (indexed_log_consistent σ) base K n 0 _ rawmem)
      rw [fallback,rr]
      exact (by simpa only [NodeReceipt.address,Repaired.frameAddress] using (show K (q.address x) = v by rw [← addr]; exact value.symm))
    have addrX : a = q.address x := by simpa only [NodeReceipt.address,Repaired.frameAddress] using addr
    refine ⟨.node,⟨⟨?_,q.event,q.instanceId,q.tree,q.level,q.index,le,re,q.left,q.right,f,p,c,o,
      hit,addrX,?_⟩,heights⟩⟩
    · rw [addrX]; exact Frame.node _ _
    · change receivedAt x h ((jointRun σ) base n K x) q.event a f = v
      rw [addrX]
      exact recv

#print axioms indexed_first
#print axioms indexed_second
#print axioms indexed_log_receipts
#print axioms indexed_no_challenge
#print axioms joint_heights
#print axioms joint_tree_read
end AspisRR.Round163Core
end
