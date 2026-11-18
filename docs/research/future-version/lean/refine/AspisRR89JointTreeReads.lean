import AspisRR89JointConstruction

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

theorem uniform_first (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (0,uniformLeaf base 0 (K (uniformAddress base)) root) ∈
      (uniformBuild base K root n 0 0).leaves := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih => exact List.mem_append_left _ ih

theorem uniform_second (base : Leaf) (K : Bytes → State) (root : State) (n : Nat) :
    (1,uniformLeaf base 1 (K (uniformAddress base)) root) ∈
      (uniformBuild base K root (n+1) 0 0).leaves := by
  induction n with
  | zero => exact List.mem_append_right _ List.mem_cons_self
  | succ n ih => exact List.mem_append_left _ ih

theorem uniform_log_receipts (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) (a : Bytes) (v : State) (mem : (a,v) ∈ uniformLog base K n) :
    (a = uniformAddress base ∧ v = K a) ∨
      ∃ q : NodeReceipt, q ∈ (uniformBuild base K root n i off).nodes 0 base.instanceId .C1 i ∧
        a = q.address x ∧ v = K a := by
  induction n generalizing i off with
  | zero =>
    have eq := List.mem_singleton.mp mem
    cases eq
    exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    rcases List.mem_append.mp mem with old | last
    · rcases List.mem_append.mp old with left | right
      · rcases ih (2*i) off left with leaf | ⟨q,qmem,addr,value⟩
        · exact Or.inl leaf
        · exact Or.inr ⟨q,List.mem_cons_of_mem _ (List.mem_append_left _ qmem),addr,value⟩
      · rcases ih (2*i+1) (off+cellCount n) right with leaf | ⟨q,qmem,addr,value⟩
        · exact Or.inl leaf
        · exact Or.inr ⟨q,List.mem_cons_of_mem _ (List.mem_append_right _ qmem),addr,value⟩
    · have eq := List.mem_singleton.mp last
      cases eq
      refine Or.inr ⟨⟨0,off+cellCount n+cellCount n,base.instanceId,.C1,n,i,
        uniformValue base K n,uniformValue base K n⟩,?_,rfl,rfl⟩
      change _ ∈ NodeReceipt.mk _ _ _ _ _ _
        (uniformBuild base K root n (2*i) off).root
        (uniformBuild base K root n (2*i+1) (off+cellCount n)).root :: _
      rw [uniform_build_root,uniform_build_root]
      exact List.mem_cons_self

theorem uniform_no_challenge (base : Leaf) (K : Bytes → State) (n : Nat) (x : Public) (s v : State) :
    (Fixed.challengeInput s,v) ∉ uniformLog base K n := by
  intro mem
  rcases uniform_log_receipts base K (uniformValue base K n) n 0 0 x _ _ mem with leaf | ⟨q,_,eq,_⟩
  · have len := congrArg List.length leaf.1
    change (bytes s ++ [1]).length =
      ([16,treeTag .C1] ++ List.replicate 480 0 ++ bytes base.salt).length at len
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length] at len
    omega
  · have len := congrArg List.length eq
    simp [Fixed.challengeInput,NodeReceipt.address,Fixed.nodeAddress,Repaired.frameAddress,bytes_length] at len

theorem joint_heights (base : Leaf) (K : Bytes → State) (x : Public) (n : Nat) (eq : n = 18) :
    SourceHeights (jointRun base n K x) := by
  intro done id t height e root hit
  have old := (Round87.extended_structure (uniformRun base K n) _ done _
    (by intro a bad; cases bad)).mp hit
  rcases uniform_run_lookup base K n done _ old with own | ⟨_,marker⟩
  · exact False.elim own
  · cases marker
    exact eq

theorem joint_tree_read (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (mem : (a,v) ∈ uniformLog base (complete h.table H) n) :
    ∃ k, ReadOfKind x h (Round47.replay x h (jointRun base n (complete h.table H) x))
      (jointLog base n (complete h.table H) x) i a v k := by
  let K := complete h.table H
  let r := uniformRun base K n
  have agree : TableAgrees K h.table := by intro a v hit; simp [K,complete,hit]
  have wf := uniform_run_wellformed base K n x h agree
  have valid : (uniformBuild base K (uniformValue base K n) n 0 0).valid x h r
      base.instanceId .C1 (uniformValue base K n) 0 :=
    uniform_valid base K _ x h r agree (by rw [uniform_run_reads]; exact uniform_log_consistent base K n)
      n 0 0 [] _ rfl rfl
  let tail : List Event :=
    (Round77.buildLog K x (uniformValue base K n) Round87.payload 71).map (Round87.queryEvent x) ++
      [Round87.queryEvent x (Fixed.challengeInput
          (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71))),
       .opening (uniformLeaf base 0 (K (uniformAddress base)) (uniformValue base K n)),
       .opening (uniformLeaf base 1 (K (uniformAddress base)) (uniformValue base K n))]
  have validFull : (uniformBuild base K (uniformValue base K n) n 0 0).valid x h (jointRun base n K x)
      base.instanceId .C1 (uniformValue base K n) 0 :=
    Round87.extended_valid x h r tail base.instanceId .C1 _ _ 0 valid
  have heights := joint_heights base K x n height
  rcases uniform_log_receipts base K (uniformValue base K n) n 0 0 x a v mem with leaf | ⟨q,qmem,addr,value⟩
  · obtain ⟨rfl,rfl⟩ := leaf
    let l := uniformLeaf base 0 (K (uniformAddress base)) (uniformValue base K n)
    obtain ⟨_,_,f,p,c,o,hit,recv⟩ := covered_leaf_receipt x h _ base.instanceId .C1 _ _ 0 0 l
      validFull (uniform_first base K _ n)
    have saved : Round49.Saved (jointRun base n K x) .C1 l :=
      ⟨f,p,c,o,List.mem_of_getElem? hit⟩
    exact ⟨.leaf,⟨⟨Frame.leaf .C1 l (uniform_leaf_source ..),.C1,l,uniform_leaf_source ..,rfl,rfl,saved⟩,heights⟩⟩
  · obtain ⟨_,le,re,f,p,c,o,hit⟩ := covered_node_event x h _ 0 base.instanceId .C1 _ _ 0 q validFull qmem
    obtain ⟨_,id,tree⟩ := Round55.nodes_metadata _ 0 base.instanceId .C1 0 q qmem
    have recv : receivedAt x h (jointRun base n K x) q.event (q.address x) f = v := by
      have old := (Round87.extended_structure r tail q.event _ (by intro a bad; cases bad)).mp hit
      change receivedAt x h (Round87.extend r tail) q.event (q.address x) f = v
      rw [Round87.extended_received x h r tail q.event (by
        have := (List.getElem?_eq_some_iff.mp old).1; omega)]
      have rr := raw_received K x h r agree
        (by rw [uniform_run_reads]; exact uniform_log_consistent base K n) q.event (q.address x)
      have fallback : f = K (q.address x) := by
        have rawmem : (q.address x,f) ∈ allReads x r.erase.events := by
          obtain ⟨pre,post,split,len⟩ := eventAt_split r q.event _ old
          simp only [SRun.erase,split,List.flatMap_append,SEvent.erase,List.flatMap_cons,
            allReads,List.flatMap_append,List.flatMap_cons,eventReads] 
          exact List.mem_append_right _ (List.mem_cons_self)
        exact (by rw [uniform_run_reads] at rawmem; exact uniform_log_consistent base K n _ rawmem)
      rw [fallback,rr]
      exact (by simpa only [NodeReceipt.address,Repaired.frameAddress] using (show K (q.address x) = v by rw [← addr]; exact value.symm))
    have addrX : a = q.address x := by simpa only [NodeReceipt.address,Repaired.frameAddress] using addr
    refine ⟨.node,⟨⟨?_,q.event,q.instanceId,q.tree,q.level,q.index,le,re,q.left,q.right,f,p,c,o,
      hit,addrX,?_⟩,heights⟩⟩
    · rw [addrX]; exact Frame.node _ _
    · change receivedAt x h (jointRun base n K x) q.event a f = v
      rw [addrX]
      exact recv

#print axioms uniform_first
#print axioms uniform_second
#print axioms uniform_log_receipts
#print axioms uniform_no_challenge
#print axioms joint_heights
#print axioms joint_tree_read
end AspisRR.Round89
end
