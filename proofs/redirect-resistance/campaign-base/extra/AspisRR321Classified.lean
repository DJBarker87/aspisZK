import AspisRR321ReadFacts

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
open Round89 (cellCount SourceHeights)

theorem frame_transcript (node : NodeAddress) (x : Public) (k : Kind) (a : Bytes)
    (kind : Round87.TranscriptKind k) (fr : Round84.Frame x k a) : Frame node x k a := by
  rcases kind with rfl | rfl | rfl | rfl | rfl | rfl
  · cases fr with | initial root pub => exact .initial root pub
  · cases fr with | reseed s => exact .reseed s
  · cases fr with | semantic s row n tag raw shape width => exact .semantic s row n tag raw shape width
  · cases fr with | opening s row n raw shape width => exact .opening s row n raw shape width
  · cases fr with | advance s => exact .advance s
  · cases fr with | squeeze s => exact .squeeze s

theorem producing_source (node : NodeAddress) (x : Public) (pub : SourcePublic x)
    (root s : State) (n : Nat) (bound : n ≤ 71) :
    ∃ k, Round87.TranscriptKind k ∧ Frame node x k (Round77.producingInput x root Round87.payload n s) := by
  obtain ⟨k,kind,fr⟩ := Round87.producing_source x pub root s n bound
  exact ⟨k,kind,frame_transcript node x k _ kind fr⟩

theorem own_transcript_read (node : NodeAddress) (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
    (kind : Round87.TranscriptKind k) (frame : Frame node x k a)
    (own : OwnTranscript x call log i a v) : ReadOfKindCore node x h call log i a v k := by
  rcases kind with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨frame,own⟩

theorem indexed_leaf_mem (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedAddress σ) base 0,K ((indexedAddress σ) base 0)) ∈ (indexedLog node σ) base K n 0 := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih => exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem indexed_second_mem (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    ((indexedAddress σ) base 1,K ((indexedAddress σ) base 1)) ∈ (indexedLog node σ) base K (n+1) 0 := by
  induction n with
  | zero => exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  | succ n ih => exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem joint_marker (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    ((jointRun node σ) base n K x).eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
      ((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event ((indexedValue node σ) base K n 0)) :=
  (Round87.extended_structure ((indexedRun node σ) base K n) _ _ _ (by intro a eq; cases eq)).mpr
    ((indexed_marker node σ) base K n)

theorem joint_chain_read (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (K : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71)[i]? = some (a,v)) :
    ∃ k, ReadOfKind node x h (Round320.replay node x h ((jointRun node σ) base n K x))
      ((jointLog node σ) base n K x) (cellCount n+i) a v k := by
  obtain ⟨le,value,addr⟩ := Round87.build_read K x ((indexedValue node σ) base K n 0) Round87.payload 71 i a v hit
  have source : ∃ k, Round87.TranscriptKind k ∧ Frame node x k a := by
    rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
    · rw [addr]; exact ⟨.initial,Or.inl rfl,Frame.initial _ pub⟩
    · rw [addr]; exact producing_source node x pub _ _ i le
  obtain ⟨k,kind,frame⟩ := source
  refine ⟨k,⟨own_transcript_read node x h _ _ _ _ _ k kind frame ?_,(joint_heights node σ) base K x n height⟩⟩
  refine ⟨(indexedValue node σ) base K n 0,Round87.payload,i,Round87.source_payloads,
    ⟨cellCount n,base.instanceId,n,((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event,(joint_marker node σ) base n K x⟩,Or.inl ?_⟩
  rw [value]
  have chain := Round87.chain_prepend x ((indexedLog node σ) base K n 0)
    (Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71) _ Round87.payload i i _
    (Round87.build_chain_prefix K x _ Round87.payload i 71 le (by omega))
  rw [(indexed_log_length node σ)] at chain
  exact Round77.chain_append x _ _ _ Round87.payload i (cellCount n+i) _ chain

theorem joint_log_classified (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : ((jointLog node σ) base n (complete h.table H) x)[i]? = some (a,v)) :
    ∃ k, ReadOfKind node x h (Round320.replay node x h ((jointRun node σ) base n (complete h.table H) x))
      ((jointLog node σ) base n (complete h.table H) x) i a v k := by
  let K := complete h.table H
  have prelen := (indexed_log_length node σ) base K n 0
  have midlen := Round77.build_length K x ((indexedValue node σ) base K n 0) Round87.payload 71
  change ((jointLog node σ) base n K x)[i]? = some (a,v) at hit
  simp only [jointLog,List.append_assoc] at hit
  by_cases pre : i < cellCount n
  · rw [List.getElem?_append_left (by omega)] at hit
    exact (joint_tree_read node σ) base n height x h H i a v (List.mem_of_getElem? hit)
  · rw [List.getElem?_append_right (by omega)] at hit
    simp only [prelen] at hit
    by_cases mid : i-cellCount n < 72
    · rw [List.getElem?_append_left (by omega)] at hit
      have good := (joint_chain_read node σ) base n height x pub h K (i-cellCount n) a v hit
      simpa only [show cellCount n+(i-cellCount n)=i by omega] using good
    · rw [List.getElem?_append_right (by omega)] at hit
      simp only [midlen] at hit
      have bound := (List.getElem?_eq_some_iff.mp hit).1
      change i-cellCount n-72 < 3 at bound
      have casesI : i=cellCount n+72 ∨ i=cellCount n+73 ∨ i=cellCount n+74 := by omega
      rcases casesI with eq | eq | eq
      · subst i
        have ix : cellCount n+72-cellCount n-72=0 := by omega
        rw [ix] at hit
        cases Option.some.inj hit
        refine ⟨.squeeze,⟨own_transcript_read node x h _ _ _ _ _ .squeeze
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Frame.squeeze _) ?_,(joint_heights node σ) base K x n height⟩⟩
        refine ⟨(indexedValue node σ) base K n 0,Round87.payload,71,Round87.source_payloads,
          ⟨cellCount n,base.instanceId,n,((indexedBuild node σ) base K ((indexedValue node σ) base K n 0) n 0 0).event,(joint_marker node σ) base n K x⟩,
          Or.inr ⟨cellCount n+71,Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71,
            Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)),by omega,?_,rfl⟩⟩
        apply Round77.chain_append
        have ch := Round87.chain_prepend x ((indexedLog node σ) base K n 0)
          (Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71) _ Round87.payload 71 71 _
          (Round77.build_chain K x _ Round87.payload 71 (by omega))
        simpa only [(indexed_log_length node σ)] using ch
      · subst i
        have ix : cellCount n+73-cellCount n-72=1 := by omega
        rw [ix] at hit
        cases Option.some.inj hit
        exact (joint_tree_read node σ) base n height x h H _ _ _ ((indexed_leaf_mem node σ) base K n)
      · subst i
        have ix : cellCount n+74-cellCount n-72=2 := by omega
        rw [ix] at hit
        cases Option.some.inj hit
        have leafMem : ((indexedAddress σ) base 1,K ((indexedAddress σ) base 1)) ∈ (indexedLog node σ) base K n 0 := by
          rw [height]; exact (indexed_second_mem node σ) base K 17
        exact (joint_tree_read node σ) base n height x h H _ _ _ leafMem


/-- Source-width classification at every issued read, including cached replies. -/
theorem joint_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18) :
    HonestReadsClassified node (jointCode node σ base n) := by
  intro seed x h H i a v
  dsimp only
  intro hit
  by_cases pub : SourcePublic x
  · simp only [jointCode, if_pos pub, joint_eval] at hit ⊢
    obtain ⟨k,hk⟩ := joint_log_classified node σ base n height x pub h H i a v hit
    exact ⟨k,hk,fun j hj => read_kind_unique node width head x h _ _ i a v j k hj hk⟩
  · simp [jointCode,pub,eval] at hit

/-- Publication changes only the reply and result; read classification is unchanged. -/
theorem read_published (node : NodeAddress) (σ : Leaf → Nat → State)
    (n : Nat) (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind) :
    ReadOfKind node x h (Round163Core.publish σ n x call) log i a v k ↔
      ReadOfKind node x h call log i a v k := by
  cases k <;> rfl

theorem published_reads_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) :
    HonestReadsClassified node (publishedCode node σ base) := by
  intro seed x h H i a v
  dsimp only
  simp only [publishedCode, published_eval]
  intro hit
  have good := joint_reads_classified node width head σ base 18 rfl () x h H i a v hit
  obtain ⟨k,hk,unique⟩ := good
  refine ⟨k,(read_published node σ 18 x h _ _ i a v k).mpr hk,?_⟩
  intro j hj
  exact unique j ((read_published node σ 18 x h _ _ i a v j).mp hj)

/-- The actual per-call code at item 29, for every tape, history and oracle. -/
theorem item29_call_reads_classified (tape : Nat → State) (seed : Fin 1)
    (x : Public) (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (hit : (eval (complete h.table H) (callCodeN item29Node tape seed x h)).1[i]? = some (a,v)) :
    ∃! k, ReadOfKind item29Node x h
      (eval (complete h.table H) (callCodeN item29Node tape seed x h)).2
      (eval (complete h.table H) (callCodeN item29Node tape seed x h)).1 i a v k :=
  published_reads_classified item29Node item29_node_length item29_head
    (Round196.saltsN tape h) (Round196.baseN h.replies.length) seed x h H i a v hit

#print axioms frame_transcript
#print axioms producing_source
#print axioms own_transcript_read
#print axioms indexed_leaf_mem
#print axioms indexed_second_mem
#print axioms joint_marker
#print axioms joint_chain_read
#print axioms joint_log_classified
#print axioms joint_reads_classified
#print axioms read_published
#print axioms published_reads_classified
#print axioms item29_call_reads_classified
end AspisRR.Round321
end
