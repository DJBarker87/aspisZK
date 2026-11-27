import AspisRR89JointTreeReads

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

theorem uniform_leaf_mem (base : Leaf) (K : Bytes → State) (n : Nat) :
    (uniformAddress base,K (uniformAddress base)) ∈ uniformLog base K n := by
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih => exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem joint_marker (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    (jointRun base n K x).eventAt (cellCount n) = some (.treeBuilt base.instanceId .C1 n
      (uniformBuild base K (uniformValue base K n) n 0 0).event (uniformValue base K n)) :=
  (Round87.extended_structure (uniformRun base K n) _ _ _ (by intro a eq; cases eq)).mpr
    (uniform_marker base K n)

theorem joint_chain_read (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (K : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x (uniformValue base K n) Round87.payload 71)[i]? = some (a,v)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (jointRun base n K x))
      (jointLog base n K x) (cellCount n+i) a v k := by
  obtain ⟨le,value,addr⟩ := Round87.build_read K x (uniformValue base K n) Round87.payload 71 i a v hit
  have source : ∃ k, Round87.TranscriptKind k ∧ Frame x k a := by
    rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
    · rw [addr]; exact ⟨.initial,Or.inl rfl,Frame.initial _ pub⟩
    · rw [addr]; exact Round87.producing_source x pub _ _ i le
  obtain ⟨k,kind,frame⟩ := source
  refine ⟨k,⟨Round87.own_transcript_read x h _ _ _ _ _ k kind frame ?_,joint_heights base K x n height⟩⟩
  refine ⟨uniformValue base K n,Round87.payload,i,Round87.source_payloads,
    ⟨cellCount n,base.instanceId,n,(uniformBuild base K (uniformValue base K n) n 0 0).event,joint_marker base n K x⟩,Or.inl ?_⟩
  rw [value]
  have chain := Round87.chain_prepend x (uniformLog base K n)
    (Round77.buildLog K x (uniformValue base K n) Round87.payload 71) _ Round87.payload i i _
    (Round87.build_chain_prefix K x _ Round87.payload i 71 le (by omega))
  rw [uniform_log_length] at chain
  exact Round77.chain_append x _ _ _ Round87.payload i (cellCount n+i) _ chain

theorem joint_log_classified (base : Leaf) (n : Nat) (height : n = 18)
    (x : Public) (pub : SourcePublic x) (h : History) (H : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (hit : (jointLog base n (complete h.table H) x)[i]? = some (a,v)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (jointRun base n (complete h.table H) x))
      (jointLog base n (complete h.table H) x) i a v k := by
  let K := complete h.table H
  have prelen := uniform_log_length base K n
  have midlen := Round77.build_length K x (uniformValue base K n) Round87.payload 71
  change (jointLog base n K x)[i]? = some (a,v) at hit
  simp only [jointLog,List.append_assoc] at hit
  by_cases pre : i < cellCount n
  · rw [List.getElem?_append_left (by omega)] at hit
    exact joint_tree_read base n height x h H i a v (List.mem_of_getElem? hit)
  · rw [List.getElem?_append_right (by omega)] at hit
    simp only [prelen] at hit
    by_cases mid : i-cellCount n < 72
    · rw [List.getElem?_append_left (by omega)] at hit
      have good := joint_chain_read base n height x pub h K (i-cellCount n) a v hit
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
        refine ⟨.squeeze,⟨Round87.own_transcript_read x h _ _ _ _ _ .squeeze
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Frame.squeeze _) ?_,joint_heights base K x n height⟩⟩
        refine ⟨uniformValue base K n,Round87.payload,71,Round87.source_payloads,
          ⟨cellCount n,base.instanceId,n,(uniformBuild base K (uniformValue base K n) n 0 0).event,joint_marker base n K x⟩,
          Or.inr ⟨cellCount n+71,Round77.buildState K x (uniformValue base K n) Round87.payload 71,
            Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)),by omega,?_,rfl⟩⟩
        apply Round77.chain_append
        have ch := Round87.chain_prepend x (uniformLog base K n)
          (Round77.buildLog K x (uniformValue base K n) Round87.payload 71) _ Round87.payload 71 71 _
          (Round77.build_chain K x _ Round87.payload 71 (by omega))
        simpa only [uniform_log_length] using ch
      · subst i
        have ix : cellCount n+73-cellCount n-72=1 := by omega
        rw [ix] at hit
        cases Option.some.inj hit
        exact joint_tree_read base n height x h H _ _ _ (uniform_leaf_mem base K n)
      · subst i
        have ix : cellCount n+74-cellCount n-72=2 := by omega
        rw [ix] at hit
        cases Option.some.inj hit
        exact joint_tree_read base n height x h H _ _ _ (uniform_leaf_mem base K n)

theorem joint_log_chained (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round77.LogTranscriptChained x (jointLog base n K x) := by
  have middle := (Round77.chained_satisfier (uniformValue base K n) Round87.payload).2 () x
    Provenance.empty.history K
  simp only [Round77.chainedCode,eval_bind,Round77.build_eval,eval,
    Provenance.empty,complete,Option.getD_none] at middle
  have post : ∀ s v, (Fixed.challengeInput s,v) ∉
      [(uniformAddress base,K (uniformAddress base)),(uniformAddress base,K (uniformAddress base))] := by
    intro s v mem
    apply uniform_no_challenge base K n x s v
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
    rw [mem]
    exact uniform_leaf_mem base K n
  have result := Round87.chained_extend x (uniformLog base K n)
    (Round77.buildLog K x (uniformValue base K n) Round87.payload 71 ++
      [(Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x (uniformValue base K n) Round87.payload 71)))])
    [(uniformAddress base,K (uniformAddress base)),(uniformAddress base,K (uniformAddress base))]
    middle (uniform_no_challenge base K n x) post
  simpa only [jointLog,List.append_assoc,List.singleton_append] using result

#print axioms uniform_leaf_mem
#print axioms joint_marker
#print axioms joint_chain_read
#print axioms joint_log_classified
#print axioms joint_log_chained
end AspisRR.Round89
end
