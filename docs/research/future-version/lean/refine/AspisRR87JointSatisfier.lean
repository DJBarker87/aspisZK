import AspisRR87RealCall

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round87
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85 Round86
attribute [local instance] Classical.propDecidable

/-- The public-input quantifier of the classifier is unrestricted, whereas
its initialization constructor explicitly requires SourcePublic. -/
theorem start_classification_requires_public (x : Public) (root v : State)
    (h : History) (call : JointCall SRun) (log : List (Bytes × State)) (i : Nat)
    (classified : ∃ k, ReadOfKind x h call log i
      (Fixed.semanticStartAddress x root) v k) : SourcePublic x := by
  obtain ⟨k,frame,_⟩ := classified
  have sig : Signature .initial (Fixed.semanticStartAddress x root) := by
    simp [Signature,octet,Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
      RawTranscriptFrameBytes.semanticDomain,RawTranscriptFrameBytes.lengthBytes,bytes_length]
  have eq := signatures_separate k .initial _ (frame_signature frame) sig
  subst k
  have extract : ∀ a, Frame x .initial a → SourcePublic x := by
    intro a f
    cases f with | initial r pub => exact pub
  exact extract _ frame

theorem own_transcript_read (x : Public) (h : History) (call : JointCall SRun)
    (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k : Kind)
    (kind : TranscriptKind k) (frame : Frame x k a)
    (own : OwnTranscript x call log i a v) : ReadOfKind x h call log i a v k := by
  rcases kind with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨frame,own⟩

theorem run_saved_left (base : Leaf) (K : Bytes → State) (x : Public) :
    Round49.Saved (callRun base K x) .C1 (left base (K (leafA base)) (rootValue base K)) := by
  apply (extended_saved _ _ _ _).mpr
  exact ⟨K (leafA base),false,false,(K (leafA base),[]),by simp only [pairRun,List.mem_cons]; exact Or.inl rfl⟩

theorem run_saved_right (base : Leaf) (K : Bytes → State) (x : Public) :
    Round49.Saved (callRun base K x) .C1 (right base (K (leafB base)) (rootValue base K)) := by
  apply (extended_saved _ _ _ _).mpr
  exact ⟨K (leafB base),false,false,(K (leafB base),[]),by simp only [pairRun,List.mem_cons]; exact Or.inr (Or.inl rfl)⟩

theorem run_node_received (base : Leaf) (x : Public) (h : History) (H : Bytes → State) :
    let K := complete h.table H
    receivedAt x h (callRun base K x) 2
      (Fixed.nodeAddress (K (leafA base)) (K (leafB base))) (rootValue base K) = rootValue base K := by
  dsimp only
  rw [show callRun base (complete h.table H) x = extend _ _ from rfl,
    extended_received x h _ _ 2 (by change 2 ≤ 4; omega)]
  have pv := pair_history_valid x h .C1
    (left base (complete h.table H (leafA base)) (rootValue base (complete h.table H)))
    (right base (complete h.table H (leafB base)) (rootValue base (complete h.table H)))
    (rootValue base (complete h.table H)) rfl rfl rfl rfl rfl (leaf_different base _ _ _)
    (complete_cached h H (leafA base)) (complete_cached h H (leafB base)) (complete_cached h H _)
  obtain ⟨v,p,c,o,hit,recv⟩ := pv.2.2.1
  have eq : rootValue base (complete h.table H) = v := by
    have mapped := congrArg (fun z : Option SEvent => z.map fun e => match e with
      | .buildNode _ _ _ _ _ _ _ _ answer _ _ _ => answer
      | _ => rootValue base (complete h.table H)) hit
    simpa [pairRun,SRun.eventAt] using mapped
  rw [← eq] at recv
  exact recv

theorem tree_read_classified (base : Leaf) (x : Public) (h : History) (H : Bytes → State)
    (i : Nat) (a : Bytes) (v : State)
    (mem : (a,v) ∈ prefixLog base (complete h.table H)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (callRun base (complete h.table H) x))
      (fullLog base (complete h.table H) x) i a v k := by
  let K := complete h.table H
  have ml := run_saved_left base K x
  have mr := run_saved_right base K x
  simp only [prefixLog,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.leaf,Frame.leaf .C1 _ (left_source base _ _),
      .C1,left base (K (leafA base)) (rootValue base K),left_source base _ _,rfl,rfl,ml⟩
  · exact ⟨.leaf,Frame.leaf .C1 _ (right_source base _ _),
      .C1,right base (K (leafB base)) (rootValue base K),right_source base _ _,rfl,rfl,mr⟩
  · exact ⟨.node,Frame.node _ _,2,base.instanceId,.C1,0,0,0,1,
      K (leafA base),K (leafB base),rootValue base K,false,false,(rootValue base K,[]),
      rfl,rfl,run_node_received base x h H⟩

theorem chain_read_classified (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (K : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (hit : (chainLog base K x)[i]? = some (a,v)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (callRun base K x)) (fullLog base K x) (3+i) a v k := by
  obtain ⟨le,value,addr⟩ := build_read K x (rootValue base K) payload 71 i a v hit
  have source : ∃ k, TranscriptKind k ∧ Frame x k a := by
    rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
    · rw [addr]
      exact ⟨.initial,Or.inl rfl,Frame.initial _ pub⟩
    · rw [addr]
      exact producing_source x pub _ _ i le
  obtain ⟨k,kind,frame⟩ := source
  refine ⟨k,own_transcript_read x h _ _ _ _ _ k kind frame ?_⟩
  refine ⟨rootValue base K,payload,i,source_payloads,⟨3,base.instanceId,1,2,run_marker base K x⟩,Or.inl ?_⟩
  rw [value]
  have chain := chain_prepend x (prefixLog base K) (chainLog base K x) _ payload i i _
    (build_chain_prefix K x _ payload i 71 le (by omega))
  exact Round77.chain_append x _ _ _ payload i (3+i) _ chain

theorem log_classified (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) (i : Nat) (a : Bytes) (v : State)
    (hit : (fullLog base (complete h.table H) x)[i]? = some (a,v)) :
    ∃ k, ReadOfKind x h (Round47.replay x h (callRun base (complete h.table H) x))
      (fullLog base (complete h.table H) x) i a v k := by
  let K := complete h.table H
  have prelen : (prefixLog base K).length = 3 := rfl
  have chainlen : (chainLog base K x).length = 72 := Round77.build_length K x _ payload 71
  change (fullLog base K x)[i]? = some (a,v) at hit
  simp only [fullLog,List.append_assoc] at hit
  by_cases pre : i < 3
  · rw [List.getElem?_append_left (by omega)] at hit
    exact tree_read_classified base x h H i a v (List.mem_of_getElem? hit)
  · rw [List.getElem?_append_right (by omega)] at hit
    simp only [prelen] at hit
    by_cases mid : i-3 < 72
    · rw [List.getElem?_append_left (by omega)] at hit
      have good := chain_read_classified base x pub h K (i-3) a v hit
      simpa only [show 3+(i-3)=i by omega] using good
    · rw [List.getElem?_append_right (by omega)] at hit
      simp only [chainlen] at hit
      have bound := (List.getElem?_eq_some_iff.mp hit).1
      change i-3-72 < 3 at bound
      have casesI : i=75 ∨ i=76 ∨ i=77 := by omega
      rcases casesI with rfl | rfl | rfl
      · have eq : (Fixed.challengeInput (challengeState base K x),K (Fixed.challengeInput (challengeState base K x))) = (a,v) := Option.some.inj hit
        cases eq
        refine ⟨.squeeze,own_transcript_read x h _ _ _ _ _ .squeeze
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Frame.squeeze _) ?_⟩
        refine ⟨rootValue base K,payload,71,source_payloads,⟨3,base.instanceId,1,2,run_marker base K x⟩,
          Or.inr ⟨74,challengeState base K x,Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)),by omega,?_,rfl⟩⟩
        exact Round77.chain_append x _ _ _ payload 71 74 _
          (chain_prepend x (prefixLog base K) (chainLog base K x) _ payload 71 71 _
            (Round77.build_chain K x _ payload 71 (by omega)))
      · have eq : (leafA base,K (leafA base)) = (a,v) := Option.some.inj hit
        cases eq
        exact tree_read_classified base x h H 76 _ _ (by simp [prefixLog,K])
      · have eq : (leafB base,K (leafB base)) = (a,v) := Option.some.inj hit
        cases eq
        exact tree_read_classified base x h H 77 _ _ (by simp [prefixLog,K])

theorem chained_extend (x : Public) (before middle after : List (Bytes × State))
    (good : Round77.LogTranscriptChained x middle)
    (pre : ∀ s v, (Fixed.challengeInput s,v) ∉ before)
    (post : ∀ s v, (Fixed.challengeInput s,v) ∉ after) :
    Round77.LogTranscriptChained x (before ++ middle ++ after) := by
  intro i s v hit
  rw [List.append_assoc] at hit
  by_cases a : i < before.length
  · rw [List.getElem?_append_left a] at hit
    exact False.elim (pre s v (List.mem_of_getElem? hit))
  · rw [List.getElem?_append_right (by omega)] at hit
    by_cases b : i-before.length < middle.length
    · rw [List.getElem?_append_left b] at hit
      obtain ⟨root,p,n,j,phase,earlier,chain⟩ := good (i-before.length) s v hit
      exact ⟨root,p,n,before.length+j,phase,by omega,
        Round77.chain_append x _ after root p n _ s (chain_prepend x before middle root p n j s chain)⟩
    · rw [List.getElem?_append_right (by omega)] at hit
      exact False.elim (post s v (List.mem_of_getElem? hit))

theorem prefix_no_challenge (base : Leaf) (K : Bytes → State) (s v : State) :
    (Fixed.challengeInput s,v) ∉ prefixLog base K := by
  simp only [prefixLog,List.mem_cons,List.not_mem_nil,or_false]
  rintro (eq | eq | eq)
  all_goals
    have len := congrArg (fun q : Bytes × State => q.1.length) eq
    simp only [leafA,leafB,left,right,Leaf.address,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput,Fixed.nodeAddress,Fixed.challengeInput,bytes_length,
      List.length_append,List.length_cons,List.length_nil,List.length_replicate] at len
    omega

theorem log_chained (base : Leaf) (K : Bytes → State) (x : Public) :
    Round77.LogTranscriptChained x (fullLog base K x) := by
  have middle := (Round77.chained_satisfier (rootValue base K) payload).2 () x
    Provenance.empty.history K
  simp only [Round77.chainedCode,eval_bind,Round77.build_eval,eval,
    Provenance.empty,complete,Option.getD_none] at middle
  have post : ∀ s v, (Fixed.challengeInput s,v) ∉
      [(leafA base,K (leafA base)),(leafB base,K (leafB base))] := by
    intro s v member
    apply prefix_no_challenge base K s v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with eq | eq
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl eq)))
  have result := chained_extend x (prefixLog base K)
    (chainLog base K x ++ [(Fixed.challengeInput (challengeState base K x),
      K (Fixed.challengeInput (challengeState base K x)))])
    [(leafA base,K (leafA base)),(leafB base,K (leafB base))] middle
    (prefix_no_challenge base K) post
  simpa only [fullLog,suffixLog,List.append_assoc,List.singleton_append] using result

/-- ONE joint code predicate. SourcePublic is checked before source-format
initialization; every history and oracle remains quantified, with cache hits.
The positive branch contains a depth-one C1 tree, its structured saves and
completion, the chain through the Q22 states, a challenge, and both openings. -/
theorem joint_satisfier (base : Leaf) : HonestRunsClassified' (code base) := by
  have wellformed : Round50.HonestCodeWellFormed (code base) := by
    intro seed x h H
    by_cases pub : SourcePublic x
    · simp only [code,if_pos pub,real_eval]
      have tree := run_wellformed base x h H
      exact ⟨tree_implies_commit x h _ tree,tree⟩
    · simpa only [code,if_neg pub,Round49.emptyCode,eval,Round47.replay] using
        (Round54.honest_satisfier.1 seed x h H)
  refine ⟨⟨⟨(h2_corrected_iff (code base)).mpr wellformed,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    by_cases pub : SourcePublic x
    · simpa only [code,if_pos pub,real_eval,Round47.replay] using
        run_structured base (complete h.table H) x
    · simpa only [code,if_neg pub,Round49.emptyCode,eval,Round47.replay] using
        (Round68.honest_satisfier.2 seed x h H)
  · intro seed x h H
    by_cases pub : SourcePublic x
    · simpa only [code,if_pos pub,real_eval] using log_chained base (complete h.table H) x
    · intro i s v hit
      simp [code,pub,eval] at hit
  · intro seed x h H i a v
    dsimp only
    intro hit
    by_cases pub : SourcePublic x
    · simp only [code,if_pos pub,real_eval] at hit ⊢
      obtain ⟨k,hk⟩ := log_classified base x pub h H i a v hit
      exact ⟨k,hk,fun j hj => read_kind_unique x h _ _ i a v j k hj hk⟩
    · simp [code,pub,eval] at hit

theorem joint_nonempty (base : Leaf) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    (eval (complete h.table H) (code base () x h)).1.length = 78 ∧
    (eval (complete h.table H) (code base () x h)).2.privateRun.eventAt 3 =
      some (.treeBuilt base.instanceId .C1 1 2 (rootValue base (complete h.table H))) := by
  simp only [code,if_pos pub,real_eval,Round47.replay]
  exact ⟨by simp [fullLog,prefixLog,chainLog,suffixLog,Round77.build_length],run_marker base _ x⟩

#print axioms chained_extend
#print axioms prefix_no_challenge
#print axioms log_chained
#print axioms joint_satisfier
#print axioms joint_nonempty

#print axioms start_classification_requires_public
#print axioms own_transcript_read
#print axioms run_saved_left
#print axioms run_saved_right
#print axioms run_node_received
#print axioms tree_read_classified
#print axioms chain_read_classified
#print axioms log_classified
end AspisRR.Round87
end
