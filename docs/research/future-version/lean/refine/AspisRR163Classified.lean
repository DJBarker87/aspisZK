import AspisRR163Chain

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount HonestRunsClassified)
attribute [local instance] Classical.propDecidable

theorem joint_wellformed (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    WellFormedTree x h ((jointRun σ) base n (complete h.table H) x) := by
  apply Round87.extended_wellformed
  apply (indexed_run_wellformed σ)
  intro a v hit
  simp [complete,hit]

theorem joint_structured (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round68.RunSavesStructured ((jointRun σ) base n K x) := by
  intro l mem
  simp only [(jointRun σ),Round87.extend,List.mem_append] at mem
  rcases mem with mem | tail
  · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rcases (indexed_run_lookup σ) base K n j _ hit with own | ⟨_,eq⟩
    · exact own
    · cases eq
  · simp [Round87.queryEvent] at tail

/-- One (code σ), ALL histories and oracles, including planted cache hits.
The only height premise is the fixed source classification, n=18. -/
theorem joint_satisfier (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18) :
    Round89.HonestRunsClassified ((jointCode σ) base n) := by
  have wf : Round50.HonestCodeWellFormed ((jointCode σ) base n) := by
    intro seed x h H
    by_cases pub : SourcePublic x
    · simp only [(jointCode σ),if_pos pub,(joint_eval σ)]
      have tree := (joint_wellformed σ) base n x h H
      exact ⟨Round86.tree_implies_commit x h _ tree,tree⟩
    · simpa only [(jointCode σ),if_neg pub,Round49.emptyCode,eval,Round47.replay] using
        (Round54.honest_satisfier.1 seed x h H)
  refine ⟨⟨⟨(Round86.h2_corrected_iff ((jointCode σ) base n)).mpr wf,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    by_cases pub : SourcePublic x
    · simpa only [(jointCode σ),if_pos pub,(joint_eval σ),Round47.replay] using (joint_structured σ) base n (complete h.table H) x
    · simpa only [(jointCode σ),if_neg pub,Round49.emptyCode,eval,Round47.replay] using
        (Round68.honest_satisfier.2 seed x h H)
  · intro seed x h H
    by_cases pub : SourcePublic x
    · simpa only [(jointCode σ),if_pos pub,(joint_eval σ)] using (joint_log_chained σ) base n (complete h.table H) x
    · intro i s v hit; simp [(jointCode σ),pub,eval] at hit
  · intro seed x h H i a v
    dsimp only
    intro hit
    by_cases pub : SourcePublic x
    · simp only [(jointCode σ),if_pos pub,(joint_eval σ)] at hit ⊢
      obtain ⟨k,hk⟩ := (joint_log_classified σ) base n height x pub h H i a v hit
      exact ⟨k,hk,fun j hj => Round84.read_kind_unique x h _ _ i a v j k hj.1 hk.1⟩
    · simp [(jointCode σ),pub,eval] at hit

theorem query_events_reads (σ : Leaf → Nat → State) (x : Public) (log : List (Bytes × State))
    (frameable : ∀ av ∈ log, ∃ f : OwnFrame, frameAddress x f = av.1) :
    allReads x (log.map (Round87.queryEvent x)) = log := by
  induction log with
  | nil => rfl
  | cons av log ih =>
    have addr := Round87.frameFor_address x av.1 (frameable av (by simp))
    have rest := ih (fun q mem => frameable q (by simp [mem]))
    simpa only [List.map_cons,allReads,List.flatMap_cons,Round87.queryEvent,eventReads,addr,
      List.singleton_append] using congrArg (List.cons av) rest

theorem joint_raw_log (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) (pub : SourcePublic x) :
    allReads x ((jointRun σ) base n K x).erase.events = (jointLog σ) base n K x := by
  have frameable : ∀ av ∈ Round77.buildLog K x ((indexedValue σ) base K n 0) Round87.payload 71,
      ∃ f : OwnFrame, frameAddress x f = av.1 := by
    intro av mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨le,value,addr⟩ := Round87.build_read K x ((indexedValue σ) base K n 0) Round87.payload 71 i av.1 av.2 hit
    rcases addr with ⟨zero,addr⟩ | ⟨j,eq,addr⟩
    · exact ⟨.start _,addr.symm⟩
    · obtain ⟨k,kind,fr⟩ := Round87.producing_source x pub ((indexedValue σ) base K n 0)
        (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload j) i le
      rw [← addr] at fr
      exact Round87.frameable x av.1 k kind fr
  have chain := (query_events_reads σ) x _ frameable
  have challenge := Round87.frameFor_address x
    (Fixed.challengeInput (Round77.buildState K x ((indexedValue σ) base K n 0) Round87.payload 71))
    ⟨.challenge _,rfl⟩
  have preReads := (indexed_run_reads σ) base K n x
  simp only [allReads] at chain preReads
  simp only [SRun.erase] at preReads
  have labels (i : Nat) : ((indexedLeaf σ) base i (K ((indexedAddress σ) base i)) ((indexedValue σ) base K n 0)).label =
      K ((indexedAddress σ) base i) := rfl
  simp only [(jointRun σ),Round87.extend,SRun.erase,List.flatMap_append,Round87.ordinary_erasure,
    allReads,List.flatMap_append,chain,preReads,List.flatMap_cons,List.flatMap_nil,eventReads,
    Round87.queryEvent,challenge,(indexed_leaf_address σ),labels,(jointLog σ),
    List.singleton_append,List.nil_append,List.append_assoc]

theorem joint_replay_log (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (pub : SourcePublic x)
    (h : History) (H : Bytes → State) :
    (eval (complete h.table H) ((jointCode σ) base n () x h)).2.log =
      (eval (complete h.table H) ((jointCode σ) base n () x h)).1 := by
  let K := complete h.table H
  have agree : TableAgrees K h.table := by intro a v hit; simp [K,complete,hit]
  have consistent : ∀ av ∈ (jointLog σ) base n K x, av.2 = K av.1 := by
    have raw := FS.eval_consistent K ((jointProgram σ) base n x h)
    rw [(joint_eval σ)] at raw
    exact raw
  have raw := (joint_raw_log σ) base n K x pub
  have exactRun := Round87.events_exact K x ⟨h.table,[],[],[],false⟩ ((jointRun σ) base n K x).erase.events
    agree (by rw [raw]; exact consistent)
  simp only [(jointCode σ),if_pos pub,(joint_eval σ),Round47.replay,PVSim.Round23.replay,execute]
  simpa only [List.nil_append,raw] using exactRun.2

#print axioms joint_wellformed
#print axioms joint_structured
#print axioms joint_satisfier
#print axioms query_events_reads
#print axioms joint_raw_log
#print axioms joint_replay_log
end AspisRR.Round163Core
end
