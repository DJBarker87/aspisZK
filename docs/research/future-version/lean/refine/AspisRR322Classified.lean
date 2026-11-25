import AspisRR322Roots

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320 AspisRR.Round321
open Round50 (TreeBuild)
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

open AspisRR.ReadScope
open Round84 (SourcePublic)
open Round89 (cellCount)

theorem joint_log_chained (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (K : Bytes → State) (x : Public) :
    Round77.LogTranscriptChained x ((jointLog node σ) base n K x) := by
  have middle := (Round77.chained_satisfier ((indexedValue node σ) base K n 0) Round87.payload).2 () x
    Provenance.empty.history K
  simp only [Round77.chainedCode,eval_bind,Round77.build_eval,eval,
    Provenance.empty,complete,Option.getD_none] at middle
  have post : ∀ s v, (Fixed.challengeInput s,v) ∉
      [((indexedAddress σ) base 0,K ((indexedAddress σ) base 0)),((indexedAddress σ) base 1,K ((indexedAddress σ) base 1))] := by
    intro s v mem
    have impossible (i : Nat) : Fixed.challengeInput s ≠ (indexedAddress σ) base i := by
      intro eq
      have len := congrArg List.length eq
      change (bytes s ++ [1]).length =
        ([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (σ base i)).length at len
      simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length] at len
      omega
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with h | h
    · exact impossible 0 h.1
    · exact impossible 1 h.1
  have result := Round87.chained_extend x ((indexedLog node σ) base K n 0)
    (Round77.buildLog K x ((indexedValue node σ) base K n 0) Round87.payload 71 ++
      [(Fixed.challengeInput (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71),
        K (Fixed.challengeInput (Round77.buildState K x ((indexedValue node σ) base K n 0) Round87.payload 71)))])
    [((indexedAddress σ) base 0,K ((indexedAddress σ) base 0)),((indexedAddress σ) base 1,K ((indexedAddress σ) base 1))]
    middle ((indexed_no_challenge node width σ) base K n x) post
  simpa only [jointLog,List.append_assoc,List.singleton_append] using result

theorem joint_structured (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (K : Bytes → State) (x : Public) :
    Round68.RunSavesStructured (jointRun node σ base n K x) := by
  intro l mem
  simp only [jointRun,Round87.extend,List.mem_append] at mem
  rcases mem with mem | tail
  · obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    rcases indexed_run_lookup node σ base K n j _ hit with own | ⟨_,eq⟩
    · exact own
    · cases eq
  · simp [Round320.queryEvent] at tail

def HonestCodeWellFormed {Seed : Type} (node : NodeAddress)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H,
    let r := (eval (complete h.table H) (code seed x h)).2.privateRun
    WellFormedCommit node x h r ∧ Round321.WellFormedTree node x h r

def RootsBuilt {Seed : Type} (node : NodeAddress)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H, CompletedRootsBody node x h
    (eval (complete h.table H) (code seed x h)).2.privateRun

/-- The retained corrected conjunction, with node-dependent clauses parameterised. -/
def HonestRunsClassified {Seed : Type} (node : NodeAddress)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  (((HonestCodeWellFormed node code ∧ RootsBuilt node code) ∧ Round68.SavesStructured code) ∧
    Round77.TranscriptChained code) ∧ Round321.HonestReadsClassified node code

theorem empty_tree (node : NodeAddress) (x : Public) (h : History) :
    Round321.WellFormedTree node x h ⟨[],[],none⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro t l saved
    obtain ⟨v,p,c,o,hit⟩ := saved
    cases hit
  · intro j id t level index le re left right v p c o hit
    simp [SRun.eventAt] at hit
  · intro done id t n e root hit
    simp [SRun.eventAt] at hit

/-- All histories and oracle completions, including the rejected-input branch. -/
theorem joint_satisfier (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (height : n = 18) :
    HonestRunsClassified node (jointCode node σ base n) := by
  have wf : HonestCodeWellFormed node (jointCode node σ base n) := by
    intro seed x h H
    by_cases pub : SourcePublic x
    · simp only [jointCode,if_pos pub,joint_eval]
      have tree := joint_wellformed node σ base n x h H
      exact ⟨tree_implies_commit node x h _ tree,tree⟩
    · simp only [jointCode,if_neg pub,eval,Round320.replay]
      exact ⟨tree_implies_commit node x h _ (empty_tree node x h),empty_tree node x h⟩
  refine ⟨⟨⟨⟨wf,?_⟩,?_⟩,?_⟩,joint_reads_classified node width head σ base n height⟩
  · intro seed x h H
    exact wellformed_completed node x h _ (wf seed x h H).2
  · intro seed x h H
    by_cases pub : SourcePublic x
    · simpa only [jointCode,if_pos pub,joint_eval,Round320.replay] using
        joint_structured node σ base n (complete h.table H) x
    · intro l mem
      simp [jointCode,pub,eval,Round320.replay] at mem
  · intro seed x h H
    by_cases pub : SourcePublic x
    · simpa only [jointCode,if_pos pub,joint_eval] using
        joint_log_chained node width σ base n (complete h.table H) x
    · intro i s v hit
      simp [jointCode,pub,eval] at hit

theorem published_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (σ : Leaf → Nat → State) (base : Leaf) :
    HonestRunsClassified node (publishedCode node σ base) := by
  have joint := joint_satisfier node width head σ base 18 rfl
  have old : HonestRunsClassified node (codeAt node σ base 18) :=
    ⟨⟨⟨⟨fun seed => joint.1.1.1.1 (),fun seed => joint.1.1.1.2 ()⟩,
      fun seed => joint.1.1.2 ()⟩,fun seed => joint.1.2 ()⟩,fun seed => joint.2 ()⟩
  have wf : HonestCodeWellFormed node (publishedCode node σ base) := by
    intro seed x h H
    simp only [publishedCode,published_eval]
    have tree := (wellformed_result node x h _
      (some (Round155.proofInput x (Round163Core.rootOf σ 18
        (eval (complete h.table H) (codeAt node σ base 18 seed x h)).2.privateRun)))).mpr
      (old.1.1.1.1 seed x h H).2
    exact ⟨tree_implies_commit node x h _ tree,tree⟩
  refine ⟨⟨⟨⟨wf,?_⟩,?_⟩,?_⟩,published_reads_classified node width head σ base⟩
  · intro seed x h H
    exact wellformed_completed node x h _ (wf seed x h H).2
  · intro seed x h H
    simp only [publishedCode,published_eval]
    exact old.1.1.2 seed x h H
  · intro seed x h H
    simp only [publishedCode,published_eval]
    exact old.1.2 seed x h H

/-- Actual history-dependent code; no assumption about the tape or campaign contents. -/
theorem callN_classified (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18) (tape : Nat → State) :
    HonestRunsClassified node (callCodeN node tape) := by
  let good (h : History) := published_classified node width head (Round196.saltsN tape h)
    (Round196.baseN h.replies.length)
  exact ⟨⟨⟨⟨fun seed x h H => (good h).1.1.1.1 seed x h H,
    fun seed x h H => (good h).1.1.1.2 seed x h H⟩,
    fun seed x h H => (good h).1.1.2 seed x h H⟩,
    fun seed x h H => (good h).1.2 seed x h H⟩,
    fun seed x h H => (good h).2 seed x h H⟩

theorem item29_call_classified (tape : Nat → State) :
    HonestRunsClassified item29Node (callCodeN item29Node tape) :=
  callN_classified item29Node item29_node_length item29_head tape

#print axioms joint_log_chained
#print axioms joint_structured
#print axioms empty_tree
#print axioms joint_satisfier
#print axioms published_classified
#print axioms callN_classified
#print axioms item29_call_classified
end AspisRR.Round322
end
