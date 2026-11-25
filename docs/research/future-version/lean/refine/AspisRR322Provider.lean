import AspisRR321Visits

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round322
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round320 AspisRR.Round321
open Round89 (cellCount)
open Round155 (outputs outputs_witness outputs_isLaw outputs_score runLaw reads_final)
attribute [local instance] Classical.propDecidable

/-- The table is the fold of the same issued reads, for any node grammar. -/
theorem events_final (node : NodeAddress) (K : Bytes → State) (x : Public)
    (s : Acc) (es : List Event) (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads node x es, q.2 = K q.1) :
    (es.foldl (Round320.eventStep node x) s).table =
      LazyContext.finalTable s.table (allReads node x es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hc : ∀ q ∈ Round320.eventReads node x e, q.2 = K q.1 :=
      fun q hq => consistent q (List.mem_append_left _ hq)
    have ag : TableAgrees K (Round320.eventStep node x s e).table := by
      rw [step_table_reads]
      exact (Round87.reads_exact K s _ agree hc).1
    have tab : (Round320.eventStep node x s e).table =
        LazyContext.finalTable s.table (Round320.eventReads node x e) := by
      rw [step_table_reads]; exact reads_final K s _ agree hc
    rw [List.foldl_cons,ih _ ag (fun q hq => consistent q (List.mem_append_right _ hq)),tab]
    simp only [Round321.allReads,List.flatMap_cons,LazyContext.finalTable,List.foldl_append]

/-- All histories, including cached answers and the public-input rejection branch. -/
theorem providerAt (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    ChronologicalProviderFixed 1 (cellCount n+75) (codeAt node σ base n) := by
  refine ⟨by omega,?_⟩
  intro seed x h H
  by_cases pub : Round84.SourcePublic x
  · have logged := joint_replay_log node σ base n x pub h H
    have consis := FS.eval_consistent (complete h.table H) (jointProgram node σ base n x h)
    rw [joint_eval] at consis
    have tab := events_final node (complete h.table H) x ⟨h.table,[],[],[],false⟩
      (jointRun node σ base n (complete h.table H) x).erase.events
      (by intro a v hit; change h.table a = some v at hit; simp only [complete,hit,Option.getD_some])
      (by rw [joint_raw_log node σ base n _ x pub]; exact consis)
    simp only [codeAt,jointCode,if_pos pub,joint_eval] at logged ⊢
    refine ⟨logged,?_,?_⟩
    · simpa only [Round320.replay,execute_eq_raw,rawExecute,
        joint_raw_log node σ base n _ x pub] using tab
    · simp only [jointLog,List.length_append,indexed_log_length,
        Round77.build_length,List.length_cons,List.length_nil]
      omega
  · simp only [codeAt,jointCode,if_neg pub,eval,Round320.replay,Round320.execute,
      SRun.erase,List.flatMap_nil,List.foldl_nil,LazyContext.finalTable,List.length_nil,
      Nat.zero_le,and_self,true_and]

theorem published_provider (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) (publishedCode node σ base) := by
  refine ⟨by omega,?_⟩
  intro seed x h H
  change _ = _ ∧ _ = _ ∧ _ ≤ _
  rw [show publishedCode node σ base seed x h = publishedCodeAt node σ base 18 seed x h from rfl,
    published_eval]
  exact (providerAt node σ base 18).2 seed x h H

theorem callN_provider (node : NodeAddress) (tape : Nat → State) :
    ChronologicalProviderFixed 1 (cellCount 18+75) (callCodeN node tape) :=
  ⟨by omega,fun seed x h H =>
    (published_provider node (Round196.saltsN tape h) (Round196.baseN h.replies.length)).2 seed x h H⟩

theorem replay_output (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (codeAt node σ base n 0 x h)).2 =
      Round320.replay node x h (eval H (codeAt node σ base n 0 x h)).2.privateRun := by
  by_cases pub : Round84.SourcePublic x
  · simp only [codeAt,jointCode,if_pos pub,joint_eval,Round320.replay]
  · simp only [codeAt,jointCode,if_neg pub,eval,Round320.replay]

theorem published_replay_output (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (x : Public) (h : History) (H : Bytes → State) :
    (eval H (publishedCode node σ base 0 x h)).2 =
      Round320.replay node x h (eval H (publishedCode node σ base 0 x h)).2.privateRun := by
  simp only [publishedCode,published_eval]
  conv_lhs => rw [replay_output node σ base 18 x h H]
  rfl

/-- Enumerate the private run of the actual history-dependent call code. -/
def runsN (node : NodeAddress) (tape : Nat → State) (x : Public) (h : History) : Law SRun :=
  runLaw (callCodeN node tape 0 x h) h.table

/-- Equality of the entire call law, tested by arbitrary rational observables. -/
theorem callN_law (node : NodeAddress) (tape : Nat → State) :
    ConditionalTableLawFixed (simulator node (runsN node tape)) 1 (callCodeN node tape) := by
  have same (x : Public) (h : History) :
      simulator node (runsN node tape) x h = outputs (callCodeN node tape 0 x h) h.table := by
    simp only [Round321.simulator,runsN,runLaw,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.map_id (outputs (callCodeN node tape 0 x h) h.table)]
    apply List.map_congr_left
    intro ow mem
    obtain ⟨H,_,eq⟩ := outputs_witness _ _ ow mem
    have rep := published_replay_output node (Round196.saltsN tape h)
      (Round196.baseN h.replies.length) x h H
    change (eval H (callCodeN node tape 0 x h)).2 =
      Round320.replay node x h (eval H (callCodeN node tape 0 x h)).2.privateRun at rep
    rw [eq] at rep
    exact Prod.ext rep.symm rfl
  refine ⟨by omega,?_,?_⟩
  · intro x h; rw [same]; exact outputs_isLaw _ _
  · intro x h f
    rw [same,outputs_score]
    simp only [AspisV8R19.OracleResampling.mean,Fin.sum_univ_one,Fintype.card_fin,
      Nat.cast_one,div_one]

#print axioms events_final
#print axioms providerAt
#print axioms published_provider
#print axioms callN_provider
#print axioms replay_output
#print axioms published_replay_output
#print axioms callN_law
end AspisRR.Round322
end
