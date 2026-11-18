import AspisRR155FiniteLaw
import AspisRR95JointSatisfier

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Every enumerated output is an actual evaluation on an oracle extending
its starting table. This includes cached and repeated reads. -/
theorem outputs_witness {I A O : Type} [DecidableEq I] [Fintype A] [Inhabited A]
    (P : Program I A O) (tab : Table I A) (ow : O × ℚ) (mem : ow ∈ outputs P tab) :
    ∃ H : I → A, (∀ a v, tab a = some v → H a = v) ∧ (eval H P).2 = ow.1 := by
  induction P generalizing tab ow with
  | done o =>
    simp only [outputs,List.mem_singleton] at mem
    subst ow
    exact ⟨fun a => (tab a).getD default,by intro a v hit; simp only [hit,Option.getD_some],rfl⟩
  | ask a next ih =>
    cases ht : tab a with
    | some v =>
      simp only [outputs,ht] at mem
      obtain ⟨H,ag,eq⟩ := ih v tab ow mem
      exact ⟨H,ag,by simpa only [eval,ag a v ht] using eq⟩
    | none =>
      simp only [outputs,ht,List.mem_flatMap,List.mem_map] at mem
      obtain ⟨v,_,old,hold,eq⟩ := mem
      subst ow
      obtain ⟨H,ag,out⟩ := ih v (put tab a v) old hold
      refine ⟨H,?_,?_⟩
      · intro b w hit
        apply ag b w
        by_cases same : b = a
        · subst b; rw [ht] at hit; cases hit
        · simpa only [put,if_neg same] using hit
      · have av := ag a v (by simp only [put,ite_true])
        simpa only [eval,av] using out

/-- One source-shaped program; only its finite tape carrier is adapted. -/
def codeAt (base : Leaf) (n : Nat) (_ : Fin 1) := Round89.jointCode base n ()
def code (base : Leaf) := codeAt base 18

theorem replay_output (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    (eval H (codeAt base n 0 x h)).2 =
      Round47.replay x h (eval H (codeAt base n 0 x h)).2.privateRun := by
  by_cases pub : Round84.SourcePublic x
  · simp only [codeAt,Round89.jointCode,if_pos pub,Round89.joint_eval,Round47.replay]
  · simp only [codeAt,Round89.jointCode,if_neg pub,eval,Round47.replay]

def runsAt (base : Leaf) (n : Nat) (x : Public) (h : History) : Law SRun :=
  runLaw (codeAt base n 0 x h) h.table

theorem lawAt (base : Leaf) (n : Nat) :
    ConditionalTableLawFixed (Round47.simulator (runsAt base n)) 1 (codeAt base n) := by
  have same (x : Public) (h : History) :
      Round47.simulator (runsAt base n) x h = outputs (codeAt base n 0 x h) h.table := by
    simp only [Round47.simulator,runsAt,runLaw,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.map_id (outputs (codeAt base n 0 x h) h.table)]
    apply List.map_congr_left
    intro ow mem
    obtain ⟨H,_,eq⟩ := outputs_witness _ _ ow mem
    have rep := replay_output base n x h H
    rw [eq] at rep
    exact Prod.ext rep.symm rfl
  refine ⟨by omega,?_,?_⟩
  · intro x h; rw [same]; exact outputs_isLaw _ _
  · intro x h f
    rw [same,outputs_score]
    simp only [codeAt,AspisV8R19.OracleResampling.mean,Fin.sum_univ_one,Fintype.card_fin,
      Nat.cast_one,div_one]

/-- Replay's table is precisely the fold of its issued reads when the
recorded answers agree with the shared oracle. -/
theorem reads_final (K : Bytes → State) (s : Acc) (rs : List (Bytes × State))
    (agree : TableAgrees K s.table) (consistent : ∀ q ∈ rs, q.2 = K q.1) :
    (rs.foldl readOne s).table = LazyContext.finalTable s.table rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons q rs ih =>
    have value := consistent q List.mem_cons_self
    have first := Round87.readOne_agrees K s q.1 agree
    have tab : (readOne s q).table = put s.table q.1 q.2 := by
      funext a
      have received : (s.table q.1).getD q.2 = q.2 := by
        cases hit : s.table q.1 with
        | none => rfl
        | some v => exact (agree q.1 v hit).trans value.symm
      by_cases eq : a = q.1
      · subst a
        cases hit : s.table q.1 with
        | none => simp only [readOne,Repaired.completeEntry,ite_true,hit,Option.or_some,put,Option.getD_none]
        | some v =>
          have same : v = q.2 := (agree q.1 v hit).trans value.symm
          simp only [readOne,Repaired.completeEntry,ite_true,hit,Option.or_some,put,same,Option.getD_some]
      · simp only [readOne,Repaired.completeEntry,if_neg eq,put]
    have ag : TableAgrees K (readOne s q).table := by
      have pair : q = (q.1,K q.1) := Prod.ext rfl value
      rw [pair]; exact first.1
    rw [List.foldl_cons,ih (readOne s q) ag (fun v hv => consistent v (List.mem_cons_of_mem _ hv))]
    change LazyContext.finalTable (readOne s q).table rs = LazyContext.finalTable (put s.table q.1 q.2) rs
    rw [tab]

theorem events_final (K : Bytes → State) (x : Public) (s : Acc) (es : List Event)
    (agree : TableAgrees K s.table)
    (consistent : ∀ q ∈ allReads x es, q.2 = K q.1) :
    (es.foldl (PVSim.Round23.step x) s).table = LazyContext.finalTable s.table (allReads x es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have hc : ∀ q ∈ eventReads x e, q.2 = K q.1 :=
      fun q hq => consistent q (List.mem_append_left _ hq)
    have ag : TableAgrees K (PVSim.Round23.step x s e).table := by
      rw [Round57.step_table_reads]
      exact (Round87.reads_exact K s _ agree hc).1
    have tab : (PVSim.Round23.step x s e).table =
        LazyContext.finalTable s.table (eventReads x e) := by
      rw [Round57.step_table_reads]; exact reads_final K s _ agree hc
    rw [List.foldl_cons,ih _ ag (fun q hq => consistent q (List.mem_append_right _ hq)),tab]
    simp only [allReads,List.flatMap_cons,LazyContext.finalTable,List.foldl_append]

theorem providerAt (base : Leaf) (n : Nat) :
    ChronologicalProviderFixed 1 (Round89.cellCount n+75) (codeAt base n) := by
  refine ⟨by omega,?_⟩
  intro seed x h H
  by_cases pub : Round84.SourcePublic x
  · have logged := Round89.joint_replay_log base n x pub h H
    have consis := FS.eval_consistent (complete h.table H) (Round89.jointProgram base n x h)
    rw [Round89.joint_eval] at consis
    have tab := events_final (complete h.table H) x ⟨h.table,[],[],[],false⟩
      (Round89.jointRun base n (complete h.table H) x).erase.events
      (by intro a v hit; change h.table a = some v at hit; simp only [complete,hit,Option.getD_some])
      (by rw [Round89.joint_raw_log base n _ x pub]; exact consis)
    simp only [codeAt,Round89.jointCode,if_pos pub,Round89.joint_eval] at logged ⊢
    refine ⟨logged,?_,?_⟩
    · simpa only [Round47.replay,PVSim.Round23.replay,execute,
        Round89.joint_raw_log base n _ x pub] using tab
    · simp only [Round89.jointLog,List.length_append,Round89.uniform_log_length,
        Round77.build_length,List.length_cons,List.length_nil]
      omega
  · simp only [codeAt,Round89.jointCode,if_neg pub,eval,Round47.replay,PVSim.Round23.replay,
      SRun.erase,execute,List.flatMap_nil,List.foldl_nil,LazyContext.finalTable,List.length_nil,
      Nat.zero_le,and_self,true_and]

def runs (base : Leaf) := runsAt base 18

theorem law (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (runs base)) 1 (code base) := lawAt base 18

theorem provider (base : Leaf) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (code base) := providerAt base 18

#print axioms law
#print axioms provider
#print axioms outputs_witness
#print axioms replay_output
#print axioms lawAt
#print axioms reads_final
#print axioms events_final
#print axioms providerAt
end AspisRR.Round155
end
