import AspisRR163Classified

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open Round89 (cellCount)
open Round155 (outputs outputs_witness outputs_isLaw outputs_score runLaw events_final)
attribute [local instance] Classical.propDecidable

/-- One source-shaped program; only its finite tape carrier is adapted. -/
def codeAt (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (_ : Fin 1) := (jointCode σ) base n ()
def code (σ : Leaf → Nat → State) (base : Leaf) := (codeAt σ) base 18

theorem replay_output (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) (H : Bytes → State) :
    (eval H ((codeAt σ) base n 0 x h)).2 =
      Round47.replay x h (eval H ((codeAt σ) base n 0 x h)).2.privateRun := by
  by_cases pub : Round84.SourcePublic x
  · simp only [(codeAt σ),(jointCode σ),if_pos pub,(joint_eval σ),Round47.replay]
  · simp only [(codeAt σ),(jointCode σ),if_neg pub,eval,Round47.replay]

def runsAt (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (x : Public) (h : History) : Law SRun :=
  runLaw ((codeAt σ) base n 0 x h) h.table

theorem lawAt (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    ConditionalTableLawFixed (Round47.simulator ((runsAt σ) base n)) 1 ((codeAt σ) base n) := by
  have same (x : Public) (h : History) :
      Round47.simulator ((runsAt σ) base n) x h = outputs ((codeAt σ) base n 0 x h) h.table := by
    simp only [Round47.simulator,(runsAt σ),runLaw,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.map_id (outputs ((codeAt σ) base n 0 x h) h.table)]
    apply List.map_congr_left
    intro ow mem
    obtain ⟨H,_,eq⟩ := outputs_witness _ _ ow mem
    have rep := (replay_output σ) base n x h H
    rw [eq] at rep
    exact Prod.ext rep.symm rfl
  refine ⟨by omega,?_,?_⟩
  · intro x h; rw [same]; exact outputs_isLaw _ _
  · intro x h f
    rw [same,outputs_score]
    simp only [(codeAt σ),AspisV8R19.OracleResampling.mean,Fin.sum_univ_one,Fintype.card_fin,
      Nat.cast_one,div_one]

theorem providerAt (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) :
    ChronologicalProviderFixed 1 (cellCount n+75) ((codeAt σ) base n) := by
  refine ⟨by omega,?_⟩
  intro seed x h H
  by_cases pub : Round84.SourcePublic x
  · have logged := (joint_replay_log σ) base n x pub h H
    have consis := FS.eval_consistent (complete h.table H) ((jointProgram σ) base n x h)
    rw [(joint_eval σ)] at consis
    have tab := events_final (complete h.table H) x ⟨h.table,[],[],[],false⟩
      ((jointRun σ) base n (complete h.table H) x).erase.events
      (by intro a v hit; change h.table a = some v at hit; simp only [complete,hit,Option.getD_some])
      (by rw [(joint_raw_log σ) base n _ x pub]; exact consis)
    simp only [(codeAt σ),(jointCode σ),if_pos pub,(joint_eval σ)] at logged ⊢
    refine ⟨logged,?_,?_⟩
    · simpa only [Round47.replay,PVSim.Round23.replay,execute,
        (joint_raw_log σ) base n _ x pub] using tab
    · simp only [(jointLog σ),List.length_append,(indexed_log_length σ),
        Round77.build_length,List.length_cons,List.length_nil]
      omega
  · simp only [(codeAt σ),(jointCode σ),if_neg pub,eval,Round47.replay,PVSim.Round23.replay,
      SRun.erase,execute,List.flatMap_nil,List.foldl_nil,LazyContext.finalTable,List.length_nil,
      Nat.zero_le,and_self,true_and]

def runs (σ : Leaf → Nat → State) (base : Leaf) := (runsAt σ) base 18

theorem law (σ : Leaf → Nat → State) (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator ((runs σ) base)) 1 ((code σ) base) := (lawAt σ) base 18

theorem provider (σ : Leaf → Nat → State) (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) ((code σ) base) := (providerAt σ) base 18

#print axioms replay_output
#print axioms lawAt
#print axioms providerAt
#print axioms law
#print axioms provider
end AspisRR.Round163Core
end
