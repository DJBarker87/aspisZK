import AspisRR163Openings

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open Round89 (cellCount)
open Round155 (outputs outputs_witness outputs_isLaw outputs_score runLaw proofInput)
attribute [local instance] Classical.propDecidable

def rootOf (σ : Leaf → Nat → State) (n : Nat) (r : SRun) : State :=
  match r.eventAt (cellCount n) with
  | some (.treeBuilt _ _ _ _ root) => root
  | _ => fun _ => 0

def publish (σ : Leaf → Nat → State) (n : Nat) (x : Public) (call : JointCall SRun) : JointCall SRun :=
  let f := proofInput x ((rootOf σ) n call.privateRun)
  {call with reply := some f, privateRun := {call.privateRun with result := some f}}

theorem publish_replay (σ : Leaf → Nat → State) (n : Nat) (x : Public) (h : History) (r : SRun) :
    (publish σ) n x (Round47.replay x h r) =
      Round47.replay x h {r with result := some (proofInput x ((rootOf σ) n r))} := rfl

def publishedCodeAt (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (seed : Fin 1) (x : Public) (h : History) :=
  bind ((codeAt σ) base n seed x h) (fun c => .done ((publish σ) n x c))
def publishedCode (σ : Leaf → Nat → State) (base : Leaf) := (publishedCodeAt σ) base 18

theorem published_eval (σ : Leaf → Nat → State) (base : Leaf) (n : Nat) (seed : Fin 1) (x : Public) (h : History)
    (H : Bytes → State) :
    eval H ((publishedCodeAt σ) base n seed x h) =
      ((eval H ((codeAt σ) base n seed x h)).1,(publish σ) n x (eval H ((codeAt σ) base n seed x h)).2) := by
  simp only [(publishedCodeAt σ),eval_bind,eval,List.append_nil]

def publishedRuns (σ : Leaf → Nat → State) (base : Leaf) (x : Public) (h : History) : Law SRun :=
  runLaw ((publishedCode σ) base 0 x h) h.table

theorem published_law (σ : Leaf → Nat → State) (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator ((publishedRuns σ) base)) 1 ((publishedCode σ) base) := by
  have same (x : Public) (h : History) :
      Round47.simulator ((publishedRuns σ) base) x h = outputs ((publishedCode σ) base 0 x h) h.table := by
    simp only [Round47.simulator,(publishedRuns σ),runLaw,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.map_id (outputs ((publishedCode σ) base 0 x h) h.table)]
    apply List.map_congr_left
    intro ow mem
    obtain ⟨H,_,eq⟩ := outputs_witness _ _ ow mem
    have rep : (eval H ((publishedCode σ) base 0 x h)).2 =
        Round47.replay x h (eval H ((publishedCode σ) base 0 x h)).2.privateRun := by
      simp only [(publishedCode σ),(published_eval σ)]
      have old := (replay_output σ) base 18 x h H
      conv_lhs => rw [old]
      rw [(publish_replay σ)]
      rfl
    rw [eq] at rep
    exact Prod.ext rep.symm rfl
  refine ⟨by omega,?_,?_⟩
  · intro x h; rw [same]; exact outputs_isLaw _ _
  · intro x h f
    rw [same,outputs_score]
    simp only [(publishedCode σ),(publishedCodeAt σ),(codeAt σ),AspisV8R19.OracleResampling.mean,
      Fin.sum_univ_one,Fintype.card_fin,Nat.cast_one,div_one]

theorem published_provider (σ : Leaf → Nat → State) (base : Leaf) :
    ChronologicalProviderFixed 1 (cellCount 18+75) ((publishedCode σ) base) := by
  refine ⟨by omega,?_⟩
  intro seed x h H
  change _ = _ ∧ _ = _ ∧ _ ≤ _
  rw [show (publishedCode σ) base seed x h = (publishedCodeAt σ) base 18 seed x h from rfl,(published_eval σ)]
  exact ((providerAt σ) base 18).2 seed x h H

theorem published_sourceBudget (σ : Leaf → Nat → State) (base : Leaf) : Round71.SourceOpeningBudget ((publishedCode σ) base) := by
  intro seed x h H
  change Round71.OpeningBudget (eval (complete h.table H) ((publishedCodeAt σ) base 18 seed x h)).2.privateRun
  rw [(published_eval σ)]
  exact (sourceBudget σ) base seed x h H

theorem valid_result (σ : Leaf → Nat → State) (x : Public) (h : History) (r : SRun) (result : Reply)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat} (b : Round50.TreeBuild n) (i : Nat) :
    b.valid x h {r with result := result} id t root i ↔ b.valid x h r id t root i := by
  induction b generalizing i with
  | leaf j l => rfl
  | node j a b value ia ib =>
    simp only [Round50.TreeBuild.valid,ia,ib]
    rfl

theorem wellformed_result (σ : Leaf → Nat → State) (x : Public) (h : History) (r : SRun) (result : Reply) :
    Round50.WellFormedTree x h {r with result := result} ↔ Round50.WellFormedTree x h r := by
  unfold Round50.WellFormedTree
  simp only [(valid_result σ)]
  rfl

theorem published_classified (σ : Leaf → Nat → State) (base : Leaf) : Round89.HonestRunsClassified ((publishedCode σ) base) := by
  have old := (classified σ) base
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    simp only [(publishedCode σ),(published_eval σ)]
    have wf := old.1.1.1.1 seed x h H
    exact ⟨wf.1,((wellformed_result σ) x h _ _).mpr wf.2⟩
  · intro seed x h H
    simp only [(publishedCode σ),(published_eval σ)]
    exact old.1.1.1.2 seed x h H
  · intro seed x h H
    simp only [(publishedCode σ),(published_eval σ)]
    exact old.1.1.2 seed x h H
  · intro seed x h H
    simpa only [(publishedCode σ),(published_eval σ),(code σ)] using old.1.2 seed x h H
  · intro seed x h H i a v
    dsimp only
    simp only [(publishedCode σ),(published_eval σ)]
    exact old.2 seed x h H i a v

#print axioms publish_replay
#print axioms published_eval
#print axioms published_law
#print axioms published_provider
#print axioms published_sourceBudget
#print axioms valid_result
#print axioms wellformed_result
#print axioms published_classified
end AspisRR.Round163Core
end
