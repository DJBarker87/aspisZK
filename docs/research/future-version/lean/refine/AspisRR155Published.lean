import AspisRR155Envelope

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- A defined constant word; no word or tree is evaluated. -/
def zeroWord : LiteralTranscript.C1Word := fun _ => (fun _ => 0,0)

theorem payload_size (row : Nat) : (Round87.payload row).length ≤ SelectedTranscriptParams.D := by
  cases hs : Round84.semanticShape row with
  | none =>
    simp only [Round87.payload,hs]
    unfold Round84.openingWidth
    split <;> simp [RawTranscriptFrameBytes.lengthBytes,SelectedTranscriptParams.D]
  | some shape =>
    rcases shape with ⟨tag,n⟩
    unfold Round84.semanticShape at hs
    split_ifs at hs <;> cases hs <;>
      simp [Round87.payload,Round84.semanticShape,RawTranscriptFrameBytes.lengthBytes,
        SelectedTranscriptParams.D,List.length_replicate] <;> omega

def message (row : Nat) : SelectedTranscriptParams.Message := ⟨Round87.payload row,payload_size row⟩
def proof (root : State) (row : Nat) : LiteralProtocol.Proof :=
  fun i => if i = 0 then .initial root zeroWord else .payload (message i)

def proofInput (x : Public) (root : State) : Input := ⟨x,proof root 0,[]⟩

def rootOf (n : Nat) (r : SRun) : State :=
  match r.eventAt (Round89.cellCount n) with
  | some (.treeBuilt _ _ _ _ root) => root
  | _ => fun _ => 0

def publish (n : Nat) (x : Public) (call : JointCall SRun) : JointCall SRun :=
  let f := proofInput x (rootOf n call.privateRun)
  {call with reply := some f, privateRun := {call.privateRun with result := some f}}

theorem publish_replay (n : Nat) (x : Public) (h : History) (r : SRun) :
    publish n x (Round47.replay x h r) =
      Round47.replay x h {r with result := some (proofInput x (rootOf n r))} := rfl

def publishedCodeAt (base : Leaf) (n : Nat) (seed : Fin 1) (x : Public) (h : History) :=
  bind (codeAt base n seed x h) (fun c => .done (publish n x c))
def publishedCode (base : Leaf) := publishedCodeAt base 18

theorem published_eval (base : Leaf) (n : Nat) (seed : Fin 1) (x : Public) (h : History)
    (H : Bytes → State) :
    eval H (publishedCodeAt base n seed x h) =
      ((eval H (codeAt base n seed x h)).1,publish n x (eval H (codeAt base n seed x h)).2) := by
  simp only [publishedCodeAt,eval_bind,eval,List.append_nil]

def publishedRuns (base : Leaf) (x : Public) (h : History) : Law SRun :=
  runLaw (publishedCode base 0 x h) h.table

theorem published_law (base : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (publishedRuns base)) 1 (publishedCode base) := by
  have same (x : Public) (h : History) :
      Round47.simulator (publishedRuns base) x h = outputs (publishedCode base 0 x h) h.table := by
    simp only [Round47.simulator,publishedRuns,runLaw,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.map_id (outputs (publishedCode base 0 x h) h.table)]
    apply List.map_congr_left
    intro ow mem
    obtain ⟨H,_,eq⟩ := outputs_witness _ _ ow mem
    have rep : (eval H (publishedCode base 0 x h)).2 =
        Round47.replay x h (eval H (publishedCode base 0 x h)).2.privateRun := by
      change (eval H (publishedCodeAt base 18 0 x h)).2 = _
      rw [published_eval]
      have old := replay_output base 18 x h H
      conv_lhs => rw [old]
      rw [publish_replay]
      rfl
    rw [eq] at rep
    exact Prod.ext rep.symm rfl
  refine ⟨by omega,?_,?_⟩
  · intro x h; rw [same]; exact outputs_isLaw _ _
  · intro x h f
    rw [same,outputs_score]
    simp only [publishedCode,publishedCodeAt,codeAt,AspisV8R19.OracleResampling.mean,
      Fin.sum_univ_one,Fintype.card_fin,Nat.cast_one,div_one]

theorem published_provider (base : Leaf) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (publishedCode base) := by
  refine ⟨by omega,?_⟩
  intro seed x h H
  change _ = _ ∧ _ = _ ∧ _ ≤ _
  rw [show publishedCode base seed x h = publishedCodeAt base 18 seed x h from rfl,published_eval]
  exact (providerAt base 18).2 seed x h H

theorem published_sourceBudget (base : Leaf) : Round71.SourceOpeningBudget (publishedCode base) := by
  intro seed x h H
  change Round71.OpeningBudget (eval (complete h.table H) (publishedCodeAt base 18 seed x h)).2.privateRun
  rw [published_eval]
  exact sourceBudget base seed x h H

theorem published_classified (base : Leaf) : Round89.HonestRunsClassified (publishedCode base) := by
  have old := classified base
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    change Round50.HonestCodeWellFormed (publishedCode base) at *
    simp only [publishedCode,published_eval]
    exact old.1.1.1.1 seed x h H
  · intro seed x h H
    simp only [publishedCode,published_eval]
    exact old.1.1.1.2 seed x h H
  · intro seed x h H
    simp only [publishedCode,published_eval]
    exact old.1.1.2 seed x h H
  · intro seed x h H
    simpa only [publishedCode,published_eval] using old.1.2 seed x h H
  · intro seed x h H i a v
    dsimp only
    simp only [publishedCode,published_eval]
    exact old.2 seed x h H i a v

#print axioms payload_size
#print axioms publish_replay
#print axioms published_eval
#print axioms published_law
#print axioms published_provider
#print axioms published_sourceBudget
#print axioms published_classified
end AspisRR.Round155
end
