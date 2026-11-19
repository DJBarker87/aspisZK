import AspisRR166AdaptiveLaw
import AspisRR163Published

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round166.Publication
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- General honest publication, with the private trace retained verbatim. -/
def publish (f : Public → SRun → Input) (x : Public) (c : JointCall SRun) : JointCall SRun :=
  {c with reply := some (f x c.privateRun), privateRun := {c.privateRun with result := some (f x c.privateRun)}}

def code (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf)
    (seed : Fin 1) (x : Public) (h : History) :=
  bind (Round163Core.code σ b seed x h) (fun c => .done (publish f x c))

theorem code_eval (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf)
    (seed : Fin 1) (x : Public) (h : History) (H : Bytes → State) :
    eval H (code f σ b seed x h) =
      ((eval H (Round163Core.code σ b seed x h)).1,
        publish f x (eval H (Round163Core.code σ b seed x h)).2) := by
  simp only [code,eval_bind,eval,List.append_nil]

/-- Every existing source-classification clause permits arbitrary result
publication. This theorem adds no predicate about adversary behaviour. -/
theorem classified (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    Round89.HonestRunsClassified (code f σ b) := by
  have old := Round163Core.classified σ b
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    simp only [code_eval,publish]
    have wf := old.1.1.1.1 seed x h H
    exact ⟨wf.1,(Round163Core.wellformed_result σ x h _ _).mpr wf.2⟩
  · intro seed x h H
    simp only [code_eval,publish]
    exact old.1.1.1.2 seed x h H
  · intro seed x h H
    simp only [code_eval,publish]
    exact old.1.1.2 seed x h H
  · intro seed x h H
    simpa only [code_eval,publish] using old.1.2 seed x h H
  · intro seed x h H i a v
    simp only [code_eval,publish]
    exact old.2 seed x h H i a v

theorem provider (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (code f σ b) := by
  refine ⟨by omega,?_⟩
  intro seed x h H
  change _ = _ ∧ _ = _ ∧ _ ≤ _
  rw [code_eval]
  exact (Round163Core.provider σ b).2 seed x h H

theorem sourceBudget (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    Round71.SourceOpeningBudget (code f σ b) := by
  intro seed x h H
  change Round71.OpeningBudget (eval (complete h.table H) (code f σ b seed x h)).2.privateRun
  rw [code_eval]
  exact Round163Core.sourceBudget σ b seed x h H

def runs (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf)
    (x : Public) (h : History) : Law SRun :=
  Round155.runLaw (code f σ b 0 x h) h.table

theorem law (f : Public → SRun → Input) (σ : Leaf → Nat → State) (b : Leaf) :
    ConditionalTableLawFixed (Round47.simulator (runs f σ b)) 1 (code f σ b) := by
  have same (x : Public) (h : History) :
      Round47.simulator (runs f σ b) x h = Round155.outputs (code f σ b 0 x h) h.table := by
    simp only [Round47.simulator,runs,Round155.runLaw,List.map_map,Function.comp_def]
    conv_rhs => rw [← List.map_id (Round155.outputs (code f σ b 0 x h) h.table)]
    apply List.map_congr_left
    intro ow mem
    obtain ⟨H,_,eq⟩ := Round155.outputs_witness _ _ ow mem
    have rep : (eval H (code f σ b 0 x h)).2 =
        Round47.replay x h (eval H (code f σ b 0 x h)).2.privateRun := by
      rw [code_eval]
      have old := Round163Core.replay_output σ b 18 x h H
      change (eval H (Round163Core.code σ b 0 x h)).2 = _ at old
      rw [old]
      rfl
    rw [eq] at rep
    exact Prod.ext rep.symm rfl
  refine ⟨by omega,?_,?_⟩
  · intro x h; rw [same]; exact Round155.outputs_isLaw _ _
  · intro x h score
    rw [same,Round155.outputs_score]
    simp only [AspisV8R19.OracleResampling.mean,Fin.sum_univ_one,Fintype.card_fin,
      Nat.cast_one,div_one]

/-- A publication can copy a structured save without adding an opening. -/
def copyAt (j : Nat) (x : Public) (r : SRun) : Input :=
  let label := match r.eventAt j with | some (.commit _ l _ _ _ _) => l.label | _ => 0
  {Round155.fallback x with stored := bytes label}

theorem copied_commit (j : Nat) (x : Public) (r : SRun) (t : Tree)
    (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : r.eventAt j = some (.commit t l v p c o)) :
    (copyAt j x r).stored = bytes l.label := by
  simp only [copyAt,hit]

def copiedHidden (x : Public) (l : Leaf) : Invocation SRun :=
  let r : SRun := ⟨[],[.commit .C1 l l.label false false (l.label,[])],
    some (copyAt 0 x ⟨[],[.commit .C1 l l.label false false (l.label,[])],none⟩)⟩
  ⟨x,Provenance.empty.history,Round47.replay x Provenance.empty.history r,[]⟩

/-- Explicit diagnostic for the visibility predicate: reply bytes reveal a
label that the unchanged KnownLabel predicate still regards as unshown.
This small invocation is not the production-height END satisfier. -/
theorem copied_hidden_unshown (x : Public) (l : Leaf) :
    (copiedHidden x l).call.reply = some {Round155.fallback x with stored := bytes l.label} ∧
    ¬ Round59.KnownLabel [copiedHidden x l] l.instanceId l.label := by
  refine ⟨rfl,?_⟩
  rintro ⟨k,v,m,_,hit,visible,_,_⟩
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
    subst v
    have opening := visible.1
    simp [copiedHidden,Round47.replay,SRun.erase,SEvent.erase] at opening
  | succ k => simp at hit

/-- Distinct, disjoint, adaptively addressed pre-sampling does not imply
publication blindness. The first non-honest input is already a label window;
it differs from every 33-byte leaf address, before any suffix answer. -/
theorem staged_publication_counterexample :
    (∀ salt : State, ([] : Bytes) ≠ [16] ++ bytes salt) ∧
    (∀ salt label : State, bytes label ≠ [16] ++ bytes salt) ∧
    mean (fun salt : State => mean (fun label : State =>
      if Round56.SuppliedLabel (bytes label) label then (1:ℚ) else 0)) = 1 ∧
    ¬ ((1:ℚ) ≤ 64 / (2:ℚ)^256) := by
  have supplied (label : State) : Round56.SuppliedLabel (bytes label) label :=
    ⟨0,by simp [bytes_length],by simp [bytes_length]⟩
  refine ⟨?_,?_,?_,by norm_num⟩
  · intro salt eq
    have len := congrArg List.length eq
    simp only [List.length_nil,List.length_append,List.length_singleton,bytes_length] at len
    omega
  · intro salt label eq
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_singleton,bytes_length] at len
    omega
  · simp only [if_pos (supplied _),mean_const]

/-- Two honest reads and an explicit publication of the second answer. -/
def copyProgram : Program Bytes State Bytes :=
  .ask [] fun salt => .ask ([16] ++ bytes salt) fun label => .done (bytes label)

/-- A genuinely lazy-oracle test after the two disjoint installations. Its
publication determines the sampled label with probability one, despite no
non-honest leaf read. This refutes sampling-alone blindness, not TerminalArm. -/
theorem installed_copy_probability :
    mean (fun salt : Fin 1 → State => mean (fun labels : Fin 1 → State =>
      lazyMean copyProgram
        (Round102.install (fun _ : Fin 1 => [16] ++ bytes (salt 0)) labels
          (Round102.install (fun _ : Fin 1 => ([] : Bytes)) salt emptyTable))
        (fun r => if r.2 = bytes (labels 0) then (1:ℚ) else 0))) = 1 := by
  have one (salt labels : Fin 1 → State) :
      lazyMean copyProgram
        (Round102.install (fun _ : Fin 1 => [16] ++ bytes (salt 0)) labels
          (Round102.install (fun _ : Fin 1 => ([] : Bytes)) salt emptyTable))
        (fun r => if r.2 = bytes (labels 0) then (1:ℚ) else 0) = 1 := by
    have distinct (address : Fin 1 → Bytes) : Function.Injective address :=
      fun _ _ _ => Subsingleton.elim _ _
    have separate (i : Fin 1) : ([16] ++ bytes (salt 0)) ≠ ([] : Bytes) := by simp
    have first := Round102.install_outside (fun _ : Fin 1 => [16] ++ bytes (salt 0))
      labels (Round102.install (fun _ : Fin 1 => ([] : Bytes)) salt emptyTable) [] separate
    rw [Round102.install_at _ (distinct _) salt emptyTable (0 : Fin 1)] at first
    have second := Round102.install_at (fun _ : Fin 1 => [16] ++ bytes (salt 0))
      (distinct _) labels (Round102.install (fun _ : Fin 1 => ([] : Bytes)) salt emptyTable) 0
    simp only [copyProgram,lazyMean,first,second,ite_true]
  simp only [one,mean_const]

#print axioms code_eval
#print axioms classified
#print axioms provider
#print axioms sourceBudget
#print axioms law
#print axioms copied_commit
#print axioms copied_hidden_unshown
#print axioms staged_publication_counterexample
#print axioms installed_copy_probability
end AspisRR.Round166.Publication
end
