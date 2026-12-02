import AspisRR177Logical

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round177
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round102.install Round163Core.indexedValue
  Round163Core.indexedLog Round168.Fixed.campaign Round168.campaign

namespace Tree
open Round176.HashTree

def subtree : (tree : Round176.HashTree) → Cell tree → Round176.HashTree
  | .leaf i,_ => .leaf i
  | .node l _,.inl i => subtree l i
  | .node _ r,.inr (.inl i) => subtree r i
  | .node l r,.inr (.inr _) => .node l r

theorem subtree_mem (tree : Round176.HashTree) (i : Cell tree) : subtree tree i ∈ tree.nodes := by
  induction tree with
  | leaf _ => exact List.mem_cons_self
  | node l r il ir =>
    rcases i with i | (i | i)
    · exact List.mem_append_left _ (List.mem_append_left _ (il i))
    · exact List.mem_append_left _ (List.mem_append_right _ (ir i))
    · exact List.mem_append_right _ List.mem_cons_self

/-- Every evaluated syntactic child is identified with its named cell. -/
theorem evaluated_coordinate (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) (i : Cell tree) :
    coordinates tree (evaluated leafAddress H tree) i = (subtree tree i).value leafAddress H := by
  induction tree with
  | leaf _ => rfl
  | node l r il ir =>
    rcases i with i | (i | i)
    · exact il i
    · exact ir i
    · rfl

theorem cell_issued (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) (i : Cell tree) :
    ((subtree tree i).address leafAddress H,coordinates tree (evaluated leafAddress H tree) i) ∈
      (eval H (program leafAddress tree)).1 := by
  rw [evaluated_coordinate,Round176.HashTree.value_address,program_eval]
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,subtree_mem tree i,rfl⟩,rfl⟩

theorem indexed_cell_issued (σ : PVSim.Round23.Leaf → Nat → State)
    (b : PVSim.Round23.Leaf) (H : Bytes → State) (n k : Nat) (i : Cell (perfect n k)) :
    ((subtree (perfect n k) i).address (Round163Core.indexedAddress σ b) H,
      coordinates (perfect n k) (evaluated (Round163Core.indexedAddress σ b) H (perfect n k)) i) ∈
        Round163Core.indexedLog σ b H n k := by
  have issued := cell_issued (Round163Core.indexedAddress σ b) H (perfect n k) i
  rw [perfect_program,Round163Core.indexed_eval] at issued
  exact issued

theorem address_width (leafAddress : Nat → Bytes) (width : ∀ i, (leafAddress i).length = 514)
    (H : Bytes → State) (tree : Round176.HashTree) :
    (tree.address leafAddress H).length = 514 ∨ (tree.address leafAddress H).length = 66 := by
  cases tree with
  | leaf i => exact Or.inl (width i)
  | node l r =>
    right
    simp only [address,Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]

end Tree

theorem install_source {I A : Type} [DecidableEq I] {n : Nat}
    (address : Fin n → I) (values : Fin n → A) (base : Table I A) (input : I) (answer : A)
    (hit : Round102.install address values base input = some answer) :
    base input = some answer ∨ ∃ j, input = address j ∧ answer = values j := by
  induction n generalizing base with
  | zero => exact Or.inl (by simpa only [Round102.install] using hit)
  | succ n ih =>
    rw [Round102.install] at hit
    rcases ih (fun j => address j.succ) (fun j => values j.succ)
      (put base (address 0) (values 0)) hit with old | ⟨j,eq,value⟩
    · by_cases eq : input = address 0
      · right
        refine ⟨0,eq,?_⟩
        simpa only [put,if_pos eq,Option.some.injEq] using old.symm
      · left; simpa only [put,if_neg eq] using old
    · exact Or.inr ⟨j.succ,eq,value⟩

abbrev fullTree := Round176.HashTree.perfect 18 0

def callLeafAddress (tape : Nat → State) (H : Bytes → State) (a : Fin 2) : Nat → Bytes :=
  Round163Core.indexedAddress (Round168.Fixed.saltAt tape H (Round156.base a.val)) (Round156.base a.val)

def callSamples (tape : Nat → State) (H : Bytes → State) (a : Fin 2) :
    Round176.HashTree.Samples fullTree := Tree.evaluated (callLeafAddress tape H a) H fullTree

def cellAddress (tape : Nat → State) (H : Bytes → State) (a : Fin 2)
    (i : Tree.Cell fullTree) : Bytes :=
  (Tree.subtree fullTree i).address (callLeafAddress tape H a) H

theorem campaign_cell_issued (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree) :
    (cellAddress tape H a i,Tree.coordinates fullTree (callSamples tape H a) i) ∈
      (run H (Round168.Fixed.campaign tape f D)).1 := by
  apply Round176.campaign_tree_included tape f D H a
  exact Tree.indexed_cell_issued _ _ H 18 0 i

theorem cell_address_width (tape : Nat → State) (H : Bytes → State)
    (a : Fin 2) (i : Tree.Cell fullTree) :
    (cellAddress tape H a i).length = 514 ∨ (cellAddress tape H a i).length = 66 := by
  apply Tree.address_width
  intro j
  rw [callLeafAddress,Round176.indexed_address_frame]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,bytes_length]

/-- Structural bridge from an issued honest tree cell to its sampling stage. -/
theorem issued_cell_sample {O : Type} (coins : Fin Round168.coinCount)
    (p : Program Bytes State O) (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree)
    (issued : let K := complete (Round174.stagedTable coins salt labels) H
      let tape := Round168.expand (Round168.decodeCoins coins)
      (cellAddress tape K a i,Tree.coordinates fullTree (callSamples tape K a) i) ∈ (eval K p).1) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let input := cellAddress tape K a i
    let value := Tree.coordinates fullTree (callSamples tape K a) i
    (∃ j, input = Round174.hiddenAddress salt j ∧ value = labels j) ∨
      ∃ k : Nat, (eval H (Round172.logicalReads base p)).1[k]? = some (input,value) := by
  intro base K tape input value
  have valueEq : value = K input := by
    exact (Tree.evaluated_coordinate _ _ _ _).trans (Round176.HashTree.value_address _ _ _)
  cases hit : base input with
  | none =>
    right
    rw [valueEq]
    apply logical_cell_coordinate p base H input hit
    change (input,value) ∈ (eval K p).1 at issued
    rw [valueEq] at issued
    exact issued
  | some answer =>
    left
    rcases install_source (Round174.hiddenAddress salt) labels
      (Round102.install (Round168.address coins) salt emptyTable) input answer hit with
        old | ⟨j,eq,atLabel⟩
    · rcases install_source (Round168.address coins) salt emptyTable input answer old with
        absent | ⟨j,eq,_⟩
      · cases absent
      · have len := congrArg List.length eq
        have width := cell_address_width tape K a i
        have deriveWidth : (Round168.address coins j).length = 138 := by
          simpa only [Round168.address,Round168.Fixed.address] using
            Round168.derivation_length coins j
        rw [deriveWidth] at len
        change input.length = 514 ∨ input.length = 66 at width
        omega
    · refine ⟨j,eq,?_⟩
      rw [valueEq,show K input = answer from complete_cached base H input answer hit,atLabel]

/-- Generic form of the materialization identity, free of the concrete campaign. -/
theorem materialize_eval_fst {O : Type} (K : Bytes → State) (T : Trace SRun O) :
    (eval K (Round104.materialize T)).1 = (run K T).1 := by
  rw [Round104.materialize_eval]

/-- A cached tree cell is one of exactly the pre-sampled eligible labels.
Every other cell is a logical first-write coordinate. This includes all
evaluated children, rather than only the leaves or the published roots. -/
theorem campaign_cell_sample (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let input := cellAddress tape K a i
    let value := Tree.coordinates fullTree (callSamples tape K a) i
    (∃ j, input = Round174.hiddenAddress salt j ∧ value = labels j) ∨
      ∃ k : Nat, (eval H (Round172.logicalReads base
        (Round104.materialize (Round168.campaign coins f D)))).1[k]? = some (input,value) := by
  apply issued_cell_sample coins _ salt labels H a i
  dsimp only
  have key := campaign_cell_issued (Round168.expand (Round168.decodeCoins coins)) f D
    (complete (Round174.stagedTable coins salt labels) H) a i
  have h2 : (eval (complete (Round174.stagedTable coins salt labels) H)
      (Round104.materialize (Round168.campaign coins f D))).1 =
      (run (complete (Round174.stagedTable coins salt labels) H)
        (Round168.Fixed.campaign (Round168.expand (Round168.decodeCoins coins)) f D)).1 :=
    (materialize_eval_fst _ _).trans
      (congrArg (fun T => (run (complete (Round174.stagedTable coins salt labels) H) T).1)
        (Round168.campaign_eq coins f D))
  exact h2 ▸ key

/-- Every suffix retains the original two honest tree logs. No condition
on that suffix's inputs, outputs or queries is used. -/
theorem two_call_tree_included {O : Type} (tape : Nat → State)
    (post : Reply → Reply → Program Bytes State O) (H : Bytes → State)
    (a : Fin 2) (entry : Bytes × State)
    (mem : entry ∈ Round163Core.indexedLog
      (Round168.Fixed.saltAt tape H (Round156.base a.val)) (Round156.base a.val) H 18 0) :
    entry ∈ (eval H (Round174.twoCallProgram tape post)).1 := by
  rw [Round174.two_call_eval]
  apply List.mem_append_left
  rw [Round174.pairLog]
  have inCall : entry ∈ Round168.Fixed.jointLog tape (Round156.base a.val) 18 H Round155.fixedPublic :=
    List.mem_append_left _ (List.mem_append_left _ mem)
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with eq | eq
  · rw [eq,← (Round168.Fixed.tracked_source tape H).1] at inCall
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ inCall))
  · rw [eq,← (Round168.Fixed.tracked_source tape H).2.1] at inCall
    exact List.mem_append_right _ inCall

/-- The sampled-coordinate identification covers every public adversary
continuation, including any terminal verifier placed in that continuation. -/
theorem two_call_cell_sample {O : Type} (coins : Fin Round168.coinCount)
    (post : Reply → Reply → Program Bytes State O)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (H : Bytes → State) (a : Fin 2) (i : Tree.Cell fullTree) :
    let base := Round174.stagedTable coins salt labels
    let K := complete base H
    let tape := Round168.expand (Round168.decodeCoins coins)
    let input := cellAddress tape K a i
    let value := Tree.coordinates fullTree (callSamples tape K a) i
    (∃ j, input = Round174.hiddenAddress salt j ∧ value = labels j) ∨
      ∃ k : Nat, (eval H (Round172.logicalReads base (Round174.twoCallProgram tape post))).1[k]? =
        some (input,value) := by
  apply issued_cell_sample coins _ salt labels H a i
  dsimp only
  apply two_call_tree_included _ post _ a
  exact Tree.indexed_cell_issued _ _ _ 18 0 i

/-- Exact END submass after adaptive pre-sampling and logical first writes.
Both noninjective salts and the original Collision indicator retain their
original unnormalized treatment. -/
theorem charged_terminal_coordinate_law (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D)
        (Round170.chargedTerminal D iv Round168.Fixed.Q) =
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin Round174.B → State =>
          Round171.renewalMean (Round172.logicalReads (Round174.stagedTable coins salt labels)
            (Round104.materialize (Round168.campaign coins f D)))
            (fun r => if Round170.chargedTerminal D iv Round168.Fixed.Q r.2.2 then (1:ℚ) else 0))
        else 0) := by
  rw [Round174.charged_terminal_law]
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    exact mean_congr (fun labels => Round172.logical_reads_law _ _ _)
  · simp only [if_neg good]

#print axioms Tree.subtree_mem
#print axioms Tree.evaluated_coordinate
#print axioms Tree.cell_issued
#print axioms Tree.indexed_cell_issued
#print axioms Tree.address_width
#print axioms install_source
#print axioms campaign_cell_issued
#print axioms cell_address_width
#print axioms issued_cell_sample
#print axioms campaign_cell_sample
#print axioms two_call_tree_included
#print axioms two_call_cell_sample
#print axioms charged_terminal_coordinate_law
end AspisRR.Round177
end
