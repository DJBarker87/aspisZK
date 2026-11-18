import AspisRR128HonestLeafInstance

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round128
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Identity outside D. D is exactly a changed bottom-parent input obtained
by substituting the historical leaf array. All later parent answers are
coupled identically, so no higher input needs changing. Coverage still checks
all later reads against BOTH full tables. -/
def LeafSubstitution (l m : Nat → State) (i j : Bytes) (e : State ≃ State) : Prop :=
  e = Equiv.refl State ∧ (i = j ∨ ∃ pos,
    i = Fixed.nodeAddress (l (2*pos)) (l (2*pos+1)) ∧
    j = Fixed.nodeAddress (m (2*pos)) (m (2*pos+1)) ∧ i ≠ j)

theorem exact_tree_control (n : Nat) (l m : Nat → State) (pos : Nat) :
    ControlOblivious (LeafSubstitution l m) (nodes (n+1) l pos) (nodes (n+1) m pos) := by
  induction n generalizing pos with
  | zero =>
      apply ControlOblivious.ask _ _ (Equiv.refl State)
      · refine ⟨rfl,?_⟩
        by_cases eq : Fixed.nodeAddress (l (2*pos)) (l (2*pos+1)) =
            Fixed.nodeAddress (m (2*pos)) (m (2*pos+1))
        · exact Or.inl eq
        · exact Or.inr ⟨pos,rfl,rfl,eq⟩
      · intro a; exact .done a
  | succ n ih =>
      apply control_bind (LeafSubstitution l m) _ _ (ih (2*pos))
      intro a
      apply control_bind (LeafSubstitution l m) _ _ (ih (2*pos+1))
      intro b
      apply ControlOblivious.ask _ _ (Equiv.refl State)
      · exact ⟨rfl,Or.inl rfl⟩
      · intro root; exact .done root

/-- Only a bottom parent containing the selected occurrence can change. -/
theorem unaffected_parent (old : Nat → State) (position pos : Nat) (v w : State)
    (left : 2*pos ≠ position) (right : 2*pos+1 ≠ position) :
    Fixed.nodeAddress (replaceLeaf old position v (2*pos))
      (replaceLeaf old position v (2*pos+1)) =
    Fixed.nodeAddress (replaceLeaf old position w (2*pos))
      (replaceLeaf old position w (2*pos+1)) := by
  simp only [replaceLeaf,Function.update_of_ne left,Function.update_of_ne right]

/-- Precise conditional leaf-label instance: the input substitution is the
literal change of the selected historical label in its parent bytes. The
honest owning read samples v and stores it in the full table. No law for the
whole honest call, or satisfaction of the coverage premise, is claimed. -/
theorem exact_honest_leaf_transport (kind : Tree) (own : Leaf)
    (_source : Round84.SourceLeaf kind own) (old : Nat → State)
    (t : Table Bytes State) (first : t own.address = none)
    (coverage : ∀ v w, FreshCoverage
      (LeafSubstitution (replaceLeaf old own.position v) (replaceLeaf old own.position w))
      (nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
      (nodes (Round89.treeHeight kind) (replaceLeaf old own.position w) 0)
      (put t own.address v) (put t own.address w))
    (f : State → State → ℚ) :
    lazyMean (.ask own.address (fun v =>
      nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
      (fun r => match r.1 with | [] => 0 | (_,v)::_ => f r.2 v) =
    lazyMean (.ask own.address (fun v =>
      nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)) t
      (fun r => mean (f r.2)) := by
  convert sampled_hidden_transport own.address t first
    (fun v w => LeafSubstitution (replaceLeaf old own.position v) (replaceLeaf old own.position w))
    (fun v => nodes (Round89.treeHeight kind) (replaceLeaf old own.position v) 0)
    (fun v w => by rw [Round89.height_eq]; exact exact_tree_control 17 _ _ 0) coverage f using 1
  congr 1
  funext r
  rcases r with ⟨log,o⟩
  cases log with
  | nil => rfl
  | cons a rest => cases a; rfl

#print axioms exact_tree_control
#print axioms unaffected_parent
#print axioms exact_honest_leaf_transport
end AspisRR.Round128
