import AspisRR128HiddenHistoryTransport
import AspisRR89SymbolicTree

/-! Fixed-height node-building from historical honest leaf labels. This is an
oracle-program model, not a source conformance theorem. Only parent input
bytes contain leaf labels; every positive-height build returns its root. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round128
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

/-- Substitution is restricted to source-framed parent inputs. Answers retain
identity under this tree coupling. No leaf/baseline address is rewritten. -/
def NodeSubstitution (i j : Bytes) (e : State ≃ State) : Prop :=
  (∃ a b, i = Fixed.nodeAddress a b) ∧
  (∃ a b, j = Fixed.nodeAddress a b) ∧ e = Equiv.refl State

def nodes : Nat → (Nat → State) → Nat → Program Bytes State State
  | 0, labels, pos => .done (labels pos)
  | n+1, labels, pos => bind (nodes n labels (2*pos)) fun a =>
      bind (nodes n labels (2*pos+1)) fun b =>
        .ask (Fixed.nodeAddress a b) fun root => .done root

theorem control_bind {I A B O : Type}
    (D : I → I → (A ≃ A) → Prop) (p q : Program I A B)
    (h : ControlOblivious D p q) (k l : B → Program I A O)
    (next : ∀ b, ControlOblivious D (k b) (l b)) :
    ControlOblivious D (bind p k) (bind q l) := by
  induction h with
  | done b => exact next b
  | ask i j e p q input h ih =>
      exact .ask i j e _ _ input ih

/-- Positive height ensures the publication is a received parent answer,
never the hidden historical leaf itself. There is no label-dependent abort,
retry, publication decision, or read-count branch. -/
theorem tree_control (n : Nat) (l m : Nat → State) (pos : Nat) :
    ControlOblivious NodeSubstitution (nodes (n+1) l pos) (nodes (n+1) m pos) := by
  induction n generalizing pos with
  | zero =>
      apply ControlOblivious.ask _ _ (Equiv.refl State)
      · exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩,rfl⟩
      · intro a; exact .done a
  | succ n ih =>
      apply control_bind NodeSubstitution _ _ (ih (2*pos))
      intro a
      apply control_bind NodeSubstitution _ _ (ih (2*pos+1))
      intro b
      apply ControlOblivious.ask _ _ (Equiv.refl State)
      · exact ⟨⟨a,b,rfl⟩,⟨a,b,rfl⟩,rfl⟩
      · intro root; exact .done root

def nodeCount : Nat → Nat
  | 0 => 0
  | n+1 => nodeCount n + nodeCount n + 1

theorem read_count (H : Bytes → State) (n : Nat) (labels : Nat → State) (pos : Nat) :
    (eval H (nodes n labels pos)).1.length = nodeCount n := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
      simp only [nodes,eval_bind,eval,List.length_append,List.length_cons,
        List.length_nil,ih,nodeCount]
      omega

theorem source_frame (x : Public) (a b : State) :
    Round84.Frame x .node (Fixed.nodeAddress a b) := .node a b

theorem source_height_control (kind : Tree) (l m : Nat → State) (pos : Nat) :
    ControlOblivious NodeSubstitution
      (nodes (Round89.treeHeight kind) l pos) (nodes (Round89.treeHeight kind) m pos) := by
  rw [Round89.height_eq]
  exact tree_control 17 l m pos

/-- A CONDITIONAL historical-label instance. The cache-coverage premise is
explicit and is not proved by heights, framing, or tree_control. It must hold
in both runs, including every retained subsequent read after a moved parent.
This theorem does not attach the historical-label sampler to the honest call. -/
theorem historical_labels_transport {V : Type} [Fintype V] [Nonempty V]
    (kind : Tree) (labels : V → Nat → State) (t : V → Table Bytes State)
    (coverage : ∀ v w, FreshCoverage NodeSubstitution
      (nodes (Round89.treeHeight kind) (labels v) 0)
      (nodes (Round89.treeHeight kind) (labels w) 0) (t v) (t w))
    (f : State → V → ℚ) :
    mean (fun v => lazyMean (nodes (Round89.treeHeight kind) (labels v) 0)
      (t v) (fun r => f r.2 v)) =
    mean (fun v => mean (fun w => lazyMean
      (nodes (Round89.treeHeight kind) (labels v) 0) (t v) (fun r => f r.2 w))) :=
  HiddenHistoryTransport (fun _ _ => NodeSubstitution) _ t
    (fun v w => source_height_control kind (labels v) (labels w) 0) coverage f

#print axioms control_bind
#print axioms tree_control
#print axioms read_count
#print axioms source_frame
#print axioms source_height_control
#print axioms historical_labels_transport
end AspisRR.Round128
