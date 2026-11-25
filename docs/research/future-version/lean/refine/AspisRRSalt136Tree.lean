import AspisRRSalt128Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt136
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

theorem program_result (H : Bytes → State) (leaf : Nat → Leaf) :
    ∀ n i, (eval H (program nodeC (fun j => (leaf j).address) n i)).2 =
      value nodeC leaf H n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; simp only [program, eval_bind, eval, value, ih]

/-- Tree-read transport from pointwise leaf correspondence and node
    separation. This is a helper, not the honest-stage coupling theorem. -/
theorem tree_read_swap (H : Bytes → State) (a b : Bytes)
    (leaf leaf' : Nat → Leaf)
    (leaf_addr : ∀ i, (leaf' i).address = Equiv.swap a b (leaf i).address)
    (node_unaffected : ∀ n i,
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b) :
    ∀ n i, eval (H ∘ Equiv.swap a b) (program nodeC (fun j => (leaf' j).address) n i) =
      ((eval H (program nodeC (fun j => (leaf j).address) n i)).1.map
        (fun p => (Equiv.swap a b p.1, p.2)),
       (eval H (program nodeC (fun j => (leaf j).address) n i)).2) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp [program, eval, leaf_addr, Function.comp_def]
  | succ n ih =>
    intro i
    simp only [program, eval_bind, ih, eval, List.map_append, List.map_cons, List.map_nil,
      Function.comp_apply]
    rw [program_result H leaf n (2*i), program_result H leaf n (2*i+1)]
    have h := node_unaffected n i
    simp [Equiv.swap_apply_def, h.1, h.2]

#print axioms program_result
#print axioms tree_read_swap
end AspisRR.RoundSalt136
end
