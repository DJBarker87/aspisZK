import AspisRRSalt127Coupling
import AspisRRSalt46Grammar

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt128
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

/-- Swapping the two input addresses transfers the old answer to the new address. -/
theorem swap_leaf_answer (H : Bytes → State) (a b : Bytes) :
    (H ∘ Equiv.swap a b) b = H a := by
  simp

/-- If the leaf answers agree and no old internal node address is swapped,
    the recursive node values agree at every height. -/
theorem swap_tree_values (H : Bytes → State) (a b : Bytes)
    (leaf leaf' : Nat → Leaf)
    (leaf_answers : ∀ i, (H ∘ Equiv.swap a b) (leaf' i).address = H (leaf i).address)
    (node_unaffected : ∀ n i,
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b) :
    ∀ n i, value nodeC leaf' (H ∘ Equiv.swap a b) n i = value nodeC leaf H n i := by
  intro n
  induction n with
  | zero => intro i; exact leaf_answers i
  | succ n ih =>
    intro i
    simp only [value, ih, Function.comp_apply]
    have h := node_unaffected n i
    simp [Equiv.swap_apply_def, h.1, h.2]

#print axioms swap_leaf_answer
#print axioms swap_tree_values
end AspisRR.RoundSalt128
end
