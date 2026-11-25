# RR-SALT round 137

Proved bounded tree read-log and root transport, including a height-18 instance requiring correspondence only at indices below 262144. Pairing actual stages and histories, A1, the two-world bound, public replay, D0, A2, A3 and the composed RR end bound remain open. Out of scope: the real program; any bit figure.

Obligation note: these model lemmas advance RR obligation 15 toward obligation 13; they are not a source refinement or a composed security theorem.

`AspisRRSalt137Tree.lean:13`, `tree_read_swap_bounded`, proves the read-log renaming and result equality for a subtree when leaf addresses correspond below `(i+1)*2^n` and internal nodes avoid both swapped addresses. `tree_read_swap_height18` specializes this to the root of a height-18 tree and the indices below 262144. Both require a background oracle, two addresses, two leaf functions and internal-node separation. The bounded address correspondence remains a premise: actual paired histories and collision exclusions have not established it. No premise constrains the adversary. These theorems do not establish honest stage outputs or the sampler log.

Full statements and proofs follow.

```lean
import AspisRRSalt136Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt137
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

/-- Only leaves below the end of the selected subtree are required. -/
theorem tree_read_swap_bounded (H : Bytes → State) (a b : Bytes)
    (leaf leaf' : Nat → Leaf)
    (node_unaffected : ∀ n i,
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b) :
    ∀ n i, (∀ j < (i+1)*2^n, (leaf' j).address = Equiv.swap a b (leaf j).address) →
      eval (H ∘ Equiv.swap a b) (program nodeC (fun j => (leaf' j).address) n i) =
      ((eval H (program nodeC (fun j => (leaf j).address) n i)).1.map
        (fun p => (Equiv.swap a b p.1, p.2)),
       (eval H (program nodeC (fun j => (leaf j).address) n i)).2) := by
  intro n
  induction n with
  | zero =>
    intro i h
    have hi := h i (by simp)
    simp [program, eval, hi, Function.comp_def]
  | succ n ih =>
    intro i h
    have hleft : ∀ j < (2*i+1)*2^n, (leaf' j).address = Equiv.swap a b (leaf j).address := by
      intro j hj
      apply h j
      rw [pow_succ]
      nlinarith
    have hright : ∀ j < (2*i+1+1)*2^n, (leaf' j).address = Equiv.swap a b (leaf j).address := by
      intro j hj
      apply h j
      rw [pow_succ]
      nlinarith
    simp only [program, eval_bind, ih (2*i) hleft, ih (2*i+1) hright, eval,
      List.map_append, List.map_cons, List.map_nil, Function.comp_apply]
    rw [RoundSalt136.program_result H leaf n (2*i), RoundSalt136.program_result H leaf n (2*i+1)]
    have hn := node_unaffected n i
    simp [Equiv.swap_apply_def, hn.1, hn.2]

/-- Height-18 root and tree-read transport requires only the actual leaf range. -/
theorem tree_read_swap_height18 (H : Bytes → State) (a b : Bytes)
    (leaf leaf' : Nat → Leaf)
    (leaf_addr : ∀ i < 262144, (leaf' i).address = Equiv.swap a b (leaf i).address)
    (node_unaffected : ∀ n i,
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b) :
    eval (H ∘ Equiv.swap a b) (program nodeC (fun j => (leaf' j).address) 18 0) =
      ((eval H (program nodeC (fun j => (leaf j).address) 18 0)).1.map
        (fun p => (Equiv.swap a b p.1, p.2)),
       (eval H (program nodeC (fun j => (leaf j).address) 18 0)).2) := by
  apply tree_read_swap_bounded H a b leaf leaf' node_unaffected 18 0
  simpa using leaf_addr

#print axioms tree_read_swap_bounded
#print axioms tree_read_swap_height18
end AspisRR.RoundSalt137
end
```

A1 has not been formalized or submitted; there are no Lean residual goals for it. The next step is to pair sampler histories, including the selected derivation answer, and derive bounded stage leaf-address correspondence from the two collision exclusions. The sampler's `acc` receives the entire list of derivation answers for an attempt (`AspisRRSalt3Run.lean:99`); its dependence on a replaced answer must be addressed before claiming matching attempts or histories. This is an open proof issue, not a proved counterexample to A1. The pinned prover's satisfaction of eventual structural premises remains an open instance obligation. Earlier item status is unchanged. No doubled size figures are proved in this round.

The receipt records the successful focused compile and axioms audits. Landing check exits 0.

Status: target not yet established.
