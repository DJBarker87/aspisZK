import AspisHonestSparseBudget

/-! The forward sparse construction reaches the unchanged in-place verifier.
This is not yet the packed stored-proof/verifyMerged theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseInPlace
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder
open HonestSparseTree HonestSparseRoot
attribute [local instance] Classical.propDecidable

theorem honest_inPlace (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    ∃ nodes : Bytes, nodes.length = 32*nodeCount 18 is ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) nodes)).2 = true := by
  obtain ⟨nodes,len,run⟩ := honest_root H leaves 18 is nonempty sorted bound
  refine ⟨nodes,len,?_⟩
  have formed : AspisOneTx.wellFormedB 22 ((live leaves is).map Prod.fst) := by
    rw [live_indices]
    exact ⟨nonempty,length,sorted,bound⟩
  have mod : nodes.length % 32 = 0 := by rw [len]; omega
  simp only [AspisOneTx.verifyInPlaceB, if_pos (And.intro formed mod), eval_bind, run, eval]
  simp

/-- The generated slot has precisely the capacity and zero suffix the model
checks; its consumed prefix reaches the independently constructed root. -/
theorem honest_padded (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (cap : Nat) (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22)
    (capacity : nodeCount 18 is ≤ cap) :
    ∃ slot : Bytes, slot.length = 32*cap ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(cap-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true := by
  obtain ⟨nodes,len,run⟩ := honest_inPlace H leaves is nonempty sorted bound length
  have parts := HonestSparseLevels.padded_parts cap (nodeCount 18 is) nodes len capacity
  refine ⟨HonestSparseLevels.padded cap nodes, ?_, parts.2, ?_⟩
  · apply HonestSparseLevels.padded_length
    rw [len]
    omega
  · rw [parts.1]
    exact run

/-- Exact C1/C2 merged capacities, with no assumed count bound. -/
theorem honest_capacity296 (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 262144) (length : is.length ≤ 22) :
    ∃ slot : Bytes, slot.length = 32*296 ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(296-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true :=
  honest_padded H leaves is 296 nonempty sorted bound length
    (HonestSparseBudget.capacity296 is sorted bound length)

/-- Exact folded capacity, using its 16-bit leaf index inside the depth-18 tree. -/
theorem honest_capacity254 (H : Bytes → State) (leaves : Nat → State) (is : List Nat)
    (nonempty : is ≠ []) (sorted : is.Pairwise (· < ·))
    (bound : ∀ i ∈ is, i < 65536) (length : is.length ≤ 22) :
    ∃ slot : Bytes, slot.length = 32*254 ∧
      slot.drop (32*nodeCount 18 is) = List.replicate (32*(254-nodeCount 18 is)) 0 ∧
      (eval H (AspisOneTx.verifyInPlaceB 22 (layer H leaves 18 0)
        (live leaves is) (slot.take (32*nodeCount 18 is)))).2 = true :=
  honest_padded H leaves is 254 nonempty sorted
    (fun i hi => Nat.lt_trans (bound i hi) (by omega)) length
    (HonestSparseBudget.capacity254 is nonempty sorted bound length)

#print axioms honest_inPlace
#print axioms honest_padded
#print axioms honest_capacity296
#print axioms honest_capacity254
end AspisRefine.HonestSparseInPlace
