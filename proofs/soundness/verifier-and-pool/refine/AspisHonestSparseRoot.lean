import AspisHonestSparseTree

/-! Forward root construction: all sparse queries authenticate the same full
symbolic tree. The input shape premises concern indices only. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseRoot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder
open HonestSparseTree

def frontier : Nat → List Nat → List Nat
  | 0, is => is
  | h+1, is => frontier h (countLevel is.length is).1

theorem frontier_root (h : Nat) (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    frontier h is = [0] := by
  induction h generalizing is with
  | zero =>
    cases is with
    | nil => exact False.elim (nonempty rfl)
    | cons i rest =>
      have hi : i = 0 := by have := bound i (by simp); simp only [pow_zero] at this; omega
      have hr : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        have hlt := (List.pairwise_cons.mp sorted).1 j hj
        have hb := bound j (List.mem_cons_of_mem i hj)
        simp only [pow_zero] at hb
        omega
      subst i; subst rest; rfl
  | succ h ih =>
    have shape := HonestSparseIndices.count_shape is.length is (Nat.le_refl _)
    apply ih
    · intro he
      exact nonempty (shape.2.1.mp he)
    · exact HonestSparseIndices.count_sorted is.length is (Nat.le_refl _) sorted
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := shape.2.2 p hp
      have hb := bound i hi
      rw [pow_succ] at hb
      omega

def construct (H : Bytes → State) (leaves : Nat → State) :
    Nat → Nat → List Nat → Live × Bytes
  | n, 0, is => (live (layer H leaves n) is, [])
  | n, h+1, is =>
    let step := HonestSparseLevel.construct H
      (fun i => layer H leaves n (siblingIndex i)) is.length (live (layer H leaves n) is)
    let tail := construct H leaves (n+1) h (countLevel is.length is).1
    (tail.1, step.2 ++ tail.2)

theorem construct_root (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) :
    (construct H leaves n h is).1 = live (layer H leaves (n+h)) (frontier h is) := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    simp only [construct, frontier]
    rw [ih]
    congr 2
    omega

theorem construct_length (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) :
    (construct H leaves n h is).2.length = 32*nodeCount h is := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    have step := HonestSparseLevel.indices H
      (fun i => layer H leaves n (siblingIndex i)) is.length (live (layer H leaves n) is)
    rw [live_indices] at step
    simp only [construct, List.length_append]
    rw [step.2, ih]
    simp only [nodeCount]
    omega

theorem run_construct (H : Bytes → State) (leaves : Nat → State)
    (n h : Nat) (is : List Nat) (extra : Bytes) :
    (eval H (runLevels h (live (layer H leaves n) is)
      ((construct H leaves n h is).2 ++ extra))).2 =
      some ((construct H leaves n h is).1, extra) := by
  induction h generalizing n is with
  | zero => rfl
  | succ h ih =>
    simp only [construct, List.append_assoc, runLevels, eval_bind]
    have len : (live (layer H leaves n) is).length = is.length := List.length_map ..
    rw [len, HonestSparseLevel.run_construct, HonestSparseTree.level_tree]
    exact ih _ _

/-- No root, run or authentication conclusion is supplied as a premise. -/
theorem honest_root (H : Bytes → State) (leaves : Nat → State)
    (h : Nat) (is : List Nat) (nonempty : is ≠ [])
    (sorted : is.Pairwise (· < ·)) (bound : ∀ i ∈ is, i < 2^h) :
    ∃ nodes : Bytes, nodes.length = 32*nodeCount h is ∧
      (eval H (runLevels h (live leaves is) nodes)).2 =
        some ([(0,layer H leaves h 0)], []) := by
  refine ⟨(construct H leaves 0 h is).2, construct_length H leaves 0 h is, ?_⟩
  have hr := run_construct H leaves 0 h is []
  rw [List.append_nil, construct_root, frontier_root h is nonempty sorted bound] at hr
  simpa only [layer, Nat.zero_add, live, List.map_cons, List.map_nil] using hr

#print axioms frontier_root
#print axioms construct_root
#print axioms construct_length
#print axioms run_construct
#print axioms honest_root
end AspisRefine.HonestSparseRoot
