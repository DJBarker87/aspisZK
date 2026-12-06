import AspisHonestSparseLevel

/-! Forward composition through the actual breadth-first executor. The suffix
lemma records exact sibling consumption, including the model nodeCount. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseLevels
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder

/-- Sibling data is indexed by remaining height; no authentication fact is stored. -/
def construct (H : Bytes → State) (sibling : Nat → Nat → State) :
    Nat → Live → Live × Bytes
  | 0, live => (live, [])
  | h+1, live =>
    let step := HonestSparseLevel.construct H (sibling h) live.length live
    let tail := construct H sibling h step.1
    (tail.1, step.2 ++ tail.2)

theorem run_construct (H : Bytes → State) (sibling : Nat → Nat → State)
    (h : Nat) (live : Live) (extra : Bytes) :
    (eval H (runLevels h live ((construct H sibling h live).2 ++ extra))).2 =
      some ((construct H sibling h live).1, extra) := by
  induction h generalizing live with
  | zero => rfl
  | succ h ih =>
    simp only [construct, List.append_assoc, runLevels, eval_bind]
    rw [HonestSparseLevel.run_construct]
    exact ih _

theorem bytes_length (H : Bytes → State) (sibling : Nat → Nat → State)
    (h : Nat) (live : Live) :
    (construct H sibling h live).2.length = 32 * nodeCount h (live.map Prod.fst) := by
  induction h generalizing live with
  | zero => rfl
  | succ h ih =>
    have step := HonestSparseLevel.indices H (sibling h) live.length live
    simp only [construct, List.length_append]
    rw [ih, step.2, step.1]
    simp only [nodeCount, List.length_map]
    omega

/-- Whole-word zero padding is appended after the exact consumed prefix. -/
def padded (cap : Nat) (nodes : Bytes) : Bytes :=
  nodes ++ List.replicate (32*cap - nodes.length) 0

theorem padded_length (cap : Nat) (nodes : Bytes) (bound : nodes.length ≤ 32*cap) :
    (padded cap nodes).length = 32*cap := by
  simp only [padded, List.length_append, List.length_replicate]
  omega

theorem padded_parts (cap count : Nat) (nodes : Bytes)
    (len : nodes.length = 32*count) (bound : count ≤ cap) :
    (padded cap nodes).take (32*count) = nodes ∧
    (padded cap nodes).drop (32*count) = List.replicate (32*(cap-count)) 0 := by
  have sub : 32*cap - nodes.length = 32*(cap-count) := by omega
  constructor
  · rw [padded, ← len, List.take_left]
  · rw [padded, ← len, List.drop_left, sub]

#print axioms run_construct
#print axioms bytes_length
#print axioms padded_length
#print axioms padded_parts
end AspisRefine.HonestSparseLevels
