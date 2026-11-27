import R1SpendAppendBinding

/-! Forward append construction. Only the index and snapshot frontier influence
pathPrefix. The root and carried frontier are outputs, constructed symbolically. -/
set_option autoImplicit false
namespace AspisRefine.HonestAppend
open R0P AspisR1
variable {K : Type} [Field K] [DecidableEq K]

theorem step_congr (p q : Public K) (hi : p.nextPairIndex = q.nextPairIndex)
    (hf : p.snapshotFrontier = q.snapshotFrontier) (level : Fin 20) (cur : Digest K) :
    AppendPath.step p level cur = AppendPath.step q level cur := by
  simp only [AppendPath.step, digestBitZero, hi, hf]

theorem pathPrefix_congr (p q : Public K) (hi : p.nextPairIndex = q.nextPairIndex)
    (hf : p.snapshotFrontier = q.snapshotFrontier) (leaf : Digest K) (n : Nat) :
    AppendPath.pathPrefix p leaf n = AppendPath.pathPrefix q leaf n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [AppendPath.pathPrefix, ih]
    split
    · exact step_congr p q hi hf _ _
    · rfl

/-- Keep every non-carry frontier cell; construct the required carry cell. -/
def finish (p : Public K) (pair : Digest K) : Public K :=
  { p with nextRoot := AppendPath.pathPrefix p pair 20
           nextFrontier := fun level =>
             if level.val = digestCarry p.nextPairIndex then
               AppendPath.pathPrefix p pair level.val
             else p.snapshotFrontier level }

theorem finish_binding (p : Public K) (pair : Digest K)
    (hp : SpendRelation.outputPair p = some pair) :
    SpendRelation.AppendBinding (finish p pair) := by
  refine ⟨pair, ?_, ?_, ?_⟩
  · simpa only [SpendRelation.outputPair, finish] using hp
  · exact (pathPrefix_congr p (finish p pair) rfl rfl pair 20)
  · intro hc
    change (if digestCarry p.nextPairIndex = digestCarry p.nextPairIndex then _ else _) = _
    rw [if_pos rfl]
    exact pathPrefix_congr p (finish p pair) rfl rfl pair _

#print axioms step_congr
#print axioms pathPrefix_congr
#print axioms finish_binding
end AspisRefine.HonestAppend
