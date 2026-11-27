import AspisOneTxMergedSlot

/-! Forward construction of the exact frozen-order sparse sibling stream.
Only missing siblings are serialized. The hash function and sibling values
are data; the constructor assumes no successful execution or collision fact. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseLevel
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
attribute [local instance] Classical.propDecidable

/-- Next live prefix and the supplied sibling bytes, in executor order. -/
def construct (H : Bytes → State) (sibling : Nat → State) : Nat → Live → Live × Bytes
  | 0, _ => ([], [])
  | _+1, [] => ([], [])
  | fuel+1, (i,v)::rest =>
    let both := match rest with | (j,_)::_ => decide (paired i j) | [] => false
    let cs := if both then children v (rest.head!).2
      else if i % 2 = 0 then children v (sibling i) else children (sibling i) v
    let tail := construct H sibling fuel (if both then rest.drop 1 else rest)
    ((i/2, H (BinMerkle32Path.nodeInput cs))::tail.1,
      (if both then [] else bytes (sibling i)) ++ tail.2)

theorem state_prefix (s : State) (tail : Bytes) :
    SemanticRecordCodec.decodeState ((bytes s ++ tail).take 32) = some s ∧
    (bytes s ++ tail).drop 32 = tail := by
  have len : (bytes s).length = 32 := by simp [bytes]
  constructor
  · rw [List.take_left' len]
    exact SemanticRecordCodec.decodeState_bytes s
  · rw [← len, List.drop_left]

/-- Extra bytes remain untouched, enabling composition between levels. -/
theorem run_construct (H : Bytes → State) (sibling : Nat → State)
    (fuel : Nat) (live : Live) (extra : Bytes) :
    (eval H (runLevel fuel live ((construct H sibling fuel live).2 ++ extra))).2 =
      some ((construct H sibling fuel live).1, extra) := by
  induction fuel generalizing live with
  | zero => rfl
  | succ fuel ih =>
    cases live with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [construct, runLevel, Bool.false_eq_true, ite_false,
          List.append_assoc]
        rw [(state_prefix (sibling i) _).1]
        simp only [eval, eval_bind, (state_prefix (sibling i) _).2]
        rw [ih]
        rfl
      | cons entry rest =>
        rcases entry with ⟨j,w⟩
        by_cases hp : paired i j
        · simp only [construct, runLevel, decide_eq_true hp, ite_true, List.drop_succ_cons,
            List.drop_zero, List.head!_cons, List.nil_append, eval, eval_bind]
          rw [ih]
          rfl
        · simp only [construct, runLevel, decide_eq_false hp, Bool.false_eq_true, ite_false, List.append_assoc]
          rw [(state_prefix (sibling i) _).1]
          simp only [eval, eval_bind, (state_prefix (sibling i) _).2]
          rw [ih]
          rfl

/-- The constructor's index projection is exactly the model's node counter. -/
theorem indices (H : Bytes → State) (sibling : Nat → State)
    (fuel : Nat) (live : Live) :
    (construct H sibling fuel live).1.map Prod.fst =
      (countLevel fuel (live.map Prod.fst)).1 ∧
    (construct H sibling fuel live).2.length =
      32 * (countLevel fuel (live.map Prod.fst)).2 := by
  induction fuel generalizing live with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    cases live with
    | nil => exact ⟨rfl,rfl⟩
    | cons entry rest =>
      rcases entry with ⟨i,v⟩
      cases rest with
      | nil =>
        have h := ih []
        simp only [List.map_nil] at h
        simp only [construct, countLevel, List.map_cons, List.map_nil,
          Bool.false_eq_true, ite_false, List.length_append, bytes, List.length_ofFn]
        constructor
        · exact congrArg (List.cons (i/2)) h.1
        · omega
      | cons entry rest =>
        rcases entry with ⟨j,w⟩
        by_cases hp : paired i j
        · have h := ih rest
          simpa only [construct, countLevel, List.map_cons, decide_eq_true hp, ite_true,
            List.drop_succ_cons, List.drop_zero, List.nil_append, List.map_nil,
            List.length_nil, Nat.add_zero] using
            And.intro (congrArg (List.cons (i/2)) h.1) h.2
        · have h := ih ((j,w)::rest)
          simp only [List.map_cons] at h
          simp only [construct, countLevel, List.map_cons, decide_eq_false hp, Bool.false_eq_true, ite_false,
            List.length_append, bytes, List.length_ofFn]
          constructor
          · exact congrArg (List.cons (i/2)) h.1
          · omega

#print axioms state_prefix
#print axioms run_construct
#print axioms indices
end AspisRefine.HonestSparseLevel
