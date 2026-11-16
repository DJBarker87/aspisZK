import AspisMerkleKeys

/-! Symbolic model counting, independent of digest values. These are model
lemmas; the mutable emitted loop join is a separate obligation. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

@[simp] theorem countLevel_nil (fuel : Nat) : countLevel fuel [] = ([], 0) := by
  cases fuel <;> rfl

theorem countLevel_bounds (fuel : Nat) (is : List Nat) :
    (countLevel fuel is).1.length ≤ is.length ∧
    (countLevel fuel is).2 ≤ is.length := by
  induction fuel generalizing is with
  | zero => simp [countLevel]
  | succ fuel ih =>
    cases is with
    | nil => simp [countLevel]
    | cons i rest =>
      cases rest with
      | nil => simp [countLevel]
      | cons j rest =>
        simp only [countLevel]
        split
        · have h := ih rest
          simp only [List.drop_succ_cons, List.drop_zero, List.length_cons] at *
          constructor <;> omega
        · have h := ih (j::rest)
          simp only [List.length_cons] at *
          constructor <;> omega

/-- Each occupied pair uses no stored sibling; each unpaired input uses one.
Thus twice the parent count equals live inputs plus supplied siblings. -/
theorem countLevel_accounting (fuel : Nat) (is : List Nat)
    (enough : is.length ≤ fuel) :
    2 * (countLevel fuel is).1.length = is.length + (countLevel fuel is).2 := by
  induction fuel generalizing is with
  | zero => have he : is = [] := by cases is <;> simp_all
            subst is; rfl
  | succ fuel ih =>
    cases is with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | nil => simp [countLevel]
      | cons j rest =>
        simp only [countLevel]
        split
        · have h := ih rest (by simp only [List.length_cons] at enough; omega)
          simp only [List.drop_succ_cons, List.drop_zero, List.length_cons] at *
          omega
        · have h := ih (j::rest) (by simp only [List.length_cons] at enough ⊢; omega)
          simp only [List.length_cons] at *
          omega

theorem nodeCount_bound (height : Nat) (is : List Nat) :
    nodeCount height is ≤ height * is.length := by
  induction height generalizing is with
  | zero => simp [nodeCount]
  | succ height ih =>
    have hb := countLevel_bounds is.length is
    have hi := ih (countLevel is.length is).1
    simp only [nodeCount]
    calc
      (countLevel is.length is).2 + nodeCount height (countLevel is.length is).1
          ≤ is.length + height * is.length :=
        Nat.add_le_add hb.2 (hi.trans (Nat.mul_le_mul_left height hb.1))
      _ = (height+1)*is.length := by simp [Nat.add_mul, Nat.add_comm]

/-- This is a model bound, not yet an emitted call-count bound. -/
theorem merged_sibling_bound (is : List Nat) (bounded : is.length ≤ 22) :
    nodeCount 18 is ≤ 396 ∧ 32 * nodeCount 18 is ≤ 12672 := by
  have h := nodeCount_bound 18 is
  constructor <;> omega

/-- Successful model traversal consumes exactly 32 bytes per supplied sibling.
This identifies nodeCount's unit without evaluating any concrete tree. -/
theorem runLevel_count (fuel : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (out : Live) (remaining : Bytes)
    (success : (eval H (runLevel fuel live nodes)).2 = some (out, remaining)) :
    out.map Prod.fst = (countLevel fuel (live.map Prod.fst)).1 ∧
    remaining = nodes.drop (32 * (countLevel fuel (live.map Prod.fst)).2) := by
  induction fuel generalizing live nodes out remaining with
  | zero =>
    simp only [runLevel, eval, Option.some.injEq, Prod.mk.injEq] at success
    rcases success with ⟨rfl, rfl⟩
    simp [countLevel]
  | succ fuel ih =>
    cases live with
    | nil =>
      simp only [runLevel, eval, Option.some.injEq, Prod.mk.injEq] at success
      rcases success with ⟨rfl, rfl⟩
      simp [countLevel]
    | cons head rest =>
      rcases head with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [runLevel, Bool.false_eq_true, ↓reduceIte] at success
        cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) with
        | none => simp [hd, eval] at success
        | some sibling =>
          simp only [hd, eval, eval_bind] at success
          cases ht : (eval H (runLevel fuel [] (nodes.drop 32))).2 with
          | none => simp [ht, eval] at success
          | some x =>
            rcases x with ⟨next,rem⟩
            simp only [ht, eval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
            rcases success with ⟨rfl,rfl⟩
            have h := ih [] (nodes.drop 32) next rem ht
            simpa [countLevel] using h
      | cons head rest =>
        rcases head with ⟨j,u⟩
        by_cases hp : paired i j
        · simp only [runLevel, hp, decide_true, ↓reduceIte, List.drop_succ_cons,
            List.drop_zero, List.head!_cons, eval, eval_bind] at success
          cases ht : (eval H (runLevel fuel rest nodes)).2 with
          | none => simp [ht, eval] at success
          | some x =>
            rcases x with ⟨next,rem⟩
            simp only [ht, eval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
            rcases success with ⟨rfl,rfl⟩
            have h := ih rest nodes next rem ht
            simpa [countLevel, hp] using h
        · simp only [runLevel, hp, decide_false, Bool.false_eq_true, ↓reduceIte] at success
          cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) with
          | none => simp [hd, eval] at success
          | some sibling =>
            simp only [hd, eval, eval_bind] at success
            cases ht : (eval H (runLevel fuel ((j,u)::rest) (nodes.drop 32))).2 with
            | none => simp [ht, eval] at success
            | some x =>
              rcases x with ⟨next,rem⟩
              simp only [ht, eval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
              rcases success with ⟨rfl,rfl⟩
              have h := ih ((j,u)::rest) (nodes.drop 32) next rem ht
              simpa [countLevel, hp, List.drop_drop, Nat.mul_add, Nat.add_comm] using h

theorem runLevel_available (fuel : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (out : Live) (remaining : Bytes)
    (success : (eval H (runLevel fuel live nodes)).2 = some (out, remaining)) :
    32 * (countLevel fuel (live.map Prod.fst)).2 ≤ nodes.length := by
  induction fuel generalizing live nodes out remaining with
  | zero =>
    simp only [runLevel, eval, Option.some.injEq, Prod.mk.injEq] at success
    rcases success with ⟨rfl, rfl⟩
    simp [countLevel]
  | succ fuel ih =>
    cases live with
    | nil =>
      simp only [runLevel, eval, Option.some.injEq, Prod.mk.injEq] at success
      rcases success with ⟨rfl, rfl⟩
      simp [countLevel]
    | cons head rest =>
      rcases head with ⟨i,v⟩
      cases rest with
      | nil =>
        simp only [runLevel, Bool.false_eq_true, ↓reduceIte] at success
        cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) with
        | none => simp [hd, eval] at success
        | some sibling =>
          simp only [hd, eval, eval_bind] at success
          cases ht : (eval H (runLevel fuel [] (nodes.drop 32))).2 with
          | none => simp [ht, eval] at success
          | some x =>
            rcases x with ⟨next,rem⟩
            simp only [ht, eval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
            rcases success with ⟨rfl,rfl⟩
            have h := ih [] (nodes.drop 32) next rem ht
            have width : 32 ≤ nodes.length := by
              unfold AspisR1.SemanticRecordCodec.decodeState at hd
              split at hd
              · rename_i hw; simp only [List.length_take] at hw; omega
              · contradiction
            simpa [countLevel] using width
      | cons head rest =>
        rcases head with ⟨j,u⟩
        by_cases hp : paired i j
        · simp only [runLevel, hp, decide_true, ↓reduceIte, List.drop_succ_cons,
            List.drop_zero, List.head!_cons, eval, eval_bind] at success
          cases ht : (eval H (runLevel fuel rest nodes)).2 with
          | none => simp [ht, eval] at success
          | some x =>
            rcases x with ⟨next,rem⟩
            simp only [ht, eval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
            rcases success with ⟨rfl,rfl⟩
            have h := ih rest nodes next rem ht
            simpa [countLevel, hp] using h
        · simp only [runLevel, hp, decide_false, Bool.false_eq_true, ↓reduceIte] at success
          cases hd : AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) with
          | none => simp [hd, eval] at success
          | some sibling =>
            simp only [hd, eval, eval_bind] at success
            cases ht : (eval H (runLevel fuel ((j,u)::rest) (nodes.drop 32))).2 with
            | none => simp [ht, eval] at success
            | some x =>
              rcases x with ⟨next,rem⟩
              simp only [ht, eval, Option.map_some, Option.some.injEq, Prod.mk.injEq] at success
              rcases success with ⟨rfl,rfl⟩
              have h := ih ((j,u)::rest) (nodes.drop 32) next rem ht
              have width : 32 ≤ nodes.length := by
                unfold AspisR1.SemanticRecordCodec.decodeState at hd
                split at hd
                · rename_i hw; simp only [List.length_take] at hw; omega
                · contradiction
              simp only [countLevel, List.map_cons, hp, decide_false, Bool.false_eq_true,
                ↓reduceIte, Nat.mul_add, Nat.mul_one, List.length_drop] at h ⊢
              omega

theorem runLevels_count (height : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (out : Live) (remaining : Bytes)
    (success : (eval H (runLevels height live nodes)).2 = some (out, remaining)) :
    remaining = nodes.drop (32 * nodeCount height (live.map Prod.fst)) := by
  induction height generalizing live nodes out remaining with
  | zero =>
    simp only [runLevels, eval, Option.some.injEq, Prod.mk.injEq] at success
    rcases success with ⟨rfl,rfl⟩
    simp [nodeCount]
  | succ height ih =>
    simp only [runLevels, eval_bind] at success
    cases ht : (eval H (runLevel live.length live nodes)).2 with
    | none => simp [ht, eval] at success
    | some x =>
      rcases x with ⟨next,rest⟩
      simp only [ht] at success
      obtain ⟨indices,bytes⟩ := runLevel_count live.length H live nodes next rest ht
      have h := ih next rest out remaining success
      rw [h, bytes, List.drop_drop, indices]
      simp [nodeCount, List.length_map, Nat.mul_add, Nat.add_comm]

theorem runLevels_available (height : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (out : Live) (remaining : Bytes)
    (success : (eval H (runLevels height live nodes)).2 = some (out, remaining)) :
    32 * nodeCount height (live.map Prod.fst) ≤ nodes.length := by
  induction height generalizing live nodes out remaining with
  | zero => simp [nodeCount]
  | succ height ih =>
    simp only [runLevels, eval_bind] at success
    cases ht : (eval H (runLevel live.length live nodes)).2 with
    | none => simp [ht, eval] at success
    | some x =>
      rcases x with ⟨next,rest⟩
      simp only [ht] at success
      obtain ⟨indices,bytes⟩ := runLevel_count live.length H live nodes next rest ht
      have first := runLevel_available live.length H live nodes next rest ht
      have tail := ih next rest out remaining success
      rw [bytes, List.length_drop, indices] at tail
      simp only [nodeCount, List.length_map, Nat.mul_add]
      omega

theorem runLevels_exact_bytes (height : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (out : Live) (remaining : Bytes)
    (success : (eval H (runLevels height live nodes)).2 = some (out, remaining)) :
    nodes.length = 32 * nodeCount height (live.map Prod.fst) + remaining.length := by
  have bound := runLevels_available height H live nodes out remaining success
  rw [runLevels_count height H live nodes out remaining success, List.length_drop]
  omega

#print axioms runLevel_available
#print axioms runLevels_available
#print axioms runLevels_exact_bytes

#print axioms runLevels_count

#print axioms runLevel_count

#print axioms countLevel_nil
#print axioms countLevel_bounds
#print axioms countLevel_accounting
#print axioms nodeCount_bound
#print axioms merged_sibling_bound
end AspisRefine.Merkle
