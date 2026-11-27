import AspisMerkleCounting

/-! The existing model preserves strict order between parent levels. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

theorem countLevel_member (fuel : Nat) (is : List Nat) (parent : Nat)
    (member : parent ∈ (countLevel fuel is).1) :
    ∃ i ∈ is, parent = i/2 := by
  induction fuel generalizing is with
  | zero => simp [countLevel] at member
  | succ fuel ih =>
    cases is with
    | nil => simp [countLevel] at member
    | cons i rest =>
      cases rest with
      | nil => simp [countLevel] at member; exact ⟨i,by simp,member⟩
      | cons j rest =>
        simp only [countLevel] at member
        split at member
        · simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at member
          rcases member with rfl | member
          · exact ⟨i,by simp,rfl⟩
          · obtain ⟨k,hk,hp⟩ := ih rest member
            exact ⟨k,by simp [hk],hp⟩
        · simp only [List.mem_cons] at member
          rcases member with rfl | member
          · exact ⟨i,by simp,rfl⟩
          · obtain ⟨k,hk,hp⟩ := ih (j::rest) member
            exact ⟨k,by simp [hk],hp⟩

theorem countLevel_ordered (fuel : Nat) (is : List Nat)
    (ordered : is.Pairwise (· < ·)) :
    ((countLevel fuel is).1).Pairwise (· < ·) := by
  induction fuel generalizing is with
  | zero => simp [countLevel]
  | succ fuel ih =>
    cases is with
    | nil => simp [countLevel]
    | cons i rest =>
      cases rest with
      | nil => simp [countLevel]
      | cons j rest =>
        have ho := List.pairwise_cons.mp ordered
        have hj := List.pairwise_cons.mp ho.2
        have ij : i < j := ho.1 _ (by simp)
        by_cases both : paired i j
        · simp only [countLevel, both, decide_true, ↓reduceIte,
            List.drop_succ_cons, List.drop_zero, List.pairwise_cons]
          refine ⟨?_, ih rest hj.2⟩
          intro p hp
          obtain ⟨k,hk,rfl⟩ := countLevel_member fuel rest p hp
          have jk := hj.1 k hk
          unfold paired at both
          omega
        · have gap : i/2 < j/2 := by unfold paired at both; omega
          simp only [countLevel, both, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.pairwise_cons]
          refine ⟨?_, ih (j::rest) ho.2⟩
          intro p hp
          obtain ⟨k,hk,rfl⟩ := countLevel_member fuel (j::rest) p hp
          rcases List.mem_cons.mp hk with rfl | hk
          · exact gap
          · have jk := hj.1 k hk; omega

theorem runLevel_ordered (fuel : Nat) (H : Oracle) (live out : Live)
    (nodes remaining : Bytes) (ordered : (live.map Prod.fst).Pairwise (· < ·))
    (success : (eval H (runLevel fuel live nodes)).2 = some (out,remaining)) :
    (out.map Prod.fst).Pairwise (· < ·) := by
  rw [(runLevel_count fuel H live nodes out remaining success).1]
  exact countLevel_ordered fuel _ ordered

#print axioms countLevel_member
#print axioms countLevel_ordered
#print axioms runLevel_ordered
end AspisRefine.Merkle
