import AspisSemBAppendLevel
import AspisSemBPairAdd
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

def semBAppendSum (index : U64) (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (start : Nat) (side : Bool) (j : Fin 2) : QM31Exact :=
  (((List.finRange 20).drop start).map (fun k => semBAppendTerm index k
    (arrayAt frontier ⟨k.val,by have := k.isLt; scalar_tac⟩) opened
    (arrayAt high ⟨34+k.val,by have := k.isLt; scalar_tac⟩) side j)).sum

theorem semB_append_sum_step (index : U64)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (start : Nat) (h : start<20) (side : Bool) (j : Fin 2) :
    semBAppendSum index frontier opened high start side j =
      semBAppendTerm index ⟨start,h⟩ (arrayAt frontier ⟨start,by scalar_tac⟩) opened
        (arrayAt high ⟨34+start,by scalar_tac⟩) side j+
      semBAppendSum index frontier opened high (start+1) side j := by
  unfold semBAppendSum
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp only [List.getElem_finRange,List.map_cons,List.sum_cons]
  rfl

/-- The append loop body factors through its exact two-cell updates. -/
theorem semB_append_body (index : U64)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (a b : Array aspis_core.field.QM31 2#usize) (level : Usize) :
    append_levels_packed_selector_tensor_loop.body index frontier opened high a b level =
      if level<20#usize then (do
        let f ← Array.index_usize frontier level
        let h ← Array.index_usize high (Usize.wrapping_add 34#usize level)
        let (x,y) ← append_level_packed_selector_tensor index level f opened h
        let a1 ← semBAdd2 a x
        let b1 ← semBAdd2 b y
        .ok (.cont (a1,b1,Usize.wrapping_add level 1#usize)))
      else .ok (.done (a,b)) := by
  simp only [append_levels_packed_selector_tensor_loop.body,semBAdd2,lift,bind_tc_eq,
    Aeneas.Std.bind_assoc,bind_ok]

/-- Entire remaining loop, including the exhausted branch. Canonicality and
input domains are proved at each step; no concrete recurrence is normalized. -/
theorem semB_append_loop (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (index : U64) (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : Array aspis_core.field.QM31 64#usize)
    (a b : Array aspis_core.field.QM31 2#usize) (level : Usize)
    (co : ∀ j, CanonQM31 (arrayAt opened j)) (ch : ∀ j, CanonQM31 (arrayAt high j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt frontier k) j))
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (cb : ∀ j, CanonQM31 (arrayAt b j)) :
    ∃ out, append_levels_packed_selector_tensor_loop index frontier opened high a b level=.ok out ∧
      (∀ (side : Bool) j, CanonQM31 (arrayAt (if side then out.2 else out.1) j)) ∧
      (∀ (side : Bool) (j : Fin 2), absQM31 (arrayAt (if side then out.2 else out.1) j)=
        absQM31 (arrayAt (if side then b else a) j)+semBAppendSum index frontier opened high level.val side j) := by
  by_cases hl : level.val<20
  · let f := arrayAt frontier ⟨level.val,by scalar_tac⟩
    let h := arrayAt high ⟨34+level.val,by scalar_tac⟩
    have hi : (Usize.wrapping_add 34#usize level).val=34+level.val :=
      (semB_public_offsets level 0#usize hl (by scalar_tac)).1
    obtain ⟨xy,he,ce,ee⟩ := SemBFact_append_level_packed_selector_tensor contract
      index level f opened h hl (ch _) co (cf _)
    rcases xy with ⟨x,y⟩
    obtain ⟨a1,ha1,ca1,ea1⟩ := semB_add2 a x ca (ce false)
    obtain ⟨b1,hb1,cb1,eb1⟩ := semB_add2 b y cb (ce true)
    let next := Usize.wrapping_add level 1#usize
    have en : next.val=level.val+1 := (semB_public_offsets level 0#usize hl (by scalar_tac)).2.1
    obtain ⟨out,ho,cout,eout⟩ := semB_append_loop contract index frontier opened high a1 b1 next co ch cf ca1 cb1
    refine ⟨out,?_,cout,?_⟩
    · have step : append_levels_packed_selector_tensor_loop.body index frontier opened high a b level =
          .ok (.cont (a1,b1,next)) := by
        rw [semB_append_body,if_pos (show level<20#usize from hl)]
        dsimp only [f,h] at he
        simp only [array_index_at frontier level (by scalar_tac),
          array_index_at high (Usize.wrapping_add 34#usize level) (by rw [hi]; scalar_tac),
          hi,he,bind_ok]
        change (do let aa ← semBAdd2 a x
                   let bb ← semBAdd2 b y
                   Result.ok (ControlFlow.cont (aa,bb,next) : ControlFlow _
                     ((Array aspis_core.field.QM31 2#usize) × (Array aspis_core.field.QM31 2#usize)))) = _
        simp only [ha1,hb1,bind_tc_eq,bind_ok]
      unfold append_levels_packed_selector_tensor_loop
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro side j
      rw [eout,en,semB_append_sum_step index frontier opened high level.val hl]
      cases side
      · change absQM31 (arrayAt a1 j)+_ = absQM31 (arrayAt a j)+_
        have ex : absQM31 (arrayAt x j)=semBAppendTerm index ⟨level.val,hl⟩ f opened h false j := ee false j
        rw [ea1,ex]
        exact add_assoc _ _ _
      · change absQM31 (arrayAt b1 j)+_ = absQM31 (arrayAt b j)+_
        have ey : absQM31 (arrayAt y j)=semBAppendTerm index ⟨level.val,hl⟩ f opened h true j := ee true j
        rw [eb1,ey]
        exact add_assoc _ _ _
  · refine ⟨(a,b),?_,?_,?_⟩
    · unfold append_levels_packed_selector_tensor_loop
      rw [loop.eq_1]
      simp only [semB_append_body,show ¬level<20#usize from hl,ite_false,bind_ok]
    · intro side j; cases side; exact ca j; exact cb j
    · intro side j
      simp only [semBAppendSum,List.drop_eq_nil_of_le («as»:=List.finRange 20) (by simpa using Nat.le_of_not_gt hl),
        List.map_nil,List.sum_nil,add_zero]
termination_by 20-level.val
decreasing_by rw [en]; omega

#check semB_append_sum_step
#check semB_append_body
#check semB_append_loop
#print axioms semB_append_sum_step
#print axioms semB_append_body
#print axioms semB_append_loop
end AspisRefine.Semantic
