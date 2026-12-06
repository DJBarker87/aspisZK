import AspisSemBAppendFactor
import AspisSemBEmptyTarget
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- One append contribution to low-selector channel 0 (false) or 12 (true).
Targets and limb offsets are the existing digest model's targets. -/
def semBAppendTerm (index : U64) (level : Fin 20)
    (frontier : Array aspis_core.field.M31 8#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31)
    (side : Bool) (j : Fin 2) : QM31Exact :=
  if (index.val >>> level.val) &&& 1=0 then
    if side then 0 else absQM31 high * R0P.poseidonPackingFormula
      (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
      (fun k : Fin 4 => absQM31 (arrayAt opened ⟨8+(4*j.val+k.val),by have := j.isLt; have := k.isLt; scalar_tac⟩)-
        R0P.emptyRootRightTarget level ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩)
  else if side then absQM31 high * R0P.poseidonPackingFormula
    (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => absQM31 (arrayAt opened ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩)-
      ((arrayAt frontier ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val : QM31Exact))
    else 0

/-- Complete actual per-level append helper on the caller's level domain.
Both bit branches succeed canonically; no assumed execution/value premise. -/
theorem SemBFact_append_level_packed_selector_tensor
    (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (index : U64) (level : Usize)
    (frontier : Array aspis_core.field.M31 8#usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31)
    (hl : level.val<20) (ch : CanonQM31 high)
    (co : ∀ j, CanonQM31 (arrayAt opened j))
    (cf : ∀ j, CanonM31 (arrayAt frontier j)) :
    ∃ out, append_level_packed_selector_tensor index level frontier opened high=.ok out ∧
      (∀ (side : Bool) j, CanonQM31 (arrayAt (if side then out.2 else out.1) j)) ∧
      (∀ (side : Bool) (j : Fin 2), absQM31 (arrayAt (if side then out.2 else out.1) j)=
        semBAppendTerm index ⟨level.val,hl⟩ frontier opened high side j) := by
  let zero := Array.repeat 2#usize aspis_core.field.QM31.ZERO
  have cz : ∀ j, CanonQM31 (arrayAt zero j) := by
    intro j
    simpa only [zero,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  have ez : ∀ j, absQM31 (arrayAt zero j)=0 := by
    intro j
    simp only [zero,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate,absQM31_zero]
  rw [semB_append_factor index level frontier opened high hl ch]
  by_cases h : (index.val >>> level.val) &&& 1=0
  · rw [if_pos h]
    have he := SemBFact_empty_root contract level
    rw [dif_pos (show level.val<21 by omega)] at he
    obtain ⟨expected,he,ce,ee⟩ := he
    obtain ⟨a,ha,ca,ea⟩ := semB_right_digest high opened expected ch co ce
    refine ⟨(a,zero),?_,?_,?_⟩
    · simp only [he,ha,bind_ok]; rfl
    · intro side j
      cases side
      · exact ca j
      · exact cz j
    · intro side j
      cases side
      · rw [show (if false then (a,zero).2 else (a,zero).1)=a from rfl,ea]
        simp only [semBAppendTerm,if_pos h,Bool.false_eq_true,ite_false]
        congr 2
        funext k
        congr 1
        rw [semB_empty_target]
        have e7 := ee ⟨7,by omega⟩
        have ek := ee ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩
        change (arrayAt expected ⟨7,by scalar_tac⟩).val =
          R0P.emptyRootsNat (⟨level.val,hl⟩ : Fin 20).castSucc ⟨7,by omega⟩ at e7
        change (arrayAt expected ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val =
          R0P.emptyRootsNat (⟨level.val,hl⟩ : Fin 20).castSucc
            ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩ at ek
        rw [e7,ek]
        split_ifs with hk
        · rw [show (⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; omega⟩ : Fin 8)=
              ⟨7,by omega⟩ from Fin.ext hk]
        · rfl
      · simp only [semBAppendTerm,if_pos h,ite_true]
        exact ez j
  · rw [if_neg h]
    obtain ⟨a,ha,ca,ea⟩ := SemBFact_left_digest_packed_selector_tensor high opened frontier ch co cf
    refine ⟨(zero,a),?_,?_,?_⟩
    · simp only [ha,bind_ok]; rfl
    · intro side j
      cases side
      · exact cz j
      · exact ca j
    · intro side j
      cases side
      · simp only [semBAppendTerm,if_neg h,Bool.false_eq_true,ite_false]
        exact ez j
      · simpa only [semBAppendTerm,if_neg h,ite_true] using ea j

#check semBAppendTerm
#check SemBFact_append_level_packed_selector_tensor
#print axioms semBAppendTerm
#print axioms SemBFact_append_level_packed_selector_tensor
end AspisRefine.Semantic
