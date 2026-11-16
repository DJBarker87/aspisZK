import AspisSemBLeftDigest
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Whole emitted-domain factoring of the optional carry guard. -/
theorem semB_carry_source (carry : Usize) (opened : Array aspis_core.field.QM31 16#usize)
    (high : aspis_core.field.QM31) (frontier : Array aspis_core.field.M31 8#usize) :
    optional_carry_packed_selector_tensor carry opened high frontier =
      if carry<20#usize then left_digest_packed_selector_tensor high opened frontier
      else .ok (Array.repeat 2#usize aspis_core.field.QM31.ZERO) := by
  unfold optional_carry_packed_selector_tensor
  split_ifs <;> rfl

/-- Both carry branches, including the exhausted carry's exact zero output. -/
theorem SemBFact_optional_carry_packed_selector_tensor (carry : Usize)
    (opened : Array aspis_core.field.QM31 16#usize) (high : aspis_core.field.QM31)
    (frontier : Array aspis_core.field.M31 8#usize) (ch : CanonQM31 high)
    (co : ∀ j, CanonQM31 (arrayAt opened j)) (ce : ∀ j, CanonM31 (arrayAt frontier j)) :
    ∃ out, optional_carry_packed_selector_tensor carry opened high frontier=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=if carry.val<20 then
        absQM31 high * R0P.poseidonPackingFormula
          (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
          (fun k : Fin 4 =>
            absQM31 (arrayAt opened ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩)-
            ((arrayAt frontier ⟨4*j.val+k.val,by have := j.isLt; have := k.isLt; scalar_tac⟩).val : QM31Exact)) else 0) := by
  rw [semB_carry_source]
  by_cases hc : carry.val<20
  · rw [if_pos (show carry<20#usize from hc)]
    obtain ⟨out,ho,co,eo⟩ := SemBFact_left_digest_packed_selector_tensor high opened frontier ch co ce
    exact ⟨out,ho,co,fun j => by rw [if_pos hc]; exact eo j⟩
  · rw [if_neg (show ¬carry<20#usize from hc)]
    refine ⟨_,rfl,?_,?_⟩
    · intro j
      simpa only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
    · intro j
      simp only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate,absQM31_zero,if_neg hc]

#print axioms semB_carry_source
#print axioms SemBFact_optional_carry_packed_selector_tensor
end AspisRefine.Semantic
