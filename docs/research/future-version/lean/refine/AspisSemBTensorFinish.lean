import AspisSemBTensorOuter
import AspisSemBTensorScatter
import AspisSemBCopyPatternFinish
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBTensorValueGroup semBTensorWeightGroup semBPatternOffset semBPatternId semBTensorPatternTerm

def semBTensorPatternGroup (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (patterns : Array aspis_core.field.QM31 14#usize) (j : Fin 4) : QM31Exact :=
  semBRange (fun k => if h : k<26 then
    absQM31 (arrayAt patterns (semBPatternId ⟨k,h⟩))*semBRange (semBTensorPatternTerm scratch s ⟨k,h⟩) 0 43 else 0)
    (semBPatternOffset ⟨j.val,by omega⟩) (semBPatternOffset ⟨j.val+1,by omega⟩)

/-- The complete emitted tensor finish, with coordinate sums as its explicit
mathematical interface. Equality with the model's link fold is separate. -/
theorem SemBFact_finish_selector_tensor_basis (scratch : Slice aspis_core.field.QM31)
    (patterns : Array aspis_core.field.QM31 14#usize) (s : Selectors)
    (hs : 103≤scratch.val.length)
    (cs : ∀ j : Fin scratch.val.length, CanonQM31 scratch.val[j.val])
    (cp : ∀ j, CanonQM31 (arrayAt patterns j))
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, finish_selector_tensor_basis scratch patterns s=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out.1 j)) ∧ (∀ j, CanonQM31 (arrayAt out.2 j)) ∧
      (∀ j, absQM31 (arrayAt out.1 j)=semBTensorValueGroup s j+semBTensorPatternGroup scratch s patterns j) ∧
      (∀ j, absQM31 (arrayAt out.2 j)=semBTensorWeightGroup scratch s j) := by
  have cz (n : Usize) : ∀ j, CanonQM31 (arrayAt (Array.repeat n aspis_core.field.QM31.ZERO) j) := by
    intro j; rw [semB_repeat_at]; exact qm31_zero_canon
  obtain ⟨a,ha,ca1,ca2,ea1,ea2⟩ := semB_tensor_outer scratch s
    (Array.repeat 4#usize aspis_core.field.QM31.ZERO) (Array.repeat 4#usize aspis_core.field.QM31.ZERO) 0#usize hs (cz _) (cz _) cs ch cl
  obtain ⟨ps,hps,cps,eps⟩ := semB_tensor_scatter scratch s (Array.repeat 26#usize aspis_core.field.QM31.ZERO) 0#usize hs (cz _) cs cl
  obtain ⟨v,hv,cv,ev⟩ := SemBFact_finish_pattern_basis_values a.1 ps patterns ca1 cps cp
  have evalues (j : Fin (4#usize).val) : absQM31 (arrayAt a.1 j)=semBTensorValueGroup s j := by
    simpa only [semB_repeat_at,absQM31_zero,show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true,zero_add] using ea1 j
  have eweights (j : Fin (4#usize).val) : absQM31 (arrayAt a.2 j)=semBTensorWeightGroup scratch s j := by
    simpa only [semB_repeat_at,absQM31_zero,show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true,zero_add] using ea2 j
  have epatterns (j : Fin (26#usize).val) : absQM31 (arrayAt ps j)=semBRange (semBTensorPatternTerm scratch s j) 0 43 := by
    simpa only [semB_repeat_at,absQM31_zero,show (0#usize).val=0 from by scalar_tac,zero_add] using eps j
  refine ⟨(v,a.2),?_,cv,ca2,?_,eweights⟩
  · simp only [finish_selector_tensor_basis,ha,hps,bind_tc_eq,bind_ok]
    cases a with
    | mk av aw =>
      change (do let x ← finish_pattern_basis_values av ps patterns
                 .ok (x,aw))=.ok (v,aw)
      rw [hv]
      simp only [bind_tc_eq,bind_ok]
  · intro j
    rw [ev,evalues]
    apply congrArg (fun x => semBTensorValueGroup s j+x)
    unfold semBPatternGroupValue semBPatternRange semBTensorPatternGroup semBRange
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    unfold semBPatternTerm
    split_ifs with h
    · rw [epatterns]; rfl
    · rfl

#check SemBFact_finish_selector_tensor_basis
#print axioms SemBFact_finish_selector_tensor_basis
end AspisRefine.Semantic
