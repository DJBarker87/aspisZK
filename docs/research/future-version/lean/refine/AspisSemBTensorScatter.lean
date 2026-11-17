import AspisSemBTensorRange
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBPatternKey semBPatternOut

def semBTensorPatternTerm (scratch : Slice aspis_core.field.QM31) (s : Selectors) (j : Fin 26) (k : Nat) : QM31Exact :=
  if h : k<43 then
    if semBPatternOut ⟨k,h⟩=j then
      semBScratchAbs scratch (60+k)*absQM31 (arrayAt s.low (semBPatternKey ⟨k,h⟩).2.2) else 0
  else 0

/-- Native 43-coordinate scatter into the 26 pattern selectors. -/
theorem semB_tensor_scatter (scratch : Slice aspis_core.field.QM31) (s : Selectors)
    (a : Array aspis_core.field.QM31 26#usize) (coordinate : Usize)
    (hs : 103≤scratch.val.length)
    (ca : ∀ j, CanonQM31 (arrayAt a j))
    (cs : ∀ j : Fin scratch.val.length, CanonQM31 scratch.val[j.val])
    (cl : ∀ j, CanonQM31 (arrayAt s.low j)) :
    ∃ out, finish_selector_tensor_basis_loop1 scratch s a coordinate=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      ∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt a j)+semBRange (semBTensorPatternTerm scratch s j) coordinate.val 43 := by
  have hlen : (Slice.len (Array.to_slice COPY_PATTERN_LOCAL_COORDINATE_GROUPS)).val=43 := by simp [Slice.len]
  by_cases hc : coordinate.val<43
  · let c : Fin 43 := ⟨coordinate.val,hc⟩
    let output := core.convert.num.FromUsizeU8.from (arrayAt COPY_PATTERN_LOCAL_OUTPUT_COORDINATES ⟨coordinate.val,by scalar_tac⟩)
    let lowIndex := core.convert.num.FromUsizeU8.from (arrayAt COPY_PATTERN_LOCAL_COORDINATE_LOCALS ⟨coordinate.val,by scalar_tac⟩)
    have eoutput : output.val=(semBPatternOut c).val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq]; exact (semB_pattern_key_source c).2.2.2
    have elow : lowIndex.val=(semBPatternKey c).2.2.val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq]; exact (semB_pattern_key_source c).2.2.1
    have bo : output.val<26 := by rw [eoutput]; exact (semBPatternOut c).isLt
    have bl : lowIndex.val<16 := by rw [elow]; exact (semBPatternKey c).2.2.isLt
    let addr := Usize.wrapping_add COPY_SELECTOR_TENSOR_PATTERN_OFFSET coordinate
    have eaddr : addr.val=60+coordinate.val := by
      unfold addr; rw [COPY_SELECTOR_TENSOR_PATTERN_OFFSET]; exact semB_add_table _ _ (by scalar_tac)
    have ba : addr.val<scratch.val.length := by rw [eaddr]; omega
    obtain ⟨product,hp,cp,ep⟩ := qm31_mul_refines scratch.val[addr.val] (arrayAt s.low ⟨lowIndex.val,by scalar_tac⟩) (cs ⟨addr.val,ba⟩) (cl _)
    obtain ⟨sum,hv,cv,ev⟩ := qm31_add_refines (arrayAt a ⟨output.val,by scalar_tac⟩) product (ca _) cp
    obtain ⟨a1,ha1,ea1⟩ := state_array_update a output sum (by scalar_tac)
    have ca1 : ∀ j, CanonQM31 (arrayAt a1 j) := by intro j; rw [ea1]; split_ifs; exact cv; exact ca j
    let next := Usize.wrapping_add coordinate 1#usize
    have en : next.val=coordinate.val+1 := semB_add_table _ _ (by scalar_tac)
    obtain ⟨out,ho,co,eo⟩ := semB_tensor_scatter scratch s a1 next hs ca1 cs cl
    have step : finish_selector_tensor_basis_loop1.body scratch s a coordinate=.ok (.cont (a1,next)) := by
      simp only [finish_selector_tensor_basis_loop1.body,lift,bind_ok,
        show coordinate<Slice.len (Array.to_slice COPY_PATTERN_LOCAL_COORDINATE_GROUPS) from by change coordinate.val<_ ; rw [hlen]; exact hc,ite_true,
        array_index_at COPY_PATTERN_LOCAL_OUTPUT_COORDINATES coordinate (by scalar_tac),
        array_index_at COPY_PATTERN_LOCAL_COORDINATE_LOCALS coordinate (by scalar_tac)]
      change (do let low ← Array.index_usize s.low lowIndex
                 let q ← Array.index_usize a output
                 let q1 ← Slice.index_usize scratch addr
                 let q2 ← aspis_core.field.QM31.mul q1 low
                 let q3 ← aspis_core.field.QM31.add q q2
                 let a ← Array.update a output q3
                 .ok (ControlFlow.cont (a,next) : ControlFlow (Array aspis_core.field.QM31 26#usize × Usize) (Array aspis_core.field.QM31 26#usize)))=_
      simp only [array_index_at s.low lowIndex (by scalar_tac),array_index_at a output (by scalar_tac),semB_slice_index scratch addr ba,hp,hv,ha1,bind_tc_eq,bind_ok]
    refine ⟨out,?_,co,?_⟩
    · unfold finish_selector_tensor_basis_loop1; rw [loop.eq_1]; simp only [step,bind_ok]; exact ho
    · intro j
      rw [eo,en,ea1]
      have rangeStep : semBRange (semBTensorPatternTerm scratch s j) coordinate.val 43=
          semBTensorPatternTerm scratch s j coordinate.val+semBRange (semBTensorPatternTerm scratch s j) (coordinate.val+1) 43 := by
        have hn : 43-coordinate.val=(43-(coordinate.val+1))+1 := by omega
        simp only [semBRange,hn,List.range'_succ,List.map_cons,List.sum_cons]
      rw [rangeStep]
      by_cases hj : j.val=output.val
      · rw [if_pos hj,ev,ep]
        have je : (⟨output.val,by scalar_tac⟩ : Fin (26#usize).val)=j := Fin.ext hj.symm
        have lo : (⟨lowIndex.val,by scalar_tac⟩ : Fin (16#usize).val)=(semBPatternKey c).2.2 := Fin.ext elow
        have jo : semBPatternOut c=j := Fin.ext (by rw [←eoutput,hj])
        rw [je,lo]
        simp only [semBTensorPatternTerm,dif_pos hc,show semBPatternOut ⟨coordinate.val,hc⟩=j from jo,ite_true]
        rw [←semB_scratch_abs scratch addr.val ba,eaddr]
        exact add_assoc _ _ _
      · have jo : semBPatternOut c≠j := by intro h; apply hj; rw [eoutput,←h]
        simp only [if_neg hj,semBTensorPatternTerm,dif_pos hc,show semBPatternOut ⟨coordinate.val,hc⟩≠j from jo,ite_false,zero_add]
  · refine ⟨a,?_,ca,?_⟩
    · unfold finish_selector_tensor_basis_loop1; rw [loop.eq_1]
      simp only [finish_selector_tensor_basis_loop1.body,lift,bind_ok,
        show ¬coordinate<Slice.len (Array.to_slice COPY_PATTERN_LOCAL_COORDINATE_GROUPS) from by change ¬coordinate.val<_ ; rw [hlen]; exact hc,ite_false]
    · intro j; simp only [semBRange,show 43-coordinate.val=0 from by omega,List.range'_zero,List.map_nil,List.sum_nil,add_zero]
termination_by 43-coordinate.val
decreasing_by rw [en]; omega

#check semB_tensor_scatter
#print axioms semB_tensor_scatter
end AspisRefine.Semantic
