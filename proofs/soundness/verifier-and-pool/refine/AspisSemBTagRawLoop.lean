import AspisSemBTagRawStep
import AspisSemBOffsets
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBTagRawTerm (selectors : Selectors) (limb : Fin 4) (k : Nat) : Nat :=
  if h : k<272 then
    let i : Fin (272#usize).val := ⟨k,by scalar_tac⟩
    let high := core.convert.num.FromUsizeU8.from (arrayAt COPY_TAG_TERMS.1 i)
    let value := arrayAt selectors.high ⟨high.val,by
      have h := (semB_tag_word_bounds ⟨k,h⟩).1
      rw [core.convert.num.FromUsizeU8.from_val_eq]; scalar_tac⟩
    (semBQMWord value limb).val*(arrayAt COPY_TAG_TERMS.2 i).val
  else 0

def semBTagRawSuffix (selectors : Selectors) (limb : Fin 4) (start stop : Nat) : Nat :=
  ((List.range' start (stop-start)).map (semBTagRawTerm selectors limb)).sum

/-- Complete emitted inner raw loop on its actual at-most-four-term domain.
Every limb is the ordinary natural-number dot, with an explicit U64 bound. -/
theorem semB_tag_raw_loop (selectors : Selectors) (index stop : Usize)
    (raw : Array U64 4#usize) (n : Nat) (hi : index.val≤stop.val) (he : stop.val≤272)
    (hn : n+(stop.val-index.val)≤4)
    (cs : ∀ j, CanonQM31 (arrayAt selectors.high j))
    (hr : ∀ j, (arrayAt raw j).val≤n*2147483646^2) :
    ∃ out, copy_tag_coordinate_dot_loop0_loop0 selectors index stop raw=.ok (selectors,stop,out) ∧
      (∀ j, (arrayAt out j).val=(arrayAt raw j).val+
        semBTagRawSuffix selectors j index.val stop.val) ∧
      (∀ j, (arrayAt out j).val≤(n+(stop.val-index.val))*2147483646^2) := by
  by_cases h : index.val<stop.val
  · obtain ⟨a,ha,ea,ba⟩ := semB_tag_raw_step selectors stop index raw n (by omega) h he cs hr
    let next := Usize.wrapping_add index 1#usize
    have en : next.val=index.val+1 := semB_add_table _ _ (by scalar_tac)
    obtain ⟨out,ho,eo,bo⟩ := semB_tag_raw_loop selectors next stop a (n+1) (by rw [en]; omega) he (by rw [en]; omega) cs ba
    refine ⟨out,?_,?_,?_⟩
    · unfold copy_tag_coordinate_dot_loop0_loop0
      rw [loop.eq_1]
      simp only [ha,bind_ok]
      exact ho
    · intro j
      rw [eo,ea]
      have hd : stop.val-index.val=(stop.val-(index.val+1))+1 := by omega
      simp only [semBTagRawSuffix,en,hd,List.range'_succ,List.map_cons,List.sum_cons,
        semBTagRawTerm,dif_pos (by omega : index.val<272)]
      omega
    · intro j
      have e : n+1+(stop.val-next.val)=n+(stop.val-index.val) := by rw [en]; omega
      simpa only [e] using bo j
  · have ee : index=stop := by apply UScalar.val_eq_imp; omega
    refine ⟨raw,?_,?_,?_⟩
    · unfold copy_tag_coordinate_dot_loop0_loop0
      rw [loop.eq_1]
      simp only [copy_tag_coordinate_dot_loop0_loop0.body,show ¬index<stop from h,ite_false,bind_ok]
      rw [ee]
    · intro j
      simp only [semBTagRawSuffix,show stop.val-index.val=0 from by omega,List.range'_zero,List.map_nil,List.sum_nil,Nat.add_zero]
    · intro j
      simpa only [show stop.val-index.val=0 from by omega,Nat.add_zero] using hr j
termination_by stop.val-index.val
decreasing_by rw [en]; omega

#check semB_tag_raw_loop
#print axioms semB_tag_raw_loop
end AspisRefine.Semantic
