import AspisSemanticValueFactor
import AspisSemanticValueSelectors
import AspisSemanticArrayValues
import AspisSemanticFeePartial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Complete actual value consumer, including both zero-padding cells (stage-1 fee version:
`add_value_lanes` takes `fee_amount`; the conservation selector also weights
`fee_conservation.partial_range` at lane 49, and the second conservation lane subtracts the lifted
fee). `hfee` is the canonical-fee range (`fee < 2^30 < P`, from `CanonicalFee`); the new model
lanes are `feePartialRange` and the fee term, defined in AspisSemanticFeePartial from the emitted
schedule. -/
theorem add_value_refines (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (fee_amount : U32) (hfee : CanonM31 fee_amount)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    let row := R0P.copySelectorRow (absSelectors s)
    let weight := ((0+row 1008)+row 1010)+row 1012
    let model := (⟨fun j => absQM31 (arrayAt o.z j),fun j => absQM31 (arrayAt o.succ_z j),
      fun j => absQM31 (arrayAt o.xor12_z j)⟩ : R0P.Openings _)
    ∃ out, add_value_lanes fee_amount packed o s = .ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=((absQM31 (arrayAt packed j)+
        weight*packedWindow (R0P.valueRange model) 49 j.val)+
        row 1014*packedWindow (feePartialRange model) 49 j.val)+
        packedWindow [row 1014*((model.z 0-model.z 1)-model.z 2),
          row 1014*((model.succ 0-model.succ 1)-(fee_amount.val : QM31Exact))] 82 j.val) := by
  have bound49 : (49#usize).val+(33#usize).val≤96 := by scalar_tac
  have bound82 : (82#usize).val+(2#usize).val≤96 := by scalar_tac
  have nonempty33 : 0<(33#usize).val := by scalar_tac
  have bound49' : (49#usize).val+(31#usize).val≤96 := by scalar_tac
  have nonempty31 : 0<(31#usize).val := by scalar_tac
  have nonempty2 : 0<(2#usize).val := by scalar_tac
  dsimp only
  obtain ⟨selectors,hsel,csel,esel⟩ := value_selectors_refines contract s ch cl
  let s0 := arrayAt selectors ⟨0,by scalar_tac⟩
  let s1 := arrayAt selectors ⟨1,by scalar_tac⟩
  let s2 := arrayAt selectors ⟨2,by scalar_tac⟩
  obtain ⟨a,ha,ca,ea⟩ := qm31_add_refines aspis_core.field.QM31.ZERO s0 qm31_zero_canon (csel _)
  obtain ⟨b,hb,cb,eb⟩ := qm31_add_refines a s1 ca (csel _)
  obtain ⟨weight,hw,cw,ew⟩ := qm31_add_refines b s2 cb (csel _)
  obtain ⟨range,hrange,crange,erange⟩ := value_range_refines o cz cu cv
  obtain ⟨packed1,hp1,cp1,ep1⟩ := add_shared_preweighted_refines range packed 49#usize weight cw
    bound49 nonempty33 crange cp
  let addr := Usize.wrapping_add (Usize.wrapping_mul 16#usize VALUE_AUXILIARY_BLOCK) 6#usize
  have eaddr : addr.val=1014 := by
    have h := (value_row_address 6#usize (by scalar_tac)).2
    simpa only [show (6#usize).val=6 from by scalar_tac,Nat.reduceAdd] using h
  obtain ⟨conservation,hcons,ccons,econs⟩ := selector_row_refines s addr (by rw [eaddr]; decide) ch cl
  obtain ⟨part,hpart,cpart,epart⟩ := partial_range_refines o cz cu cv
  obtain ⟨packed2,hp2,cp2,ep2⟩ := add_shared_preweighted_refines part packed1 49#usize conservation
    ccons bound49' nonempty31 cpart cp1
  let z0 := arrayAt o.z ⟨0,by scalar_tac⟩
  let z1 := arrayAt o.z ⟨1,by scalar_tac⟩
  let z2 := arrayAt o.z ⟨2,by scalar_tac⟩
  let u0 := arrayAt o.succ_z ⟨0,by scalar_tac⟩
  let u1 := arrayAt o.succ_z ⟨1,by scalar_tac⟩
  obtain ⟨d0,hd0,cd0,ed0⟩ := qm31_sub_refines z0 z1 (cz _) (cz _)
  obtain ⟨d1,hd1,cd1,ed1⟩ := qm31_sub_refines d0 z2 cd0 (cz _)
  obtain ⟨r0,hr0,cr0,er0⟩ := qm31_mul_refines conservation d1 ccons cd1
  obtain ⟨d2,hd2,cd2,ed2⟩ := qm31_sub_refines u0 u1 (cu _) (cu _)
  obtain ⟨feeLane,hfl,cfl,efl⟩ := fee_lift_refines fee_amount hfee
  obtain ⟨d3,hd3,cd3,ed3⟩ := qm31_sub_refines d2 feeLane cd2 cfl
  obtain ⟨r1,hr1,cr1,er1⟩ := qm31_mul_refines conservation d3 ccons cd3
  let pairs := Array.make 2#usize [r0,r1]
  have cpairs : ∀ j, CanonQM31 (arrayAt pairs j) := by
    intro j
    have hj : j.val=0 ∨ j.val=1 := by have := j.isLt; scalar_tac
    rcases hj with h | h <;> simp [pairs,arrayAt,Array.make,Array.from_val,h,cr0,cr1]
  obtain ⟨out,ho,co,eo⟩ := add_preweighted_refines pairs packed2 82#usize bound82 nonempty2 cpairs cp2
  dsimp only [s0,s1,s2,z0,z1,z2,u0,u1,addr,pairs] at *
  refine ⟨out,?_,co,?_⟩
  · have ix0 := array_index_at selectors 0#usize (by scalar_tac)
    have ix1 := array_index_at selectors 1#usize (by scalar_tac)
    have ix2 := array_index_at selectors 2#usize (by scalar_tac)
    have iz0 := array_index_at o.z 0#usize (by scalar_tac)
    have iz1 := array_index_at o.z 1#usize (by scalar_tac)
    have iz2 := array_index_at o.z 2#usize (by scalar_tac)
    have iu0 := array_index_at o.succ_z 0#usize (by scalar_tac)
    have iu1 := array_index_at o.succ_z 1#usize (by scalar_tac)
    simp only [show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
      show (2#usize).val=2 from by scalar_tac] at ix0 ix1 ix2 iz0 iz1 iz2 iu0 iu1
    rw [add_value_factor]
    simp only [valueAccumulationSource,hsel,ix0,ix1,ix2,ha,hb,hw,hrange,uncurry,hp1,
      hcons,iz0,iz1,iz2,hd0,hd1,hr0,iu0,iu1,hd2,hr1,ho,hpart,hp2,hfl,hd3,bind_ok]
  · intro j
    rw [eo,ep2,ep1,preweighted_group_window,preweighted_group_window,preweighted_group_window]
    have rangeList : List.ofFn (fun j : Fin (33#usize).val => absQM31 (arrayAt range j)) = _ := erange
    have rangeEq := congrArg (fun xs => packedWindow xs 49 j.val) rangeList
    have partList : List.ofFn (fun j => absQM31 (arrayAt part j)) = _ := epart
    have partEq := congrArg (fun xs => packedWindow xs 49 j.val) partList
    have pairList : List.ofFn (fun j => absQM31 (arrayAt (Array.make 2#usize [r0,r1]) j)) =
        [absQM31 r0,absQM31 r1] :=
      (array_value_list (Array.make 2#usize [r0,r1])).trans
        (by simp only [Array.make,Array.from_val,List.map_cons,List.map_nil])
    have pairEq := congrArg (fun xs => packedWindow xs 82 j.val) pairList
    simp only [show (49#usize).val=49 from by scalar_tac,show (82#usize).val=82 from by scalar_tac]
    rw [rangeEq,partEq]
    refine (congrArg (fun v => _ + v) pairEq).trans ?_
    have consE : absQM31 conservation=R0P.copySelectorRow (absSelectors s) 1014 := by
      rw [econs]
      apply congrArg
      exact Fin.ext eaddr
    rw [ew,eb,ea,absQM31_zero,er0,er1,ed3,efl,ed1,ed0,ed2,consE]
    have e0 := esel ⟨0,by scalar_tac⟩
    have e1 := esel ⟨1,by scalar_tac⟩
    have e2 := esel ⟨2,by scalar_tac⟩
    simp only [Fin.val_mk,Nat.reduceMul,Nat.reduceAdd] at e0 e1 e2
    rw [e0,e1,e2]
    rfl

#print axioms add_value_refines
end AspisRefine.Semantic
