import AspisSemanticValueBits0
import AspisQM31SquareRefine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Complete actual bit-range loop for xor12_z; no bit Booleanity is assumed. -/
theorem value_bits2_refines (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (a : Array aspis_core.field.QM31 33#usize) (i : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) (ca : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ out, add_value_lanes_loop2 o a i = .ok (o,out) ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=if 20+i.val≤j.val ∧ j.val<30 then
        valueBit o.xor12_z (j.val-20) else absQM31 (arrayAt a j)) := by
  by_cases hi : i.val<10
  · have hw : 96 < UScalar.size UScalarTy.Usize := by
      rw [UScalar.size_def]
      change 96 < 2^System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    let k : Fin (16#usize).val := ⟨i.val,by scalar_tac⟩
    obtain ⟨q,hq,cq,eq⟩ := qm31_square_refines (arrayAt o.xor12_z k) (hc k)
    obtain ⟨r,hr,cr,er⟩ := qm31_sub_refines q (arrayAt o.xor12_z k) cq (hc k)
    let addr := Usize.wrapping_add 20#usize i
    have eaddr : addr.val=20+i.val := by
      rw [Usize.wrapping_add_val_eq]
      simp only [show (20#usize).val=20 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨b,hb,eb⟩ := state_array_update a addr r (by rw [eaddr]; scalar_tac)
    have cb : ∀ j, CanonQM31 (arrayAt b j) := by
      intro j; rw [eb]; split_ifs; exact cr; exact ca j
    have estep : ∀ j, absQM31 (arrayAt b j)=if j.val=20+i.val then
        valueBit o.xor12_z i.val else absQM31 (arrayAt a j) := by
      intro j
      rw [eb,eaddr]
      by_cases hj : j.val=20+i.val
      · simp only [addr,k,if_pos hj,er,eq,valueBit,dif_pos (show i.val<16 from by omega)]
      · simp only [addr,if_neg hj]
    let t := Usize.wrapping_add i 1#usize
    have et : t.val=i.val+1 := by
      rw [Usize.wrapping_add_val_eq]
      simp only [show (1#usize).val=1 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    dsimp only [addr] at hb
    have body : add_value_lanes_loop2.body o a i = .ok (.cont (b,t)) := by
      dsimp only [k] at hq hr
      simp only [add_value_lanes_loop2.body,show i<10#usize from hi,ite_true,lift,
        array_index_at o.xor12_z i (by scalar_tac),hq,hr,hb,t,bind_ok]
    obtain ⟨out,ho,co,eo⟩ := value_bits2_refines o b t hc cb
    refine ⟨out,?_,co,?_⟩
    · unfold add_value_lanes_loop2
      rw [loop.eq_1]
      simp only [uncurry,body,bind_ok]
      exact ho
    · intro j
      rw [eo,estep,et]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
  · refine ⟨a,?_,ca,?_⟩
    · unfold add_value_lanes_loop2
      rw [loop.eq_1]
      simp only [uncurry,add_value_lanes_loop2.body,show ¬i<10#usize from hi,ite_false,bind_ok]
    · intro j
      rw [if_neg (by omega : ¬(20+i.val≤j.val ∧ j.val<30))]
termination_by 10-i.val
decreasing_by rw [et]; omega

#print axioms value_bits2_refines
end AspisRefine.Semantic
