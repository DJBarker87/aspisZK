import AspisSemanticValueBits1
import AspisSemanticValueBits2
import AspisSemanticReconstruct10
import AspisSemanticBaseMultiply
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The exact unweighted-range segment of emitted add_value_lanes.
Only the surrounding selector/packing calls are factored away. -/
def valueRangeSource (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    Result (aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings × Array aspis_core.field.QM31 33#usize) := do
  let a := Array.repeat 33#usize aspis_core.field.QM31.ZERO
  let (o1,a1) ← add_value_lanes_loop0 o a 0#usize
  let (o2,a2) ← add_value_lanes_loop1 o1 a1 0#usize
  let (o3,a3) ← add_value_lanes_loop2 o2 a2 0#usize
  let z ← reconstruct_10 o3.z
  let u ← reconstruct_10 o3.succ_z
  let hi := U32.wrapping_shl 1#u32 10#u32
  let u1 ← aspis_core.field.QM31.mul_m31 u hi
  let sum ← aspis_core.field.QM31.add z u1
  let v ← reconstruct_10 o3.xor12_z
  let hi1 := U32.wrapping_shl 1#u32 20#u32
  let v1 ← aspis_core.field.QM31.mul_m31 v hi1
  let total ← aspis_core.field.QM31.add sum v1
  let opened ← Array.index_usize o3.z 10#usize
  let diff ← aspis_core.field.QM31.sub opened total
  let a4 ← Array.update a3 30#usize diff
  let x ← Array.index_usize o3.succ_z 10#usize
  let a5 ← Array.update a4 31#usize x
  let y ← Array.index_usize o3.xor12_z 10#usize
  let out ← Array.update a5 32#usize y
  .ok (o3,out)

/-- Complete source unweighted range, including reconstruction and padding cells. -/
theorem value_range_refines (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j)) :
    ∃ out, valueRangeSource o = .ok (o,out) ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      List.ofFn (fun j : Fin 33 => absQM31 (arrayAt out j)) = R0P.valueRange
        ⟨fun j => absQM31 (arrayAt o.z j),fun j => absQM31 (arrayAt o.succ_z j),
          fun j => absQM31 (arrayAt o.xor12_z j)⟩ := by
  let a : Array aspis_core.field.QM31 33#usize := Array.repeat 33#usize aspis_core.field.QM31.ZERO
  have ca : ∀ j, CanonQM31 (arrayAt a j) := by
    intro j; simpa only [a,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  obtain ⟨a1,h1,c1,e1⟩ := value_bits0_refines o a 0#usize cz ca
  obtain ⟨a2,h2,c2,e2⟩ := value_bits1_refines o a1 0#usize cu c1
  obtain ⟨a3,h3,c3,e3⟩ := value_bits2_refines o a2 0#usize cv c2
  obtain ⟨z,hz,cz',ez⟩ := reconstruct10_refines o.z cz
  obtain ⟨u,hu,cu',eu⟩ := reconstruct10_refines o.succ_z cu
  obtain ⟨v,hv,cv',ev⟩ := reconstruct10_refines o.xor12_z cv
  have shift10 : U32.wrapping_shl 1#u32 10#u32=1024#u32 := by decide
  have shift20 : U32.wrapping_shl 1#u32 20#u32=1048576#u32 := by decide
  have c1024 : CanonM31 1024#u32 := by unfold CanonM31 P; scalar_tac
  have c1048576 : CanonM31 1048576#u32 := by unfold CanonM31 P; scalar_tac
  obtain ⟨u1,hu1,cu1,eu1⟩ := mul_base_word_refines u 1024#u32 cu' c1024
  obtain ⟨sum,hsum,csum,esum⟩ := qm31_add_refines z u1 cz' cu1
  obtain ⟨v1,hv1,cv1,ev1⟩ := mul_base_word_refines v 1048576#u32 cv' c1048576
  obtain ⟨total,htotal,ctotal,etotal⟩ := qm31_add_refines sum v1 csum cv1
  obtain ⟨diff,hdiff,cdiff,ediff⟩ := qm31_sub_refines (arrayAt o.z ⟨10,by scalar_tac⟩) total (cz _) ctotal
  obtain ⟨a4,h4,e4⟩ := state_array_update a3 30#usize diff (by scalar_tac)
  have c4 : ∀ j, CanonQM31 (arrayAt a4 j) := by
    intro j; rw [e4]; split_ifs; exact cdiff; exact c3 j
  obtain ⟨a5,h5,e5⟩ := state_array_update a4 31#usize (arrayAt o.succ_z ⟨10,by scalar_tac⟩) (by scalar_tac)
  have c5 : ∀ j, CanonQM31 (arrayAt a5 j) := by
    intro j; rw [e5]; split_ifs; exact cu _; exact c4 j
  obtain ⟨out,hout,eout⟩ := state_array_update a5 32#usize (arrayAt o.xor12_z ⟨10,by scalar_tac⟩) (by scalar_tac)
  refine ⟨out,?_,?_,?_⟩
  · have iz := array_index_at o.z 10#usize (by scalar_tac)
    have iu := array_index_at o.succ_z 10#usize (by scalar_tac)
    have iv := array_index_at o.xor12_z 10#usize (by scalar_tac)
    simp only [show (10#usize).val=10 from by scalar_tac] at iz iu iv
    simp only [valueRangeSource,h1,h2,h3,uncurry,shift10,shift20,hz,hu,hv,hu1,hsum,hv1,htotal,iz,iu,iv,hdiff,h4,h5,hout,a,bind_ok]
  · intro j; rw [eout]; split_ifs; exact cv _; exact c5 j
  · simp only [R0P.valueRange,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,List.append_nil]
    simp only [eout,e5,e4,e3,e2,e1,Fin.val_zero,Fin.val_succ,
      show (0#usize).val=0 from by scalar_tac,show (30#usize).val=30 from by scalar_tac,
      show (31#usize).val=31 from by scalar_tac,show (32#usize).val=32 from by scalar_tac,
      Nat.reduceAdd,Nat.reduceSub,Nat.reduceEqDiff,Nat.reduceLT,Nat.reduceLeDiff,ite_true,ite_false,true_and,and_true,false_and,and_false]
    simp only [valueBit,Fin.val_zero,Fin.val_succ,Nat.reduceAdd,Nat.reduceLT,dif_pos,ediff,etotal,esum,eu1,ev1,ez,eu,ev,
      show (1024#u32).val=1024 from by scalar_tac,show (1048576#u32).val=1048576 from by scalar_tac,Nat.cast_ofNat]
    rfl

#print axioms value_range_refines
end AspisRefine.Semantic
