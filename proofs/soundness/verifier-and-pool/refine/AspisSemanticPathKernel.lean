import AspisSemanticAbsorptionKernel
import R0P.Path
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- The actual factored path kernel equals the existing literal model on all
canonical field inputs; no Boolean condition on the opened bit is assumed. -/
theorem path_factored_refines (selector : aspis_core.field.QM31)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (hs : CanonQM31 selector)
    (hz : ∀ j, CanonQM31 (arrayAt o.z j))
    (hu : ∀ j, CanonQM31 (arrayAt o.succ_z j)) :
    ∃ out : Array aspis_core.field.QM31 (Usize.ofNat 17 (by scalar_tac)),
      path_lanes_factored selector o = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      List.ofFn (fun j : Fin 17 => absQM31 (arrayAt out j)) =
        R0P.pathLanes (absQM31 selector)
          ⟨(fun j => absQM31 (arrayAt o.z j)),
            (fun j => absQM31 (arrayAt o.succ_z j)),
            (fun j => absQM31 (arrayAt o.xor12_z j))⟩ := by
  have v0 : (0#usize).val=0 := by scalar_tac
  have v1 : (1#usize).val=1 := by scalar_tac
  have v2 : (2#usize).val=2 := by scalar_tac
  have v3 : (3#usize).val=3 := by scalar_tac
  have v4 : (4#usize).val=4 := by scalar_tac
  have v5 : (5#usize).val=5 := by scalar_tac
  have v6 : (6#usize).val=6 := by scalar_tac
  have v7 : (7#usize).val=7 := by scalar_tac
  have v8 : (8#usize).val=8 := by scalar_tac
  have v9 : (9#usize).val=9 := by scalar_tac
  have v10 : (10#usize).val=10 := by scalar_tac
  have v11 : (11#usize).val=11 := by scalar_tac
  have v12 : (12#usize).val=12 := by scalar_tac
  have v13 : (13#usize).val=13 := by scalar_tac
  have v14 : (14#usize).val=14 := by scalar_tac
  have v15 : (15#usize).val=15 := by scalar_tac
  have v16 : (16#usize).val=16 := by scalar_tac
  have hw : 32 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 32 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have w1 : Usize.wrapping_add 8#usize 1#usize = 9#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [v8,v1,v9]
    exact Nat.mod_eq_of_lt (by omega)
  have w2 : Usize.wrapping_add 8#usize 2#usize = 10#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [v8,v2,v10]
    exact Nat.mod_eq_of_lt (by omega)
  have w3 : Usize.wrapping_add 8#usize 3#usize = 11#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [v8,v3,v11]
    exact Nat.mod_eq_of_lt (by omega)
  have w4 : Usize.wrapping_add 8#usize 4#usize = 12#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [v8,v4,v12]
    exact Nat.mod_eq_of_lt (by omega)
  have w5 : Usize.wrapping_add 8#usize 5#usize = 13#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [v8,v5,v13]
    exact Nat.mod_eq_of_lt (by omega)
  have w6 : Usize.wrapping_add 8#usize 6#usize = 14#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [v8,v6,v14]
    exact Nat.mod_eq_of_lt (by omega)
  have w7 : Usize.wrapping_add 8#usize 7#usize = 15#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    simp only [v8,v7,v15]
    exact Nat.mod_eq_of_lt (by omega)
  have iz0 := array_index_at o.z 0#usize (by scalar_tac)
  simp only [v0] at iz0
  have iz1 := array_index_at o.z 1#usize (by scalar_tac)
  simp only [v1] at iz1
  have iz2 := array_index_at o.z 2#usize (by scalar_tac)
  simp only [v2] at iz2
  have iz3 := array_index_at o.z 3#usize (by scalar_tac)
  simp only [v3] at iz3
  have iz4 := array_index_at o.z 4#usize (by scalar_tac)
  simp only [v4] at iz4
  have iz5 := array_index_at o.z 5#usize (by scalar_tac)
  simp only [v5] at iz5
  have iz6 := array_index_at o.z 6#usize (by scalar_tac)
  simp only [v6] at iz6
  have iz7 := array_index_at o.z 7#usize (by scalar_tac)
  simp only [v7] at iz7
  have iz8 := array_index_at o.z 8#usize (by scalar_tac)
  simp only [v8] at iz8
  have iu0 := array_index_at o.succ_z 0#usize (by scalar_tac)
  simp only [v0] at iu0
  have iu1 := array_index_at o.succ_z 1#usize (by scalar_tac)
  simp only [v1] at iu1
  have iu2 := array_index_at o.succ_z 2#usize (by scalar_tac)
  simp only [v2] at iu2
  have iu3 := array_index_at o.succ_z 3#usize (by scalar_tac)
  simp only [v3] at iu3
  have iu4 := array_index_at o.succ_z 4#usize (by scalar_tac)
  simp only [v4] at iu4
  have iu5 := array_index_at o.succ_z 5#usize (by scalar_tac)
  simp only [v5] at iu5
  have iu6 := array_index_at o.succ_z 6#usize (by scalar_tac)
  simp only [v6] at iu6
  have iu7 := array_index_at o.succ_z 7#usize (by scalar_tac)
  simp only [v7] at iu7
  have iu8 := array_index_at o.succ_z 8#usize (by scalar_tac)
  simp only [v8] at iu8
  have iu9 := array_index_at o.succ_z 9#usize (by scalar_tac)
  simp only [v9] at iu9
  have iu10 := array_index_at o.succ_z 10#usize (by scalar_tac)
  simp only [v10] at iu10
  have iu11 := array_index_at o.succ_z 11#usize (by scalar_tac)
  simp only [v11] at iu11
  have iu12 := array_index_at o.succ_z 12#usize (by scalar_tac)
  simp only [v12] at iu12
  have iu13 := array_index_at o.succ_z 13#usize (by scalar_tac)
  simp only [v13] at iu13
  have iu14 := array_index_at o.succ_z 14#usize (by scalar_tac)
  simp only [v14] at iu14
  have iu15 := array_index_at o.succ_z 15#usize (by scalar_tac)
  simp only [v15] at iu15
  obtain ⟨selected,hsop,cs,es⟩ := qm31_mul_refines selector (arrayAt o.z ⟨0,by scalar_tac⟩) hs (hz _)
  obtain ⟨empty,heop,ce,ee⟩ := qm31_sub_refines selector selected hs cs
  obtain ⟨left,hl,cl⟩ := prepared_new_invariant empty ce
  obtain ⟨right,hr,cr⟩ := prepared_new_invariant selected cs
  obtain ⟨bm1,hbm1,cbm1,ebm1⟩ := qm31_sub_refines (arrayAt o.z ⟨0,by scalar_tac⟩) aspis_core.field.QM31.ONE (hz _) qm31_one_canon
  obtain ⟨bitres,h0,c0,e0⟩ := qm31_mul_refines selected bm1 cs cbm1
  let a0 : Array aspis_core.field.QM31 (Usize.ofNat 17 (by scalar_tac)) := Array.repeat (Usize.ofNat 17 (by scalar_tac)) aspis_core.field.QM31.ZERO
  have ca0 : ∀ j, CanonQM31 (arrayAt a0 j) := by
    intro j
    simpa only [a0,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using qm31_zero_canon
  obtain ⟨a1,ha1,ea1⟩ := state_array_update a0 0#usize bitres (by scalar_tac)
  have ca1 : ∀ j, CanonQM31 (arrayAt a1 j) := by
    intro j; rw [ea1]; split_ifs; exact c0; exact ca0 j
  obtain ⟨dl0,hdl0,cdl0,edl0⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨0,by scalar_tac⟩) (arrayAt o.z ⟨1,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l0,hl0,cl0,el0⟩ := prepared_mul_invariant_refines left empty dl0 cl cdl0
  obtain ⟨a2,ha2,ea2⟩ := state_array_update a1 1#usize l0 (by scalar_tac)
  have ca2 : ∀ j, CanonQM31 (arrayAt a2 j) := by
    intro j; rw [ea2]; split_ifs; exact cl0; exact ca1 j
  obtain ⟨dr0,hdr0,cdr0,edr0⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨8,by scalar_tac⟩) (arrayAt o.z ⟨1,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r0,hr0,cr0,er0⟩ := prepared_mul_invariant_refines right selected dr0 cr cdr0
  obtain ⟨a3,ha3,ea3⟩ := state_array_update a2 9#usize r0 (by scalar_tac)
  have ca3 : ∀ j, CanonQM31 (arrayAt a3 j) := by
    intro j; rw [ea3]; split_ifs; exact cr0; exact ca2 j
  obtain ⟨dl1,hdl1,cdl1,edl1⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨1,by scalar_tac⟩) (arrayAt o.z ⟨2,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l1,hl1,cl1,el1⟩ := prepared_mul_invariant_refines left empty dl1 cl cdl1
  obtain ⟨a4,ha4,ea4⟩ := state_array_update a3 2#usize l1 (by scalar_tac)
  have ca4 : ∀ j, CanonQM31 (arrayAt a4 j) := by
    intro j; rw [ea4]; split_ifs; exact cl1; exact ca3 j
  obtain ⟨dr1,hdr1,cdr1,edr1⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨9,by scalar_tac⟩) (arrayAt o.z ⟨2,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r1,hr1,cr1,er1⟩ := prepared_mul_invariant_refines right selected dr1 cr cdr1
  obtain ⟨a5,ha5,ea5⟩ := state_array_update a4 10#usize r1 (by scalar_tac)
  have ca5 : ∀ j, CanonQM31 (arrayAt a5 j) := by
    intro j; rw [ea5]; split_ifs; exact cr1; exact ca4 j
  obtain ⟨dl2,hdl2,cdl2,edl2⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨2,by scalar_tac⟩) (arrayAt o.z ⟨3,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l2,hl2,cl2,el2⟩ := prepared_mul_invariant_refines left empty dl2 cl cdl2
  obtain ⟨a6,ha6,ea6⟩ := state_array_update a5 3#usize l2 (by scalar_tac)
  have ca6 : ∀ j, CanonQM31 (arrayAt a6 j) := by
    intro j; rw [ea6]; split_ifs; exact cl2; exact ca5 j
  obtain ⟨dr2,hdr2,cdr2,edr2⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨10,by scalar_tac⟩) (arrayAt o.z ⟨3,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r2,hr2,cr2,er2⟩ := prepared_mul_invariant_refines right selected dr2 cr cdr2
  obtain ⟨a7,ha7,ea7⟩ := state_array_update a6 11#usize r2 (by scalar_tac)
  have ca7 : ∀ j, CanonQM31 (arrayAt a7 j) := by
    intro j; rw [ea7]; split_ifs; exact cr2; exact ca6 j
  obtain ⟨dl3,hdl3,cdl3,edl3⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨3,by scalar_tac⟩) (arrayAt o.z ⟨4,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l3,hl3,cl3,el3⟩ := prepared_mul_invariant_refines left empty dl3 cl cdl3
  obtain ⟨a8,ha8,ea8⟩ := state_array_update a7 4#usize l3 (by scalar_tac)
  have ca8 : ∀ j, CanonQM31 (arrayAt a8 j) := by
    intro j; rw [ea8]; split_ifs; exact cl3; exact ca7 j
  obtain ⟨dr3,hdr3,cdr3,edr3⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨11,by scalar_tac⟩) (arrayAt o.z ⟨4,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r3,hr3,cr3,er3⟩ := prepared_mul_invariant_refines right selected dr3 cr cdr3
  obtain ⟨a9,ha9,ea9⟩ := state_array_update a8 12#usize r3 (by scalar_tac)
  have ca9 : ∀ j, CanonQM31 (arrayAt a9 j) := by
    intro j; rw [ea9]; split_ifs; exact cr3; exact ca8 j
  obtain ⟨dl4,hdl4,cdl4,edl4⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨4,by scalar_tac⟩) (arrayAt o.z ⟨5,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l4,hl4,cl4,el4⟩ := prepared_mul_invariant_refines left empty dl4 cl cdl4
  obtain ⟨a10,ha10,ea10⟩ := state_array_update a9 5#usize l4 (by scalar_tac)
  have ca10 : ∀ j, CanonQM31 (arrayAt a10 j) := by
    intro j; rw [ea10]; split_ifs; exact cl4; exact ca9 j
  obtain ⟨dr4,hdr4,cdr4,edr4⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨12,by scalar_tac⟩) (arrayAt o.z ⟨5,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r4,hr4,cr4,er4⟩ := prepared_mul_invariant_refines right selected dr4 cr cdr4
  obtain ⟨a11,ha11,ea11⟩ := state_array_update a10 13#usize r4 (by scalar_tac)
  have ca11 : ∀ j, CanonQM31 (arrayAt a11 j) := by
    intro j; rw [ea11]; split_ifs; exact cr4; exact ca10 j
  obtain ⟨dl5,hdl5,cdl5,edl5⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨5,by scalar_tac⟩) (arrayAt o.z ⟨6,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l5,hl5,cl5,el5⟩ := prepared_mul_invariant_refines left empty dl5 cl cdl5
  obtain ⟨a12,ha12,ea12⟩ := state_array_update a11 6#usize l5 (by scalar_tac)
  have ca12 : ∀ j, CanonQM31 (arrayAt a12 j) := by
    intro j; rw [ea12]; split_ifs; exact cl5; exact ca11 j
  obtain ⟨dr5,hdr5,cdr5,edr5⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨13,by scalar_tac⟩) (arrayAt o.z ⟨6,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r5,hr5,cr5,er5⟩ := prepared_mul_invariant_refines right selected dr5 cr cdr5
  obtain ⟨a13,ha13,ea13⟩ := state_array_update a12 14#usize r5 (by scalar_tac)
  have ca13 : ∀ j, CanonQM31 (arrayAt a13 j) := by
    intro j; rw [ea13]; split_ifs; exact cr5; exact ca12 j
  obtain ⟨dl6,hdl6,cdl6,edl6⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨6,by scalar_tac⟩) (arrayAt o.z ⟨7,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l6,hl6,cl6,el6⟩ := prepared_mul_invariant_refines left empty dl6 cl cdl6
  obtain ⟨a14,ha14,ea14⟩ := state_array_update a13 7#usize l6 (by scalar_tac)
  have ca14 : ∀ j, CanonQM31 (arrayAt a14 j) := by
    intro j; rw [ea14]; split_ifs; exact cl6; exact ca13 j
  obtain ⟨dr6,hdr6,cdr6,edr6⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨14,by scalar_tac⟩) (arrayAt o.z ⟨7,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r6,hr6,cr6,er6⟩ := prepared_mul_invariant_refines right selected dr6 cr cdr6
  obtain ⟨a15,ha15,ea15⟩ := state_array_update a14 15#usize r6 (by scalar_tac)
  have ca15 : ∀ j, CanonQM31 (arrayAt a15 j) := by
    intro j; rw [ea15]; split_ifs; exact cr6; exact ca14 j
  obtain ⟨dl7,hdl7,cdl7,edl7⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨7,by scalar_tac⟩) (arrayAt o.z ⟨8,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨l7,hl7,cl7,el7⟩ := prepared_mul_invariant_refines left empty dl7 cl cdl7
  obtain ⟨a16,ha16,ea16⟩ := state_array_update a15 8#usize l7 (by scalar_tac)
  have ca16 : ∀ j, CanonQM31 (arrayAt a16 j) := by
    intro j; rw [ea16]; split_ifs; exact cl7; exact ca15 j
  obtain ⟨dr7,hdr7,cdr7,edr7⟩ := qm31_sub_refines (arrayAt o.succ_z ⟨15,by scalar_tac⟩) (arrayAt o.z ⟨8,by scalar_tac⟩) (hu _) (hz _)
  obtain ⟨r7,hr7,cr7,er7⟩ := prepared_mul_invariant_refines right selected dr7 cr cdr7
  obtain ⟨a17,ha17,ea17⟩ := state_array_update a16 16#usize r7 (by scalar_tac)
  have ca17 : ∀ j, CanonQM31 (arrayAt a17 j) := by
    intro j; rw [ea17]; split_ifs; exact cr7; exact ca16 j
  refine ⟨a17,?_,?_,?_⟩
  · simp only [path_lanes_factored,aspis_statement.poseidon2.RATE,
      w1,w2,w3,w4,w5,w6,w7,
      iz0,iz1,iz2,iz3,iz4,iz5,iz6,iz7,iz8,
      iu0,iu1,iu2,iu3,iu4,iu5,iu6,iu7,iu8,iu9,iu10,iu11,iu12,iu13,iu14,iu15,
      a0,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,hsop,heop,hl,hr,hbm1,h0,hdl0,hl0,hdr0,hr0,hdl1,hl1,hdr1,hr1,hdl2,hl2,hdr2,hr2,hdl3,hl3,hdr3,hr3,hdl4,hl4,hdr4,hr4,hdl5,hl5,hdr5,hr5,hdl6,hl6,hdr6,hr6,hdl7,hl7,hdr7,hr7,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10,ha11,ha12,ha13,ha14,ha15,ha16,ha17,lift,bind_ok]
  · exact ca17
  · simp only [R0P.pathLanes,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,List.append_nil]
    simp only [ea17,ea16,ea15,ea14,ea13,ea12,ea11,ea10,ea9,ea8,ea7,ea6,ea5,ea4,ea3,ea2,ea1,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,↓reduceIte,ite_true,ite_false]
    simp only [Fin.val_zero,Fin.val_succ,Nat.reduceEqDiff,↓reduceIte]
    simp only [e0,el0,edl0,er0,edr0,el1,edl1,er1,edr1,el2,edl2,er2,edr2,el3,edl3,er3,edr3,el4,edl4,er4,edr4,el5,edl5,er5,edr5,el6,edl6,er6,edr6,el7,edl7,er7,edr7,es,ee,ebm1,absQM31_one]
    simp only [List.cons.injEq,and_true,true_and]
    simp only [Fin.castAdd,Fin.addNat,Fin.natAdd,Fin.castLE,Nat.reduceAdd]
    simp only [Fin.val_zero,Fin.val_succ,Nat.reduceAdd,Fin.zero_eta]
    and_intros <;> first | exact True.intro | rfl | ring

#print axioms path_factored_refines
end AspisRefine.Semantic
