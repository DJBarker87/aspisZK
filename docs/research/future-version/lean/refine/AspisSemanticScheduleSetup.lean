import AspisSemanticScheduleInitialMap
import AspisSemanticScheduleVariant
import AspisSemanticHighRanges
import AspisSemanticBaseMultiply
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Complete source initial/absorption setup on arbitrary canonical tensor
selectors. This is a local source-helper formula; selector construction and
its identification with the model's marginal selectors are separate. -/
theorem initial_absorption_refines (contract : AspisContracts.TrustedStd.rangeClone)
    (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) :
    let high := fun j : Fin (64#usize).val => absQM31 (arrayAt s.high j)
    let low := fun j : Fin (16#usize).val => absQM31 (arrayAt s.low j)
    let nodes := highSum s 4 21+highSum s 33 24
    let (transfer,fixed,eight,two) := R0P.scheduleVariantSelectors (absVariant pub.variant)
      (high ⟨27,by scalar_tac⟩) (high ⟨28,by scalar_tac⟩) (high ⟨29,by scalar_tac⟩)
    let full := low ⟨0,by scalar_tac⟩*((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+transfer+fixed)
    let rate := low ⟨0,by scalar_tac⟩*nodes
    let note := (high ⟨1,by scalar_tac⟩+high ⟨30,by scalar_tac⟩)+transfer
    let domain := (high ⟨0,by scalar_tac⟩*1095958529+note*1095958531)+high ⟨25,by scalar_tac⟩*1095958530
    let length := (high ⟨0,by scalar_tac⟩*8+note*18)+high ⟨25,by scalar_tac⟩*16
    let initial := fun j : Fin (16#usize).val =>
      (if j.val<8 then full+rate else full)*absQM31 (arrayAt o.z j)
    ∃ a b, semantic_initial_and_absorption pub o s = .ok (a,b) ∧
      (∀ j, CanonQM31 (arrayAt a j)) ∧ (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt a j)=if j.val=9 then initial j-low ⟨0,by scalar_tac⟩*length
        else if j.val=8 then initial j-low ⟨0,by scalar_tac⟩*domain else initial j) ∧
      (∀ j, absQM31 (arrayAt b j)=R0P.scheduleAbsorptionLiteral (low ⟨12,by scalar_tac⟩) fixed
        ((high ⟨3,by scalar_tac⟩+high ⟨32,by scalar_tac⟩)+two)
        (((((((high ⟨0,by scalar_tac⟩+high ⟨1,by scalar_tac⟩)+high ⟨2,by scalar_tac⟩)+high ⟨25,by scalar_tac⟩)+high ⟨26,by scalar_tac⟩)+high ⟨30,by scalar_tac⟩)+high ⟨31,by scalar_tac⟩)+eight)
        nodes (fun k => absQM31 (arrayAt o.z k)) j) := by
  dsimp only
  have hw : 96 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 96 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨nodes,hnodes,cnodes,enodes⟩ := sum_high_pair_refines contract s 4#usize 25#usize 33#usize 57#usize (by scalar_tac) (by scalar_tac) ch
  simp only [show (4#usize).val=4 from by scalar_tac,show (25#usize).val=25 from by scalar_tac,show (33#usize).val=33 from by scalar_tac,show (57#usize).val=57 from by scalar_tac,Nat.reduceSub] at enodes
  let q := arrayAt s.high ⟨0,by scalar_tac⟩
  have hq := array_index_at s.high 0#usize (by scalar_tac)
  simp only [show (0#usize).val=0 from by scalar_tac] at hq
  let q1 := arrayAt s.high ⟨1,by scalar_tac⟩
  have hq1 := array_index_at s.high 1#usize (by scalar_tac)
  simp only [show (1#usize).val=1 from by scalar_tac] at hq1
  obtain ⟨q2,hq2,cq2,eq2⟩ := qm31_add_refines q q1 (ch _) (ch _)
  let q3 := arrayAt s.high ⟨25,by scalar_tac⟩
  have hq3 := array_index_at s.high 25#usize (by scalar_tac)
  simp only [show (25#usize).val=25 from by scalar_tac] at hq3
  obtain ⟨q4,hq4,cq4,eq4⟩ := qm31_add_refines q2 q3 cq2 (ch _)
  let q5 := arrayAt s.high ⟨30,by scalar_tac⟩
  have hq5 := array_index_at s.high 30#usize (by scalar_tac)
  simp only [show (30#usize).val=30 from by scalar_tac] at hq5
  obtain ⟨first_common,hfirst_common,cfirst_common,efirst_common⟩ := qm31_add_refines q4 q5 cq4 (ch _)
  let q6 := arrayAt s.high ⟨27,by scalar_tac⟩
  have hq6 := array_index_at s.high 27#usize (by scalar_tac)
  simp only [show (27#usize).val=27 from by scalar_tac] at hq6
  let q7 := arrayAt s.high ⟨28,by scalar_tac⟩
  have hq7 := array_index_at s.high 28#usize (by scalar_tac)
  simp only [show (28#usize).val=28 from by scalar_tac] at hq7
  let q8 := arrayAt s.high ⟨29,by scalar_tac⟩
  have hq8 := array_index_at s.high 29#usize (by scalar_tac)
  simp only [show (29#usize).val=29 from by scalar_tac] at hq8
  obtain ⟨transfer_first,fixed,private_chunk_eight,private_chunk_two,hvariant,ct,cf,ce,ctwo,evariant⟩ := initial_variant_selectors_refines pub.variant q6 q7 q8 (ch _) (ch _) (ch _)
  let q9 := arrayAt s.low ⟨0,by scalar_tac⟩
  have hq9 := array_index_at s.low 0#usize (by scalar_tac)
  simp only [show (0#usize).val=0 from by scalar_tac] at hq9
  obtain ⟨q10,hq10,cq10,eq10⟩ := qm31_add_refines first_common transfer_first cfirst_common ct
  obtain ⟨q11,hq11,cq11,eq11⟩ := qm31_add_refines q10 fixed cq10 cf
  obtain ⟨full_initial_selector,hfull_initial_selector,cfull_initial_selector,efull_initial_selector⟩ := qm31_mul_refines q9 q11 (cl _) cq11
  obtain ⟨rate_initial_selector,hrate_initial_selector,crate_initial_selector,erate_initial_selector⟩ := qm31_mul_refines q9 nodes (cl _) cnodes
  obtain ⟨full,hfull,cfull⟩ := prepared_new_invariant full_initial_selector cfull_initial_selector
  obtain ⟨q12,hq12,cq12,eq12⟩ := qm31_add_refines full_initial_selector rate_initial_selector cfull_initial_selector crate_initial_selector
  obtain ⟨full_or_rate,hfull_or_rate,cfull_or_rate⟩ := prepared_new_invariant q12 cq12
  obtain ⟨initial,hinitial,cinitial,einitial⟩ := initial_map_refines o full_or_rate full q12 full_initial_selector cfull_or_rate cfull cz
  obtain ⟨q13,hq13,cq13,eq13⟩ := qm31_add_refines q1 q5 (ch _) (ch _)
  obtain ⟨note_first,hnote_first,cnote_first,enote_first⟩ := qm31_add_refines q13 transfer_first cq13 ct
  obtain ⟨q14,hq14,cq14,eq14⟩ := mul_base_word_refines q aspis_statement.spend.DOMAIN_OWNER_KEY (ch _) (by unfold CanonM31 P; simp only [aspis_statement.spend.DOMAIN_OWNER_KEY]; scalar_tac)
  simp only [aspis_statement.spend.DOMAIN_OWNER_KEY,show (1095958529#u32).val=1095958529 from by scalar_tac] at eq14
  obtain ⟨q15,hq15,cq15,eq15⟩ := mul_base_word_refines note_first aspis_statement.spend.DOMAIN_NOTE cnote_first (by unfold CanonM31 P; simp only [aspis_statement.spend.DOMAIN_NOTE]; scalar_tac)
  simp only [aspis_statement.spend.DOMAIN_NOTE,show (1095958531#u32).val=1095958531 from by scalar_tac] at eq15
  obtain ⟨q16,hq16,cq16,eq16⟩ := qm31_add_refines q14 q15 cq14 cq15
  obtain ⟨q17,hq17,cq17,eq17⟩ := mul_base_word_refines q3 aspis_statement.spend.DOMAIN_NULLIFIER (ch _) (by unfold CanonM31 P; simp only [aspis_statement.spend.DOMAIN_NULLIFIER]; scalar_tac)
  simp only [aspis_statement.spend.DOMAIN_NULLIFIER,show (1095958530#u32).val=1095958530 from by scalar_tac] at eq17
  obtain ⟨domain,hdomain,cdomain,edomain⟩ := qm31_add_refines q16 q17 cq16 cq17
  obtain ⟨q18,hq18,cq18,eq18⟩ := mul_base_word_refines q 8#u32 (ch _) (by unfold CanonM31 P; scalar_tac)
  simp only [show (8#u32).val=8 from by scalar_tac] at eq18
  obtain ⟨q19,hq19,cq19,eq19⟩ := mul_base_word_refines note_first 18#u32 cnote_first (by unfold CanonM31 P; scalar_tac)
  simp only [show (18#u32).val=18 from by scalar_tac] at eq19
  obtain ⟨q20,hq20,cq20,eq20⟩ := qm31_add_refines q18 q19 cq18 cq19
  obtain ⟨q21,hq21,cq21,eq21⟩ := mul_base_word_refines q3 16#u32 (ch _) (by unfold CanonM31 P; scalar_tac)
  simp only [show (16#u32).val=16 from by scalar_tac] at eq21
  obtain ⟨length,hlength,clength,elength⟩ := qm31_add_refines q20 q21 cq20 cq21
  let q22 := arrayAt initial ⟨8,by scalar_tac⟩
  have hq22 := array_index_at initial 8#usize (by scalar_tac)
  simp only [show (8#usize).val=8 from by scalar_tac] at hq22
  obtain ⟨q23,hq23,cq23,eq23⟩ := qm31_mul_refines q9 domain (cl _) cdomain
  obtain ⟨q24,hq24,cq24,eq24⟩ := qm31_sub_refines q22 q23 (cinitial _) cq23
  obtain ⟨initial1,hinitial1,einitial1⟩ := state_array_update initial 8#usize q24 (by scalar_tac)
  have cinitial1 : ∀ j, CanonQM31 (arrayAt initial1 j) := by
    intro j; rw [einitial1]; split_ifs; exact cq24; exact cinitial j
  let q25 := arrayAt initial1 ⟨9,by scalar_tac⟩
  have hq25 := array_index_at initial1 9#usize (by scalar_tac)
  simp only [show (9#usize).val=9 from by scalar_tac] at hq25
  obtain ⟨q26,hq26,cq26,eq26⟩ := qm31_mul_refines q9 length (cl _) clength
  obtain ⟨q27,hq27,cq27,eq27⟩ := qm31_sub_refines q25 q26 (cinitial1 _) cq26
  obtain ⟨initial2,hinitial2,einitial2⟩ := state_array_update initial1 9#usize q27 (by scalar_tac)
  have cinitial2 : ∀ j, CanonQM31 (arrayAt initial2 j) := by
    intro j; rw [einitial2]; split_ifs; exact cq27; exact cinitial1 j
  obtain ⟨q28,hq28,cq28,eq28⟩ := qm31_add_refines q q1 (ch _) (ch _)
  let q29 := arrayAt s.high ⟨2,by scalar_tac⟩
  have hq29 := array_index_at s.high 2#usize (by scalar_tac)
  simp only [show (2#usize).val=2 from by scalar_tac] at hq29
  obtain ⟨q30,hq30,cq30,eq30⟩ := qm31_add_refines q28 q29 cq28 (ch _)
  obtain ⟨q31,hq31,cq31,eq31⟩ := qm31_add_refines q30 q3 cq30 (ch _)
  let q32 := arrayAt s.high ⟨26,by scalar_tac⟩
  have hq32 := array_index_at s.high 26#usize (by scalar_tac)
  simp only [show (26#usize).val=26 from by scalar_tac] at hq32
  obtain ⟨q33,hq33,cq33,eq33⟩ := qm31_add_refines q31 q32 cq31 (ch _)
  obtain ⟨q34,hq34,cq34,eq34⟩ := qm31_add_refines q33 q5 cq33 (ch _)
  let q35 := arrayAt s.high ⟨31,by scalar_tac⟩
  have hq35 := array_index_at s.high 31#usize (by scalar_tac)
  simp only [show (31#usize).val=31 from by scalar_tac] at hq35
  obtain ⟨chunk_eight,hchunk_eight,cchunk_eight,echunk_eight⟩ := qm31_add_refines q34 q35 cq34 (ch _)
  let q36 := arrayAt s.high ⟨3,by scalar_tac⟩
  have hq36 := array_index_at s.high 3#usize (by scalar_tac)
  simp only [show (3#usize).val=3 from by scalar_tac] at hq36
  let q37 := arrayAt s.high ⟨32,by scalar_tac⟩
  have hq37 := array_index_at s.high 32#usize (by scalar_tac)
  simp only [show (32#usize).val=32 from by scalar_tac] at hq37
  obtain ⟨chunk_two,hchunk_two,cchunk_two,echunk_two⟩ := qm31_add_refines q36 q37 (ch _) (ch _)
  obtain ⟨chunk_eight1,hchunk_eight1,cchunk_eight1,echunk_eight1⟩ := qm31_add_refines chunk_eight private_chunk_eight cchunk_eight ce
  obtain ⟨chunk_two1,hchunk_two1,cchunk_two1,echunk_two1⟩ := qm31_add_refines chunk_two private_chunk_two cchunk_two ctwo
  let q38 := arrayAt s.low ⟨12,by scalar_tac⟩
  have hq38 := array_index_at s.low 12#usize (by scalar_tac)
  simp only [show (12#usize).val=12 from by scalar_tac] at hq38
  obtain ⟨absorption,habsorption,cabsorption,eabsorption⟩ := absorption_factored_refines q38 fixed chunk_two1 chunk_eight1 nodes o.z (cl _) cf cchunk_two1 cchunk_eight1 cnodes cz
  have duplicate : q28=q2 := by simpa only [Result.ok.injEq] using hq28.symm.trans hq2
  subst q28
  dsimp only [q,q1,q3,q5,q6,q7,q8,q9,q22,q25,q29,q32,q35,q36,q37,q38] at *
  refine ⟨initial2,absorption,?_,cinitial2,cabsorption,?_,?_⟩
  · have offset : Usize.wrapping_add 8#usize 1#usize=9#usize := by
      apply UScalar.eq_of_val_eq
      rw [Usize.wrapping_add_val_eq]
      simp only [show (8#usize).val=8 from by scalar_tac,show (1#usize).val=1 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [semantic_initial_and_absorption,aspis_statement.poseidon2.RATE,offset,uncurry,lift,hnodes,hq,hq1,hq2,hq3,hq4,hq5,hfirst_common,hq6,hq7,hq8,hvariant,hq9,hq10,hq11,hfull_initial_selector,hrate_initial_selector,hfull,hq12,hfull_or_rate,hinitial,hq13,hnote_first,hq14,hq15,hq16,hq17,hdomain,hq18,hq19,hq20,hq21,hlength,hq22,hq23,hq24,hinitial1,hq25,hq26,hq27,hinitial2,hq28,hq29,hq30,hq31,hq32,hq33,hq34,hq35,hchunk_eight,hq36,hq37,hchunk_two,hchunk_eight1,hchunk_two1,hq38,habsorption,q,q1,q3,q5,q6,q7,q8,q9,q22,q25,q29,q32,q35,q36,q37,q38,bind_ok]
  · intro j
    simp only [einitial2,einitial1,apply_ite absQM31,show (8#usize).val=8 from by scalar_tac,show (9#usize).val=9 from by scalar_tac]
    simp only [einitial1,apply_ite absQM31,Fin.val_mk,Nat.reduceLT,Nat.reduceEqDiff,show (8#usize).val=8 from by scalar_tac,echunk_two1,echunk_eight1,echunk_two,echunk_eight,eq34,eq33,eq31,eq30,eq27,eq26,eq24,eq23,elength,eq21,eq20,eq19,eq18,edomain,eq17,eq16,eq15,eq14,enote_first,eq13,eq12,erate_initial_selector,efull_initial_selector,eq11,eq10,efirst_common,eq4,eq2,enodes,einitial,q,q1,q3,q5,q6,q7,q8,q9,q22,q25,q29,q32,q35,q36,q37,q38]
    rw [← evariant]
    simp only [einitial1,einitial,show (8#usize).val=8 from by scalar_tac,
      show (9#usize).val=9 from by scalar_tac,Nat.reduceLT,Nat.reduceEqDiff,Nat.cast_ofNat]
    split_ifs <;> first | contradiction | omega | rfl |
      (congr 2 <;> first | rfl |
        (apply congrArg absQM31; apply congrArg (arrayAt o.z); apply Fin.ext; scalar_tac))
  · intro j
    rw [eabsorption]
    simp only [einitial1,apply_ite absQM31,Fin.val_mk,Nat.reduceLT,Nat.reduceEqDiff,show (8#usize).val=8 from by scalar_tac,echunk_two1,echunk_eight1,echunk_two,echunk_eight,eq34,eq33,eq31,eq30,eq27,eq26,eq24,eq23,elength,eq21,eq20,eq19,eq18,edomain,eq17,eq16,eq15,eq14,enote_first,eq13,eq12,erate_initial_selector,efull_initial_selector,eq11,eq10,efirst_common,eq4,eq2,enodes,einitial,q,q1,q3,q5,q6,q7,q8,q9,q22,q25,q29,q32,q35,q36,q37,q38]
    rw [← evariant]

#print axioms initial_absorption_refines
end AspisRefine.Semantic
