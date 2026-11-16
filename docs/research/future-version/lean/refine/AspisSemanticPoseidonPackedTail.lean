import AspisSemanticPoseidonPackedCheck
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Literal arithmetic tail of the emitted raw local packing, with static reads. -/
def statePackedTail (a : Array (Array U64 4#usize) 4#usize) : Array U64 4#usize :=
  let p := 15032385529#u64
  let i := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i1 := U64.wrapping_mul 5#u64 p
  let i2 := U64.wrapping_add i i1
  let i3 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i4 := U64.wrapping_sub i2 i3
  let i5 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i6 := U64.wrapping_mul 2#u64 i5
  let i7 := U64.wrapping_add i4 i6
  let i8 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i9 := U64.wrapping_sub i7 i8
  let i10 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i11 := U64.wrapping_sub i9 i10
  let i12 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i13 := U64.wrapping_mul 2#u64 i12
  let i14 := U64.wrapping_sub i11 i13
  let i15 := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i16 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i17 := U64.wrapping_add i15 i16
  let i18 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i19 := U64.wrapping_add i17 i18
  let i20 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i21 := U64.wrapping_mul 2#u64 i20
  let i22 := U64.wrapping_add i19 i21
  let i23 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i24 := U64.wrapping_mul 2#u64 i23
  let i25 := U64.wrapping_add i22 i24
  let i26 := U64.wrapping_add i25 p
  let i27 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i28 := U64.wrapping_sub i26 i27
  let i29 := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i30 := U64.wrapping_mul 2#u64 p
  let i31 := U64.wrapping_add i29 i30
  let i32 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i33 := U64.wrapping_sub i31 i32
  let i34 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i35 := U64.wrapping_add i33 i34
  let i36 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i37 := U64.wrapping_sub i35 i36
  let i38 := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i39 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i40 := U64.wrapping_add i38 i39
  let i41 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i42 := U64.wrapping_add i40 i41
  let i43 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i44 := U64.wrapping_add i42 i43
  Array.make 4#usize [i14,i28,i37,i44]

/-- All wrapping sites in the packed tail are exact under the matrix bound. -/
theorem state_packed_tail (a : Array (Array U64 4#usize) 4#usize)
    (hs : ∀ o j, (arrayAt (arrayAt a o) j).val < 15032385529) :
    (∀ j, (arrayAt (statePackedTail a) j).val < 2^62) ∧
      stateTower (fun j => ((arrayAt (statePackedTail a) j).val : M31Exact)) =
        stateTower (fun j => ((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) j).val : M31Exact)) +
        (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) *
          stateTower (fun j => ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) j).val : M31Exact)) +
        AspisWideTower.wideU *
          stateTower (fun j => ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) j).val : M31Exact)) +
        ((⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*AspisWideTower.wideU) *
          stateTower (fun j => ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) j).val : M31Exact)) := by
  let p := 15032385529#u64
  let i := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i1 := U64.wrapping_mul 5#u64 p
  let i2 := U64.wrapping_add i i1
  let i3 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i4 := U64.wrapping_sub i2 i3
  let i5 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i6 := U64.wrapping_mul 2#u64 i5
  let i7 := U64.wrapping_add i4 i6
  let i8 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i9 := U64.wrapping_sub i7 i8
  let i10 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i11 := U64.wrapping_sub i9 i10
  let i12 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i13 := U64.wrapping_mul 2#u64 i12
  let i14 := U64.wrapping_sub i11 i13
  let i15 := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i16 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i17 := U64.wrapping_add i15 i16
  let i18 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i19 := U64.wrapping_add i17 i18
  let i20 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i21 := U64.wrapping_mul 2#u64 i20
  let i22 := U64.wrapping_add i19 i21
  let i23 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i24 := U64.wrapping_mul 2#u64 i23
  let i25 := U64.wrapping_add i22 i24
  let i26 := U64.wrapping_add i25 p
  let i27 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i28 := U64.wrapping_sub i26 i27
  let i29 := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i30 := U64.wrapping_mul 2#u64 p
  let i31 := U64.wrapping_add i29 i30
  let i32 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i33 := U64.wrapping_sub i31 i32
  let i34 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i35 := U64.wrapping_add i33 i34
  let i36 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i37 := U64.wrapping_sub i35 i36
  let i38 := arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨3,by scalar_tac⟩
  let i39 := arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨2,by scalar_tac⟩
  let i40 := U64.wrapping_add i38 i39
  let i41 := arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨1,by scalar_tac⟩
  let i42 := U64.wrapping_add i40 i41
  let i43 := arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨0,by scalar_tac⟩
  let i44 := U64.wrapping_add i42 i43
  have v_p : p.val = 15032385529 := by rfl
  have e_p : (p.val : M31Exact) = 0 := by
    rw [v_p,show (15032385529:Nat)=7*2147483647 from rfl,Nat.cast_mul, Nat.cast_ofNat]
    have ep : ((2147483647 : Nat) : M31Exact)=0 := ZMod.natCast_self P
    rw [ep,mul_zero]
  have b_i : i.val < 15032385529 := hs ⟨0,by scalar_tac⟩ ⟨0,by scalar_tac⟩
  have site_i1 : 5*p.val < 18446744073709551616 := by omega
  have v_i1 : i1.val = 5*p.val := by
    exact u64_mul_no_wrap 5#u64 p site_i1
  have e_i1 : (i1.val : M31Exact) = ((5:M31Exact) * 0) := by
    simp only [v_i1,Nat.cast_mul,Nat.cast_ofNat,e_p]
  have site_i2 : i.val+i1.val < 18446744073709551616 := by omega
  have v_i2 : i2.val = i.val+i1.val := u64_add_no_wrap i i1 site_i2
  have e_i2 : (i2.val : M31Exact) = (((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact) + ((5:M31Exact) * 0)) := by
    rw [v_i2,Nat.cast_add,e_i1]
  have b_i3 : i3.val < 15032385529 := hs ⟨1,by scalar_tac⟩ ⟨1,by scalar_tac⟩
  have site_i4 : i3.val ≤ i2.val := by omega
  have v_i4 : i4.val = i2.val-i3.val := u64_sub_no_wrap i2 i3 site_i4
  have e_i4 : (i4.val : M31Exact) = ((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact) + ((5:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i4,Nat.cast_sub site_i4,e_i2]
  have b_i5 : i5.val < 15032385529 := hs ⟨2,by scalar_tac⟩ ⟨2,by scalar_tac⟩
  have site_i6 : 2*i5.val < 18446744073709551616 := by omega
  have v_i6 : i6.val = 2*i5.val := by
    exact u64_mul_no_wrap 2#u64 i5 site_i6
  have e_i6 : (i6.val : M31Exact) = ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) := by
    simp only [v_i6,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  have site_i7 : i4.val+i6.val < 18446744073709551616 := by omega
  have v_i7 : i7.val = i4.val+i6.val := u64_add_no_wrap i4 i6 site_i7
  have e_i7 : (i7.val : M31Exact) = (((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact) + ((5:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact))) := by
    rw [v_i7,Nat.cast_add,e_i4,e_i6]
  have b_i8 : i8.val < 15032385529 := hs ⟨2,by scalar_tac⟩ ⟨3,by scalar_tac⟩
  have site_i9 : i8.val ≤ i7.val := by omega
  have v_i9 : i9.val = i7.val-i8.val := u64_sub_no_wrap i7 i8 site_i9
  have e_i9 : (i9.val : M31Exact) = ((((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact) + ((5:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact))) - ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i9,Nat.cast_sub site_i9,e_i7]
  have b_i10 : i10.val < 15032385529 := hs ⟨3,by scalar_tac⟩ ⟨2,by scalar_tac⟩
  have site_i11 : i10.val ≤ i9.val := by omega
  have v_i11 : i11.val = i9.val-i10.val := u64_sub_no_wrap i9 i10 site_i11
  have e_i11 : (i11.val : M31Exact) = (((((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact) + ((5:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact))) - ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) - ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i11,Nat.cast_sub site_i11,e_i9]
  have b_i12 : i12.val < 15032385529 := hs ⟨3,by scalar_tac⟩ ⟨3,by scalar_tac⟩
  have site_i13 : 2*i12.val < 18446744073709551616 := by omega
  have v_i13 : i13.val = 2*i12.val := by
    exact u64_mul_no_wrap 2#u64 i12 site_i13
  have e_i13 : (i13.val : M31Exact) = ((2:M31Exact) * ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) := by
    simp only [v_i13,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  have site_i14 : i13.val ≤ i11.val := by omega
  have v_i14 : i14.val = i11.val-i13.val := u64_sub_no_wrap i11 i13 site_i14
  have e_i14 : (i14.val : M31Exact) = ((((((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact) + ((5:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact))) - ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) - ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) - ((2:M31Exact) * ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact))) := by
    rw [v_i14,Nat.cast_sub site_i14,e_i11,e_i13]
  have b_i15 : i15.val < 15032385529 := hs ⟨0,by scalar_tac⟩ ⟨1,by scalar_tac⟩
  have b_i16 : i16.val < 15032385529 := hs ⟨1,by scalar_tac⟩ ⟨0,by scalar_tac⟩
  have site_i17 : i15.val+i16.val < 18446744073709551616 := by omega
  have v_i17 : i17.val = i15.val+i16.val := u64_add_no_wrap i15 i16 site_i17
  have e_i17 : (i17.val : M31Exact) = (((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i17,Nat.cast_add]
  have b_i18 : i18.val < 15032385529 := hs ⟨2,by scalar_tac⟩ ⟨2,by scalar_tac⟩
  have site_i19 : i17.val+i18.val < 18446744073709551616 := by omega
  have v_i19 : i19.val = i17.val+i18.val := u64_add_no_wrap i17 i18 site_i19
  have e_i19 : (i19.val : M31Exact) = ((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i19,Nat.cast_add,e_i17]
  have b_i20 : i20.val < 15032385529 := hs ⟨2,by scalar_tac⟩ ⟨3,by scalar_tac⟩
  have site_i21 : 2*i20.val < 18446744073709551616 := by omega
  have v_i21 : i21.val = 2*i20.val := by
    exact u64_mul_no_wrap 2#u64 i20 site_i21
  have e_i21 : (i21.val : M31Exact) = ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) := by
    simp only [v_i21,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  have site_i22 : i19.val+i21.val < 18446744073709551616 := by omega
  have v_i22 : i22.val = i19.val+i21.val := u64_add_no_wrap i19 i21 site_i22
  have e_i22 : (i22.val : M31Exact) = (((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact))) := by
    rw [v_i22,Nat.cast_add,e_i19,e_i21]
  have b_i23 : i23.val < 15032385529 := hs ⟨3,by scalar_tac⟩ ⟨2,by scalar_tac⟩
  have site_i24 : 2*i23.val < 18446744073709551616 := by omega
  have v_i24 : i24.val = 2*i23.val := by
    exact u64_mul_no_wrap 2#u64 i23 site_i24
  have e_i24 : (i24.val : M31Exact) = ((2:M31Exact) * ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) := by
    simp only [v_i24,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  have site_i25 : i22.val+i24.val < 18446744073709551616 := by omega
  have v_i25 : i25.val = i22.val+i24.val := u64_add_no_wrap i22 i24 site_i25
  have e_i25 : (i25.val : M31Exact) = ((((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact))) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact))) := by
    rw [v_i25,Nat.cast_add,e_i22,e_i24]
  have site_i26 : i25.val+p.val < 18446744073709551616 := by omega
  have v_i26 : i26.val = i25.val+p.val := u64_add_no_wrap i25 p site_i26
  have e_i26 : (i26.val : M31Exact) = (((((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact))) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact))) + 0) := by
    rw [v_i26,Nat.cast_add,e_i25,e_p]
  have b_i27 : i27.val < 15032385529 := hs ⟨3,by scalar_tac⟩ ⟨3,by scalar_tac⟩
  have site_i28 : i27.val ≤ i26.val := by omega
  have v_i28 : i28.val = i26.val-i27.val := u64_sub_no_wrap i26 i27 site_i28
  have e_i28 : (i28.val : M31Exact) = ((((((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact))) + ((2:M31Exact) * ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact))) + 0) - ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i28,Nat.cast_sub site_i28,e_i26]
  have b_i29 : i29.val < 15032385529 := hs ⟨0,by scalar_tac⟩ ⟨2,by scalar_tac⟩
  have site_i30 : 2*p.val < 18446744073709551616 := by omega
  have v_i30 : i30.val = 2*p.val := by
    exact u64_mul_no_wrap 2#u64 p site_i30
  have e_i30 : (i30.val : M31Exact) = ((2:M31Exact) * 0) := by
    simp only [v_i30,Nat.cast_mul,Nat.cast_ofNat,e_p]
  have site_i31 : i29.val+i30.val < 18446744073709551616 := by omega
  have v_i31 : i31.val = i29.val+i30.val := u64_add_no_wrap i29 i30 site_i31
  have e_i31 : (i31.val : M31Exact) = (((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact) + ((2:M31Exact) * 0)) := by
    rw [v_i31,Nat.cast_add,e_i30]
  have b_i32 : i32.val < 15032385529 := hs ⟨1,by scalar_tac⟩ ⟨3,by scalar_tac⟩
  have site_i33 : i32.val ≤ i31.val := by omega
  have v_i33 : i33.val = i31.val-i32.val := u64_sub_no_wrap i31 i32 site_i33
  have e_i33 : (i33.val : M31Exact) = ((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact) + ((2:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i33,Nat.cast_sub site_i33,e_i31]
  have b_i34 : i34.val < 15032385529 := hs ⟨2,by scalar_tac⟩ ⟨0,by scalar_tac⟩
  have site_i35 : i33.val+i34.val < 18446744073709551616 := by omega
  have v_i35 : i35.val = i33.val+i34.val := u64_add_no_wrap i33 i34 site_i35
  have e_i35 : (i35.val : M31Exact) = (((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact) + ((2:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i35,Nat.cast_add,e_i33]
  have b_i36 : i36.val < 15032385529 := hs ⟨3,by scalar_tac⟩ ⟨1,by scalar_tac⟩
  have site_i37 : i36.val ≤ i35.val := by omega
  have v_i37 : i37.val = i35.val-i36.val := u64_sub_no_wrap i35 i36 site_i37
  have e_i37 : (i37.val : M31Exact) = ((((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact) + ((2:M31Exact) * 0)) - ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) - ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i37,Nat.cast_sub site_i37,e_i35]
  have b_i38 : i38.val < 15032385529 := hs ⟨0,by scalar_tac⟩ ⟨3,by scalar_tac⟩
  have b_i39 : i39.val < 15032385529 := hs ⟨1,by scalar_tac⟩ ⟨2,by scalar_tac⟩
  have site_i40 : i38.val+i39.val < 18446744073709551616 := by omega
  have v_i40 : i40.val = i38.val+i39.val := u64_add_no_wrap i38 i39 site_i40
  have e_i40 : (i40.val : M31Exact) = (((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i40,Nat.cast_add]
  have b_i41 : i41.val < 15032385529 := hs ⟨2,by scalar_tac⟩ ⟨1,by scalar_tac⟩
  have site_i42 : i40.val+i41.val < 18446744073709551616 := by omega
  have v_i42 : i42.val = i40.val+i41.val := u64_add_no_wrap i40 i41 site_i42
  have e_i42 : (i42.val : M31Exact) = ((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i42,Nat.cast_add,e_i40]
  have b_i43 : i43.val < 15032385529 := hs ⟨3,by scalar_tac⟩ ⟨0,by scalar_tac⟩
  have site_i44 : i42.val+i43.val < 18446744073709551616 := by omega
  have v_i44 : i44.val = i42.val+i43.val := u64_add_no_wrap i42 i43 site_i44
  have e_i44 : (i44.val : M31Exact) = (((((arrayAt (arrayAt a ⟨0,by scalar_tac⟩) ⟨3,by scalar_tac⟩).val : M31Exact) + ((arrayAt (arrayAt a ⟨1,by scalar_tac⟩) ⟨2,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨2,by scalar_tac⟩) ⟨1,by scalar_tac⟩).val : M31Exact)) + ((arrayAt (arrayAt a ⟨3,by scalar_tac⟩) ⟨0,by scalar_tac⟩).val : M31Exact)) := by
    rw [v_i44,Nat.cast_add,e_i42]
  have et : statePackedTail a = Array.make 4#usize [i14,i28,i37,i44] := rfl
  clear_value p i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44
  constructor
  · intro j
    rw [et]
    have hj : j.val<4 := j.isLt
    generalize hjv : j.val=k at *
    interval_cases k <;> simp only [arrayAt,Array.make,hjv,Array.from_val,List.getElem_cons_zero,List.getElem_cons_succ] <;> omega
  · rw [et]
    ext <;> simp only [stateTower,arrayAt,Array.make,Array.from_val,
      e_i14,e_i28,e_i37,e_i44,AspisWideTower.cm31I,AspisWideTower.wideU,qm31R,
      List.getElem_cons_zero,List.getElem_cons_succ,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring

#print axioms state_packed_tail
end AspisRefine.Semantic
