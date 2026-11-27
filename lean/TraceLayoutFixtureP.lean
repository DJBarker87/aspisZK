import TraceLayoutP
import TraceLocalP
/- Pass 36 pivot port of lean/TraceLayoutFixture.lean (sha256 950ccdf6841c2829): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! The full 1024-row public fixture, counted by high/low blocks.
Only seven distinct 16-bit low masks are checked. No cube evaluation. -/
noncomputable section
namespace PTOP.TraceLayoutFixtureP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP TraceLayoutP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem low_count_1749 : Fintype.card {l : Fin 16 // ¬ (1749:ℕ).testBit l.val=true}=9 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun l : Fin 16 => ¬ (1749:ℕ).testBit l.val=true)) =
      {1,3,5,8,11,12,13,14,15} := by
    ext l; fin_cases l <;> decide
  rw [he]
  norm_num

theorem low_count_2048 : Fintype.card {l : Fin 16 // ¬ (2048:ℕ).testBit l.val=true}=15 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun l : Fin 16 => ¬ (2048:ℕ).testBit l.val=true)) =
      {0,1,2,3,4,5,6,7,8,9,10,12,13,14,15} := by
    ext l; fin_cases l <;> decide
  rw [he]
  norm_num

theorem low_count_2049 : Fintype.card {l : Fin 16 // ¬ (2049:ℕ).testBit l.val=true}=14 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun l : Fin 16 => ¬ (2049:ℕ).testBit l.val=true)) =
      {1,2,3,4,5,6,7,8,9,10,12,13,14,15} := by
    ext l; fin_cases l <;> decide
  rw [he]
  norm_num

theorem low_count_4097 : Fintype.card {l : Fin 16 // ¬ (4097:ℕ).testBit l.val=true}=14 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun l : Fin 16 => ¬ (4097:ℕ).testBit l.val=true)) =
      {1,2,3,4,5,6,7,8,9,10,11,13,14,15} := by
    ext l; fin_cases l <;> decide
  rw [he]
  norm_num

theorem low_count_6144 : Fintype.card {l : Fin 16 // ¬ (6144:ℕ).testBit l.val=true}=14 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun l : Fin 16 => ¬ (6144:ℕ).testBit l.val=true)) =
      {0,1,2,3,4,5,6,7,8,9,10,13,14,15} := by
    ext l; fin_cases l <;> decide
  rw [he]
  norm_num

theorem low_count_6145 : Fintype.card {l : Fin 16 // ¬ (6145:ℕ).testBit l.val=true}=13 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun l : Fin 16 => ¬ (6145:ℕ).testBit l.val=true)) =
      {1,2,3,4,5,6,7,8,9,10,13,14,15} := by
    ext l; fin_cases l <;> decide
  rw [he]
  norm_num

theorem low_count_26214 : Fintype.card {l : Fin 16 // ¬ (26214:ℕ).testBit l.val=true}=8 := by
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun l : Fin 16 => ¬ (26214:ℕ).testBit l.val=true)) =
      {0,3,4,7,8,11,12,15} := by
    ext l; fin_cases l <;> decide
  rw [he]
  norm_num

def countsTable (h : Fin 64) : ℕ :=
  match h.val with
  | 0 => 14
  | 1 => 14
  | 2 => 13
  | 3 => 13
  | 4 => 13
  | 5 => 13
  | 6 => 13
  | 7 => 13
  | 8 => 13
  | 9 => 13
  | 10 => 13
  | 11 => 13
  | 12 => 13
  | 13 => 13
  | 14 => 13
  | 15 => 13
  | 16 => 13
  | 17 => 13
  | 18 => 13
  | 19 => 13
  | 20 => 13
  | 21 => 13
  | 22 => 13
  | 23 => 13
  | 24 => 13
  | 25 => 14
  | 26 => 14
  | 27 => 15
  | 28 => 13
  | 29 => 14
  | 30 => 15
  | 31 => 13
  | 32 => 14
  | 33 => 13
  | 34 => 13
  | 35 => 13
  | 36 => 13
  | 37 => 13
  | 38 => 13
  | 39 => 13
  | 40 => 13
  | 41 => 13
  | 42 => 13
  | 43 => 13
  | 44 => 13
  | 45 => 13
  | 46 => 13
  | 47 => 13
  | 48 => 13
  | 49 => 13
  | 50 => 13
  | 51 => 13
  | 52 => 13
  | 53 => 14
  | 54 => 13
  | 55 => 13
  | 56 => 14
  | 57 => 8
  | 58 => 8
  | 59 => 8
  | 60 => 8
  | 61 => 8
  | 62 => 8
  | _ => 9

theorem high_count_0 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 0).testBit l.val=true}=14 :=
  low_count_6144

theorem high_count_1 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 1).testBit l.val=true}=14 :=
  low_count_6144

theorem high_count_2 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 2).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_3 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 3).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_4 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 4).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_5 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 5).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_6 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 6).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_7 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 7).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_8 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 8).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_9 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 9).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_10 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 10).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_11 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 11).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_12 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 12).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_13 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 13).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_14 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 14).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_15 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 15).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_16 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 16).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_17 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 17).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_18 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 18).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_19 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 19).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_20 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 20).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_21 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 21).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_22 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 22).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_23 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 23).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_24 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 24).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_25 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 25).testBit l.val=true}=14 :=
  low_count_6144

theorem high_count_26 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 26).testBit l.val=true}=14 :=
  low_count_4097

theorem high_count_27 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 27).testBit l.val=true}=15 :=
  low_count_2048

theorem high_count_28 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 28).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_29 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 29).testBit l.val=true}=14 :=
  low_count_2049

theorem high_count_30 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 30).testBit l.val=true}=15 :=
  low_count_2048

theorem high_count_31 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 31).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_32 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 32).testBit l.val=true}=14 :=
  low_count_2049

theorem high_count_33 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 33).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_34 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 34).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_35 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 35).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_36 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 36).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_37 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 37).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_38 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 38).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_39 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 39).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_40 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 40).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_41 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 41).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_42 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 42).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_43 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 43).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_44 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 44).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_45 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 45).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_46 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 46).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_47 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 47).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_48 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 48).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_49 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 49).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_50 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 50).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_51 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 51).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_52 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 52).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_53 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 53).testBit l.val=true}=14 :=
  low_count_4097

theorem high_count_54 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 54).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_55 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 55).testBit l.val=true}=13 :=
  low_count_6145

theorem high_count_56 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 56).testBit l.val=true}=14 :=
  low_count_4097

theorem high_count_57 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 57).testBit l.val=true}=8 :=
  low_count_26214

theorem high_count_58 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 58).testBit l.val=true}=8 :=
  low_count_26214

theorem high_count_59 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 59).testBit l.val=true}=8 :=
  low_count_26214

theorem high_count_60 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 60).testBit l.val=true}=8 :=
  low_count_26214

theorem high_count_61 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 61).testBit l.val=true}=8 :=
  low_count_26214

theorem high_count_62 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 62).testBit l.val=true}=8 :=
  low_count_26214

theorem high_count_63 : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks 63).testBit l.val=true}=9 :=
  low_count_1749

theorem high_count (h : Fin 64) : Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks h).testBit l.val=true}=countsTable h := by
  fin_cases h
  · exact high_count_0
  · exact high_count_1
  · exact high_count_2
  · exact high_count_3
  · exact high_count_4
  · exact high_count_5
  · exact high_count_6
  · exact high_count_7
  · exact high_count_8
  · exact high_count_9
  · exact high_count_10
  · exact high_count_11
  · exact high_count_12
  · exact high_count_13
  · exact high_count_14
  · exact high_count_15
  · exact high_count_16
  · exact high_count_17
  · exact high_count_18
  · exact high_count_19
  · exact high_count_20
  · exact high_count_21
  · exact high_count_22
  · exact high_count_23
  · exact high_count_24
  · exact high_count_25
  · exact high_count_26
  · exact high_count_27
  · exact high_count_28
  · exact high_count_29
  · exact high_count_30
  · exact high_count_31
  · exact high_count_32
  · exact high_count_33
  · exact high_count_34
  · exact high_count_35
  · exact high_count_36
  · exact high_count_37
  · exact high_count_38
  · exact high_count_39
  · exact high_count_40
  · exact high_count_41
  · exact high_count_42
  · exact high_count_43
  · exact high_count_44
  · exact high_count_45
  · exact high_count_46
  · exact high_count_47
  · exact high_count_48
  · exact high_count_49
  · exact high_count_50
  · exact high_count_51
  · exact high_count_52
  · exact high_count_53
  · exact high_count_54
  · exact high_count_55
  · exact high_count_56
  · exact high_count_57
  · exact high_count_58
  · exact high_count_59
  · exact high_count_60
  · exact high_count_61
  · exact high_count_62
  · exact high_count_63

theorem block_0 : (∑ l : Fin 8, countsTable ⟨8*0+l.val,by omega⟩)=106 := by
  norm_num [Fin.sum_univ_succ,countsTable]

theorem block_1 : (∑ l : Fin 8, countsTable ⟨8*1+l.val,by omega⟩)=104 := by
  norm_num [Fin.sum_univ_succ,countsTable]

theorem block_2 : (∑ l : Fin 8, countsTable ⟨8*2+l.val,by omega⟩)=104 := by
  norm_num [Fin.sum_univ_succ,countsTable]

theorem block_3 : (∑ l : Fin 8, countsTable ⟨8*3+l.val,by omega⟩)=111 := by
  norm_num [Fin.sum_univ_succ,countsTable]

theorem block_4 : (∑ l : Fin 8, countsTable ⟨8*4+l.val,by omega⟩)=105 := by
  norm_num [Fin.sum_univ_succ,countsTable]

theorem block_5 : (∑ l : Fin 8, countsTable ⟨8*5+l.val,by omega⟩)=104 := by
  norm_num [Fin.sum_univ_succ,countsTable]

theorem block_6 : (∑ l : Fin 8, countsTable ⟨8*6+l.val,by omega⟩)=105 := by
  norm_num [Fin.sum_univ_succ,countsTable]

theorem block_7 : (∑ l : Fin 8, countsTable ⟨8*7+l.val,by omega⟩)=71 := by
  norm_num [Fin.sum_univ_succ,countsTable]

def blockTable (h : Fin 8) : ℕ :=
  match h.val with
  | 0 => 106
  | 1 => 104
  | 2 => 104
  | 3 => 111
  | 4 => 105
  | 5 => 104
  | 6 => 105
  | _ => 71

theorem block_count (h : Fin 8) : (∑ l : Fin 8, countsTable ⟨8*h.val+l.val,by omega⟩)=blockTable h := by
  fin_cases h
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7

theorem high_total : (∑ h : Fin 64, countsTable h)=810 := by
  have he (h l : Fin 8) : (finProdFinEquiv : _root_.Equiv (Fin 8 × Fin 8) (Fin 64)) (h,l)=⟨8*h.val+l.val,by omega⟩ := by
    apply Fin.ext; change l.val+8*h.val=8*h.val+l.val; omega
  rw [← (finProdFinEquiv : _root_.Equiv (Fin 8 × Fin 8) (Fin 64)).sum_comp countsTable,Fintype.sum_prod_type]
  simp_rw [he,block_count]
  norm_num [Fin.sum_univ_succ,blockTable]
abbrev InactiveParts := Σ h : Fin 64, {l : Fin 16 // ¬ (R0P.copyActiveRowMasks h).testBit l.val=true}

def inactiveParts : _root_.Equiv {b : Fin 1024 // ¬ R0P.CopyActiveRow b} InactiveParts where
  toFun b := ⟨⟨b.val.val/16,by have := b.val.isLt; omega⟩,
    ⟨⟨b.val.val%16,Nat.mod_lt _ (by omega)⟩,b.property⟩⟩
  invFun x := ⟨⟨16*x.1.val+x.2.val.val,by have := x.1.isLt; have := x.2.val.isLt; omega⟩,by
    have he : (16*x.1.val+x.2.val.val)/16=x.1.val := by have := x.2.val.isLt; omega
    have hf : (16*x.1.val+x.2.val.val)%16=x.2.val.val := by have := x.2.val.isLt; omega
    change ¬ (R0P.copyActiveRowMasks ⟨(16*x.1.val+x.2.val.val)/16,by omega⟩).testBit
      ((16*x.1.val+x.2.val.val)%16)=true
    simp only [he,hf]; exact x.2.property⟩
  left_inv b := by apply Subtype.ext; apply Fin.ext; simp only; omega
  right_inv x := by
    rcases x with ⟨h,l,hl⟩
    have he : (16*h.val+l.val)/16=h.val := by have := l.isLt; omega
    have hf : (16*h.val+l.val)%16=l.val := by have := l.isLt; omega
    have hh : (⟨(16*h.val+l.val)/16,by have := h.isLt; have := l.isLt; omega⟩ : Fin 64)=h := Fin.ext he
    apply Sigma.ext hh
    apply (Subtype.heq_iff_coe_eq (by intro r; dsimp only; rw [hh])).mpr
    exact Fin.ext hf

theorem inactive_count : R0P.copyInactiveRows.card=810 := by
  change (Finset.univ.filter (fun b : Fin 1024 => ¬ R0P.CopyActiveRow b)).card=810
  rw [← Fintype.card_subtype,Fintype.card_congr inactiveParts,Fintype.card_sigma]
  change (∑ h : Fin 64, Fintype.card {l : Fin 16 // ¬ (R0P.copyActiveRowMasks h).testBit l.val=true})=810
  simp_rw [high_count]
  exact high_total

def physicalEquiv : _root_.Equiv (Fin 1024) TraceRows := _root_.Equiv.ofBijective physicalRow
  ⟨physical_injective,physical_surjective⟩

/-- The code-like public record, generic in the pivot (design change of the lead, pass 36): the 810 copy-inactive
rows with the pivot removed from `inactive`, so `allInactive pivot pub = insert pivot inactive` is the whole
810-row set.  ADDED premise in every theorem below: `hpi : pivot ∈ R0P.copyInactiveRows.image physicalRow`
(the pivot is itself an inactive row).  Two instances are given at the end: pivot = all-false (= physicalRow 0,
the old fixture) and pivot = lastRow = all-true (row 0 stays in `inactive`). -/
def inactive : Finset TraceRows := (R0P.copyInactiveRows.image physicalRow).erase pivot

def pub : Public ℚ ℚ Unit 10 64 22 :=
  { TraceReadToyP.pub with order := physicalEquiv, inactive := inactive pivot }

theorem zero_copy_inactive : (0:Fin 1024)∈R0P.copyInactiveRows := by
  apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
  change ¬ (6144:ℕ).testBit 0=true; decide

theorem last_copy_inactive : (1023:Fin 1024)∈R0P.copyInactiveRows := by
  apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
  change ¬ (1749:ℕ).testBit 15=true; decide

/-- Row 0 (all-false) is in the image; the old pivot. -/
theorem zero_image : physicalRow 0∈R0P.copyInactiveRows.image physicalRow :=
  Finset.mem_image.mpr ⟨0,zero_copy_inactive,rfl⟩

/-- lastRow (all-true) is in the image; the code's trace dependent row (and, at pivot = lastRow, the pivot). -/
theorem last_image : lastRow∈R0P.copyInactiveRows.image physicalRow :=
  Finset.mem_image.mpr ⟨1023,last_copy_inactive,rfl⟩

theorem all_inactive (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    allInactive pivot (pub pivot)=R0P.copyInactiveRows.image physicalRow := by
  exact Finset.insert_erase hpi

theorem shape (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) : SelectedShape pivot (pub pivot) := by
  refine ⟨⟨?_⟩,?_⟩
  · rw [all_inactive pivot hpi]
    exact last_image
  · exact (TraceReadToyP.shape pivot).shiftedPoint

theorem terminal_shape (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    TerminalShape pivot (pub pivot) := by
  refine ⟨shape pivot hpi,?_⟩
  intro b hb
  rw [all_inactive pivot hpi] at hb
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hb
  have heq := physical_injective he
  subst j
  exact (Finset.mem_filter.mp hj).2

theorem hzero : pivot∉(pub pivot).inactive := by
  intro h; exact (Finset.mem_erase.mp h).1 rfl

theorem count_shape (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) : CountShape (pub pivot) := by
  constructor
  change ((R0P.copyInactiveRows.image physicalRow).erase pivot).card=809
  have he := Finset.card_erase_add_one hpi
  rw [Finset.card_image_of_injective _ physical_injective,inactive_count] at he
  omega

theorem physical_order : PhysicalOrder (pub pivot) := fun _ => rfl

/-- All public premises coexist at the real dimensions and counts. This is
not an attachment to client output and contains no environment draw law. -/
theorem public_satisfier (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    TerminalShape pivot (pub pivot) ∧ pivot∉(pub pivot).inactive ∧ CountShape (pub pivot) ∧
    PhysicalOrder (pub pivot) ∧
    traceCount pivot (pub pivot)=3787 ∧ paddingCount pivot (pub pivot)=809 ∧
    ConcreteSources2.PublicReadSupport (pub pivot) (elig pivot (pub pivot)) (depR pivot (pub pivot)) ReadSel :=
  ⟨terminal_shape pivot hpi,hzero pivot,count_shape pivot hpi,physical_order pivot,
    (counts pivot (pub pivot) (shape pivot hpi).toPublicShape (hzero pivot) (count_shape pivot hpi)).1,
    (counts pivot (pub pivot) (shape pivot hpi).toPublicShape (hzero pivot) (count_shape pivot hpi)).2,
    publicReadSupport pivot (pub pivot) (shape pivot hpi)⟩

def layout_instance (hpi : pivot∈R0P.copyInactiveRows.image physicalRow) :
    TraceLayoutObligation18 pivot (pub pivot) (elig pivot (pub pivot)) (depR pivot (pub pivot)) :=
  layout pivot (pub pivot) (shape pivot hpi).toPublicShape (hzero pivot) (count_shape pivot hpi) (physical_order pivot)

/-- The first physical row is the all-false vector. -/
theorem physicalRow_zero : physicalRow 0 = (fun _ => false : TraceRows) := by
  funext i
  simp [physicalRow]

/-- Instance 1: pivot = physicalRow 0 (= all-false by `physicalRow_zero`; the old fixture: row zero is the pivot,
`inactive` excludes it). -/
theorem public_satisfier_false :
    TerminalShape (physicalRow 0) (pub (physicalRow 0)) ∧ physicalRow 0∉(pub (physicalRow 0)).inactive ∧
    CountShape (pub (physicalRow 0)) ∧ PhysicalOrder (pub (physicalRow 0)) ∧
    traceCount (physicalRow 0) (pub (physicalRow 0))=3787 ∧ paddingCount (physicalRow 0) (pub (physicalRow 0))=809 ∧
    ConcreteSources2.PublicReadSupport (pub (physicalRow 0)) (elig (physicalRow 0) (pub (physicalRow 0)))
      (depR (physicalRow 0) (pub (physicalRow 0))) ReadSel :=
  public_satisfier _ zero_image

/-- Instance 2: pivot = lastRow = all-true (the code's pivot for the mask-only/padding families being read as
the last row; row 0 is an ordinary member of `inactive`; the trace dependent row depR = lastRow = pivot). -/
theorem public_satisfier_last :
    TerminalShape lastRow (pub lastRow) ∧ lastRow∉(pub lastRow).inactive ∧
    CountShape (pub lastRow) ∧ PhysicalOrder (pub lastRow) ∧
    traceCount lastRow (pub lastRow)=3787 ∧ paddingCount lastRow (pub lastRow)=809 ∧
    ConcreteSources2.PublicReadSupport (pub lastRow) (elig lastRow (pub lastRow))
      (depR lastRow (pub lastRow)) ReadSel :=
  public_satisfier _ last_image

/-- At pivot = lastRow the row-0 cell is an ordinary inactive row. -/
theorem zero_mem_inactive_last : physicalRow 0∈(pub lastRow).inactive := by
  apply Finset.mem_erase.mpr
  refine ⟨?_,zero_image⟩
  intro he
  have hh := congrArg Fin.val (physical_injective he)
  norm_num [lastRow] at hh

#print axioms low_count_1749
#print axioms low_count_2048
#print axioms low_count_2049
#print axioms low_count_4097
#print axioms low_count_6144
#print axioms low_count_6145
#print axioms low_count_26214
#print axioms high_count_0
#print axioms high_count_1
#print axioms high_count_2
#print axioms high_count_3
#print axioms high_count_4
#print axioms high_count_5
#print axioms high_count_6
#print axioms high_count_7
#print axioms high_count_8
#print axioms high_count_9
#print axioms high_count_10
#print axioms high_count_11
#print axioms high_count_12
#print axioms high_count_13
#print axioms high_count_14
#print axioms high_count_15
#print axioms high_count_16
#print axioms high_count_17
#print axioms high_count_18
#print axioms high_count_19
#print axioms high_count_20
#print axioms high_count_21
#print axioms high_count_22
#print axioms high_count_23
#print axioms high_count_24
#print axioms high_count_25
#print axioms high_count_26
#print axioms high_count_27
#print axioms high_count_28
#print axioms high_count_29
#print axioms high_count_30
#print axioms high_count_31
#print axioms high_count_32
#print axioms high_count_33
#print axioms high_count_34
#print axioms high_count_35
#print axioms high_count_36
#print axioms high_count_37
#print axioms high_count_38
#print axioms high_count_39
#print axioms high_count_40
#print axioms high_count_41
#print axioms high_count_42
#print axioms high_count_43
#print axioms high_count_44
#print axioms high_count_45
#print axioms high_count_46
#print axioms high_count_47
#print axioms high_count_48
#print axioms high_count_49
#print axioms high_count_50
#print axioms high_count_51
#print axioms high_count_52
#print axioms high_count_53
#print axioms high_count_54
#print axioms high_count_55
#print axioms high_count_56
#print axioms high_count_57
#print axioms high_count_58
#print axioms high_count_59
#print axioms high_count_60
#print axioms high_count_61
#print axioms high_count_62
#print axioms high_count_63
#print axioms high_count
#print axioms block_0
#print axioms block_1
#print axioms block_2
#print axioms block_3
#print axioms block_4
#print axioms block_5
#print axioms block_6
#print axioms block_7
#print axioms block_count
#print axioms high_total
#print axioms inactive_count
#print axioms zero_copy_inactive
#print axioms zero_image
#print axioms last_image
#print axioms physicalRow_zero
#print axioms public_satisfier_false
#print axioms public_satisfier_last
#print axioms zero_mem_inactive_last
#print axioms all_inactive
#print axioms shape
#print axioms terminal_shape
#print axioms hzero
#print axioms count_shape
#print axioms physical_order
#print axioms public_satisfier
#print axioms layout_instance
end PTOP.TraceLayoutFixtureP
