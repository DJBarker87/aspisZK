import SatPaymentReadback
import SatReadCells0
import SatReadCells1
import SatReadCells2
import SatReadCells3
import SatOffsetData

noncomputable section
namespace PTOP.Satisfier.CopyReadback
open PTOP.Satisfier PTOP.Satisfier.Payment PTOP.Satisfier.ReadCells
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] pre

def tuple28_1 : Fin 16 → F := fun i => (([1967559015,2092266178,1816447638,1496948681,1324459687,502476513,577877898,2003386950,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint28_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 28)) = tuple28_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1967559015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 28 column0 1967559015 (by rfl) cell0_28
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((2092266178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 28 column1 2092266178 (by rfl) cell1_28
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1816447638 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 28 column2 1816447638 (by rfl) cell2_28
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1496948681 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 28 column3 1496948681 (by rfl) cell3_28
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1324459687 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 28 column4 1324459687 (by rfl) cell4_28
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((502476513 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 28 column5 502476513 (by rfl) cell5_28
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((577877898 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 28 column6 577877898 (by rfl) cell6_28
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((2003386950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 28 column7 2003386950 (by rfl) cell7_28
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple44_6 : Fin 16 → F := fun i => (([100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint44_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 44)) = tuple44_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((100000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 44 column0 100000 (by rfl) cell0_44
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple64_10 : Fin 16 → F := fun i => (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint64_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 64)) = tuple64_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 64 column8 0 (by rfl) cell8_64
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 64 column9 0 (by rfl) cell9_64
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 64 column10 0 (by rfl) cell10_64
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 64 column11 0 (by rfl) cell11_64
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 64 column12 0 (by rfl) cell12_64
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 64 column13 0 (by rfl) cell13_64
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 64 column14 0 (by rfl) cell14_64
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((1051521018 : Nat) : F) = ((0 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 64 column15 1095962629 (by rfl) cell15_64)).trans
      (checked_offset 1095962629 1051521018 0 1 PTOP.Satisfier.OffsetCertificate.offset15)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple91_1 : Fin 16 → F := fun i => (([893726095,971404246,969768728,307840426,71587222,491628878,418163929,1493243258,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint91_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 91)) = tuple91_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((893726095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 91 column0 893726095 (by rfl) cell0_91
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((971404246 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 91 column1 971404246 (by rfl) cell1_91
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((969768728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 91 column2 969768728 (by rfl) cell2_91
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((307840426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 91 column3 307840426 (by rfl) cell3_91
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((71587222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 91 column4 71587222 (by rfl) cell4_91
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((491628878 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 91 column5 491628878 (by rfl) cell5_91
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((418163929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 91 column6 418163929 (by rfl) cell6_91
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((1493243258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 91 column7 1493243258 (by rfl) cell7_91
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple108_1 : Fin 16 → F := fun i => (([893726095,971404246,969768728,307840426,71587222,491628878,418163929,1493243258,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint108_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 108)) = tuple108_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((893726095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 108 column0 893726095 (by rfl) cell0_108
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((971404246 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 108 column1 971404246 (by rfl) cell1_108
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((969768728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 108 column2 969768728 (by rfl) cell2_108
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((307840426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 108 column3 307840426 (by rfl) cell3_108
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((71587222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 108 column4 71587222 (by rfl) cell4_108
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((491628878 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 108 column5 491628878 (by rfl) cell5_108
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((418163929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 108 column6 418163929 (by rfl) cell6_108
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((1493243258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 108 column7 1493243258 (by rfl) cell7_108
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple128_10 : Fin 16 → F := fun i => (([1057897051,1132946363,794377079,1971564389,1255722275,926653737,2031728153,2024887573,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint128_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 128)) = tuple128_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((1057897051 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 128 column8 1057897051 (by rfl) cell8_128
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((1132946363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 128 column9 1132946363 (by rfl) cell9_128
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((794377079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 128 column10 794377079 (by rfl) cell10_128
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((1971564389 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 128 column11 1971564389 (by rfl) cell11_128
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((1255722275 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 128 column12 1255722275 (by rfl) cell12_128
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((926653737 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 128 column13 926653737 (by rfl) cell13_128
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2031728153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 128 column14 2031728153 (by rfl) cell14_128
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((1051521018 : Nat) : F) = ((2024887573 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 128 column15 973366555 (by rfl) cell15_128)).trans
      (checked_offset 973366555 1051521018 2024887573 0 PTOP.Satisfier.OffsetCertificate.offset11)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple155_1 : Fin 16 → F := fun i => (([1489687639,1449926459,1595794063,621265915,1411447460,568499752,1518310932,344319098,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint155_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 155)) = tuple155_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1489687639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 155 column0 1489687639 (by rfl) cell0_155
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1449926459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 155 column1 1449926459 (by rfl) cell1_155
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1595794063 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 155 column2 1595794063 (by rfl) cell2_155
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((621265915 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 155 column3 621265915 (by rfl) cell3_155
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1411447460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 155 column4 1411447460 (by rfl) cell4_155
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((568499752 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 155 column5 568499752 (by rfl) cell5_155
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1518310932 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 155 column6 1518310932 (by rfl) cell6_155
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((344319098 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 155 column7 344319098 (by rfl) cell7_155
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple172_1 : Fin 16 → F := fun i => (([1489687639,1449926459,1595794063,621265915,1411447460,568499752,1518310932,344319098,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint172_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 172)) = tuple172_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((1489687639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 172 column0 1489687639 (by rfl) cell0_172
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((1449926459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 172 column1 1449926459 (by rfl) cell1_172
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((1595794063 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 172 column2 1595794063 (by rfl) cell2_172
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((621265915 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 172 column3 621265915 (by rfl) cell3_172
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((1411447460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 172 column4 1411447460 (by rfl) cell4_172
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((568499752 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 172 column5 568499752 (by rfl) cell5_172
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((1518310932 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 172 column6 1518310932 (by rfl) cell6_172
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((344319098 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 172 column7 344319098 (by rfl) cell7_172
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple192_10 : Fin 16 → F := fun i => (([673192756,38070812,1453532835,1340577407,368420458,1834405704,270061815,711700631,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint192_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 192)) = tuple192_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((673192756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 192 column8 673192756 (by rfl) cell8_192
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((38070812 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 192 column9 38070812 (by rfl) cell9_192
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((1453532835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 192 column10 1453532835 (by rfl) cell10_192
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((1340577407 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 192 column11 1340577407 (by rfl) cell11_192
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((368420458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 192 column12 368420458 (by rfl) cell12_192
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((1834405704 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 192 column13 1834405704 (by rfl) cell13_192
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((270061815 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 192 column14 270061815 (by rfl) cell14_192
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((1051521018 : Nat) : F) = ((711700631 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 192 column15 1807663260 (by rfl) cell15_192)).trans
      (checked_offset 1807663260 1051521018 711700631 1 PTOP.Satisfier.OffsetCertificate.offset22)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple219_1 : Fin 16 → F := fun i => (([1344237505,551337507,1341819020,1040148279,1322652059,174456026,1823774480,784561348,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint219_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 219)) = tuple219_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1344237505 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 219 column0 1344237505 (by rfl) cell0_219
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((551337507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 219 column1 551337507 (by rfl) cell1_219
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1341819020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 219 column2 1341819020 (by rfl) cell2_219
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1040148279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 219 column3 1040148279 (by rfl) cell3_219
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1322652059 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 219 column4 1322652059 (by rfl) cell4_219
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((174456026 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 219 column5 174456026 (by rfl) cell5_219
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1823774480 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 219 column6 1823774480 (by rfl) cell6_219
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((784561348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 219 column7 784561348 (by rfl) cell7_219
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple236_1 : Fin 16 → F := fun i => (([1344237505,551337507,1341819020,1040148279,1322652059,174456026,1823774480,784561348,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint236_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 236)) = tuple236_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((1344237505 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 236 column0 1344237505 (by rfl) cell0_236
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((551337507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 236 column1 551337507 (by rfl) cell1_236
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((1341819020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 236 column2 1341819020 (by rfl) cell2_236
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((1040148279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 236 column3 1040148279 (by rfl) cell3_236
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((1322652059 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 236 column4 1322652059 (by rfl) cell4_236
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((174456026 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 236 column5 174456026 (by rfl) cell5_236
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((1823774480 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 236 column6 1823774480 (by rfl) cell6_236
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((784561348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 236 column7 784561348 (by rfl) cell7_236
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple256_10 : Fin 16 → F := fun i => (([986339640,660349625,1012157959,454024326,987656904,622864739,1150440730,1280042062,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint256_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 256)) = tuple256_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((986339640 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 256 column8 986339640 (by rfl) cell8_256
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((660349625 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 256 column9 660349625 (by rfl) cell9_256
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((1012157959 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 256 column10 1012157959 (by rfl) cell10_256
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((454024326 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 256 column11 454024326 (by rfl) cell11_256
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((987656904 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 256 column12 987656904 (by rfl) cell12_256
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((622864739 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 256 column13 622864739 (by rfl) cell13_256
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((1150440730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 256 column14 1150440730 (by rfl) cell14_256
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((1051521018 : Nat) : F) = ((1280042062 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 256 column15 228521044 (by rfl) cell15_256)).trans
      (checked_offset 228521044 1051521018 1280042062 0 PTOP.Satisfier.OffsetCertificate.offset2)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple283_1 : Fin 16 → F := fun i => (([1810817486,432813709,1554065349,1441367132,2036163764,1128746313,377848665,738186267,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint283_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 283)) = tuple283_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1810817486 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 283 column0 1810817486 (by rfl) cell0_283
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((432813709 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 283 column1 432813709 (by rfl) cell1_283
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1554065349 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 283 column2 1554065349 (by rfl) cell2_283
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1441367132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 283 column3 1441367132 (by rfl) cell3_283
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((2036163764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 283 column4 2036163764 (by rfl) cell4_283
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1128746313 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 283 column5 1128746313 (by rfl) cell5_283
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((377848665 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 283 column6 377848665 (by rfl) cell6_283
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((738186267 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 283 column7 738186267 (by rfl) cell7_283
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple300_1 : Fin 16 → F := fun i => (([1810817486,432813709,1554065349,1441367132,2036163764,1128746313,377848665,738186267,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint300_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 300)) = tuple300_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1810817486 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 300 column0 1810817486 (by rfl) cell0_300
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((432813709 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 300 column1 432813709 (by rfl) cell1_300
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1554065349 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 300 column2 1554065349 (by rfl) cell2_300
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1441367132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 300 column3 1441367132 (by rfl) cell3_300
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((2036163764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 300 column4 2036163764 (by rfl) cell4_300
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1128746313 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 300 column5 1128746313 (by rfl) cell5_300
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((377848665 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 300 column6 377848665 (by rfl) cell6_300
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((738186267 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 300 column7 738186267 (by rfl) cell7_300
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple320_10 : Fin 16 → F := fun i => (([1796237568,1862343136,1954463912,1190686266,364700025,46960257,671215600,1214723477,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint320_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 320)) = tuple320_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((1796237568 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 320 column8 1796237568 (by rfl) cell8_320
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((1862343136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 320 column9 1862343136 (by rfl) cell9_320
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((1954463912 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 320 column10 1954463912 (by rfl) cell10_320
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((1190686266 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 320 column11 1190686266 (by rfl) cell11_320
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((364700025 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 320 column12 364700025 (by rfl) cell12_320
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((46960257 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 320 column13 46960257 (by rfl) cell13_320
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((671215600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 320 column14 671215600 (by rfl) cell14_320
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((1051521018 : Nat) : F) = ((1214723477 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 320 column15 163202459 (by rfl) cell15_320)).trans
      (checked_offset 163202459 1051521018 1214723477 0 PTOP.Satisfier.OffsetCertificate.offset1)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple347_1 : Fin 16 → F := fun i => (([1865484644,406263719,329989759,886801733,453023180,82805912,2091766891,1988991969,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint347_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 347)) = tuple347_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((1865484644 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 347 column0 1865484644 (by rfl) cell0_347
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((406263719 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 347 column1 406263719 (by rfl) cell1_347
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((329989759 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 347 column2 329989759 (by rfl) cell2_347
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((886801733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 347 column3 886801733 (by rfl) cell3_347
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((453023180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 347 column4 453023180 (by rfl) cell4_347
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((82805912 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 347 column5 82805912 (by rfl) cell5_347
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((2091766891 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 347 column6 2091766891 (by rfl) cell6_347
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((1988991969 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 347 column7 1988991969 (by rfl) cell7_347
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple364_1 : Fin 16 → F := fun i => (([1865484644,406263719,329989759,886801733,453023180,82805912,2091766891,1988991969,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint364_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 364)) = tuple364_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((1865484644 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 364 column0 1865484644 (by rfl) cell0_364
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((406263719 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 364 column1 406263719 (by rfl) cell1_364
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((329989759 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 364 column2 329989759 (by rfl) cell2_364
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((886801733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 364 column3 886801733 (by rfl) cell3_364
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((453023180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 364 column4 453023180 (by rfl) cell4_364
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((82805912 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 364 column5 82805912 (by rfl) cell5_364
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((2091766891 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 364 column6 2091766891 (by rfl) cell6_364
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((1988991969 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 364 column7 1988991969 (by rfl) cell7_364
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple384_10 : Fin 16 → F := fun i => (([19381883,1308966873,251977766,474343397,2069732268,1863820229,152153379,665567443,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint384_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 384)) = tuple384_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((19381883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 384 column8 19381883 (by rfl) cell8_384
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((1308966873 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 384 column9 1308966873 (by rfl) cell9_384
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((251977766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 384 column10 251977766 (by rfl) cell10_384
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((474343397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 384 column11 474343397 (by rfl) cell11_384
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2069732268 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 384 column12 2069732268 (by rfl) cell12_384
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((1863820229 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 384 column13 1863820229 (by rfl) cell13_384
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((152153379 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 384 column14 152153379 (by rfl) cell14_384
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((1051521018 : Nat) : F) = ((665567443 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 384 column15 1761530072 (by rfl) cell15_384)).trans
      (checked_offset 1761530072 1051521018 665567443 1 PTOP.Satisfier.OffsetCertificate.offset20)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple412_1 : Fin 16 → F := fun i => (([503637405,1572073062,56072427,1557340567,437757511,151718463,608041503,1026292463,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint412_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 412)) = tuple412_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((503637405 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 412 column0 503637405 (by rfl) cell0_412
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((1572073062 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 412 column1 1572073062 (by rfl) cell1_412
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((56072427 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 412 column2 56072427 (by rfl) cell2_412
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((1557340567 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 412 column3 1557340567 (by rfl) cell3_412
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((437757511 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 412 column4 437757511 (by rfl) cell4_412
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((151718463 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 412 column5 151718463 (by rfl) cell5_412
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((608041503 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 412 column6 608041503 (by rfl) cell6_412
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((1026292463 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 412 column7 1026292463 (by rfl) cell7_412
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple443_0 : Fin 16 → F := fun i => (([1849977905,93507612,197311378,462445329,1768659689,13900567,782979331,875529414,1527233553,1806867603,965062907,469752408,2105123324,2013447718,1073045586,2142084414] : List Nat).getD i.val 0 : F)
theorem endpoint443_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 443)) = tuple443_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1849977905 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 443 column0 1849977905 (by rfl) cell0_443
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((93507612 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 443 column1 93507612 (by rfl) cell1_443
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((197311378 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 443 column2 197311378 (by rfl) cell2_443
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((462445329 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 443 column3 462445329 (by rfl) cell3_443
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1768659689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 443 column4 1768659689 (by rfl) cell4_443
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((13900567 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 443 column5 13900567 (by rfl) cell5_443
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((782979331 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 443 column6 782979331 (by rfl) cell6_443
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((875529414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 443 column7 875529414 (by rfl) cell7_443
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1527233553 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 443 column8 1527233553 (by rfl) cell8_443
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1806867603 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 443 column9 1806867603 (by rfl) cell9_443
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((965062907 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 443 column10 965062907 (by rfl) cell10_443
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((469752408 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 443 column11 469752408 (by rfl) cell11_443
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((2105123324 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 443 column12 2105123324 (by rfl) cell12_443
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((2013447718 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 443 column13 2013447718 (by rfl) cell13_443
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1073045586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 443 column14 1073045586 (by rfl) cell14_443
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((2142084414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 443 column15 2142084414 (by rfl) cell15_443

def tuple464_0 : Fin 16 → F := fun i => (([1066360750,1414188101,253124997,397374190,505887360,346085075,886119782,2075022236,284117495,667907933,1058142793,1968448934,1102047601,1151027459,845849192,422852460] : List Nat).getD i.val 0 : F)
theorem endpoint464_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 464)) = tuple464_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1066360750 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 464 column0 1066360750 (by rfl) cell0_464
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1414188101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 464 column1 1414188101 (by rfl) cell1_464
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((253124997 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 464 column2 253124997 (by rfl) cell2_464
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((397374190 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 464 column3 397374190 (by rfl) cell3_464
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((505887360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 464 column4 505887360 (by rfl) cell4_464
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((346085075 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 464 column5 346085075 (by rfl) cell5_464
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((886119782 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 464 column6 886119782 (by rfl) cell6_464
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((2075022236 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 464 column7 2075022236 (by rfl) cell7_464
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((284117495 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 464 column8 284117495 (by rfl) cell8_464
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((667907933 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 464 column9 667907933 (by rfl) cell9_464
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1058142793 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 464 column10 1058142793 (by rfl) cell10_464
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1968448934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 464 column11 1968448934 (by rfl) cell11_464
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1102047601 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 464 column12 1102047601 (by rfl) cell12_464
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1151027459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 464 column13 1151027459 (by rfl) cell13_464
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((845849192 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 464 column14 845849192 (by rfl) cell14_464
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((422852460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 464 column15 422852460 (by rfl) cell15_464

def tuple507_0 : Fin 16 → F := fun i => (([1076479335,614671374,1404018236,1189021666,1068915612,1554906702,610971447,1053786615,1336077270,273837624,1277145493,1125755725,1912146724,1803141448,30348520,1419780847] : List Nat).getD i.val 0 : F)
theorem endpoint507_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 507)) = tuple507_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1076479335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 507 column0 1076479335 (by rfl) cell0_507
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((614671374 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 507 column1 614671374 (by rfl) cell1_507
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1404018236 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 507 column2 1404018236 (by rfl) cell2_507
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1189021666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 507 column3 1189021666 (by rfl) cell3_507
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1068915612 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 507 column4 1068915612 (by rfl) cell4_507
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1554906702 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 507 column5 1554906702 (by rfl) cell5_507
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((610971447 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 507 column6 610971447 (by rfl) cell6_507
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1053786615 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 507 column7 1053786615 (by rfl) cell7_507
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1336077270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 507 column8 1336077270 (by rfl) cell8_507
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((273837624 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 507 column9 273837624 (by rfl) cell9_507
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1277145493 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 507 column10 1277145493 (by rfl) cell10_507
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1125755725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 507 column11 1125755725 (by rfl) cell11_507
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1912146724 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 507 column12 1912146724 (by rfl) cell12_507
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1803141448 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 507 column13 1803141448 (by rfl) cell13_507
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((30348520 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 507 column14 30348520 (by rfl) cell14_507
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1419780847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 507 column15 1419780847 (by rfl) cell15_507

def tuple528_10 : Fin 16 → F := fun i => (([1081574909,1625685136,1643468662,267410686,324801956,227863808,1064633986,1831932785,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint528_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 528)) = tuple528_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((1081574909 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 528 column8 1081574909 (by rfl) cell8_528
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((1625685136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 528 column9 1625685136 (by rfl) cell9_528
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((1643468662 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 528 column10 1643468662 (by rfl) cell10_528
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((267410686 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 528 column11 267410686 (by rfl) cell11_528
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((324801956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 528 column12 324801956 (by rfl) cell12_528
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((227863808 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 528 column13 227863808 (by rfl) cell13_528
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((1064633986 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 528 column14 1064633986 (by rfl) cell14_528
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((1051521018 : Nat) : F) = ((1831932785 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 528 column15 780411767 (by rfl) cell15_528)).trans
      (checked_offset 780411767 1051521018 1831932785 0 PTOP.Satisfier.OffsetCertificate.offset9)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple555_1 : Fin 16 → F := fun i => (([1625043723,987672678,1323017544,375641078,375471340,1636720959,207746130,1136086955,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint555_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 555)) = tuple555_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1625043723 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 555 column0 1625043723 (by rfl) cell0_555
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((987672678 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 555 column1 987672678 (by rfl) cell1_555
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1323017544 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 555 column2 1323017544 (by rfl) cell2_555
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((375641078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 555 column3 375641078 (by rfl) cell3_555
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((375471340 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 555 column4 375471340 (by rfl) cell4_555
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1636720959 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 555 column5 1636720959 (by rfl) cell5_555
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((207746130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 555 column6 207746130 (by rfl) cell6_555
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1136086955 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 555 column7 1136086955 (by rfl) cell7_555
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple572_1 : Fin 16 → F := fun i => (([1625043723,987672678,1323017544,375641078,375471340,1636720959,207746130,1136086955,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint572_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 572)) = tuple572_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1625043723 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 572 column0 1625043723 (by rfl) cell0_572
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((987672678 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 572 column1 987672678 (by rfl) cell1_572
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1323017544 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 572 column2 1323017544 (by rfl) cell2_572
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((375641078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 572 column3 375641078 (by rfl) cell3_572
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((375471340 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 572 column4 375471340 (by rfl) cell4_572
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1636720959 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 572 column5 1636720959 (by rfl) cell5_572
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((207746130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 572 column6 207746130 (by rfl) cell6_572
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1136086955 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 572 column7 1136086955 (by rfl) cell7_572
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple592_10 : Fin 16 → F := fun i => (([1135860311,316508514,1862936295,958016247,292792742,121736448,854050206,1643678219,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint592_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 592)) = tuple592_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((1135860311 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 592 column8 1135860311 (by rfl) cell8_592
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((316508514 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 592 column9 316508514 (by rfl) cell9_592
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((1862936295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 592 column10 1862936295 (by rfl) cell10_592
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((958016247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 592 column11 958016247 (by rfl) cell11_592
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((292792742 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 592 column12 292792742 (by rfl) cell12_592
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((121736448 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 592 column13 121736448 (by rfl) cell13_592
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((854050206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 592 column14 854050206 (by rfl) cell14_592
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((1051521018 : Nat) : F) = ((1643678219 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 592 column15 592157201 (by rfl) cell15_592)).trans
      (checked_offset 592157201 1051521018 1643678219 0 PTOP.Satisfier.OffsetCertificate.offset5)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple619_1 : Fin 16 → F := fun i => (([1685994171,1038143041,146928513,1752520528,1589486897,1186101962,1220144075,1027232891,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint619_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 619)) = tuple619_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1685994171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 619 column0 1685994171 (by rfl) cell0_619
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1038143041 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 619 column1 1038143041 (by rfl) cell1_619
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((146928513 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 619 column2 146928513 (by rfl) cell2_619
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1752520528 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 619 column3 1752520528 (by rfl) cell3_619
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1589486897 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 619 column4 1589486897 (by rfl) cell4_619
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1186101962 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 619 column5 1186101962 (by rfl) cell5_619
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1220144075 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 619 column6 1220144075 (by rfl) cell6_619
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1027232891 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 619 column7 1027232891 (by rfl) cell7_619
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple636_1 : Fin 16 → F := fun i => (([1685994171,1038143041,146928513,1752520528,1589486897,1186101962,1220144075,1027232891,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint636_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 636)) = tuple636_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1685994171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 636 column0 1685994171 (by rfl) cell0_636
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1038143041 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 636 column1 1038143041 (by rfl) cell1_636
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((146928513 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 636 column2 146928513 (by rfl) cell2_636
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1752520528 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 636 column3 1752520528 (by rfl) cell3_636
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1589486897 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 636 column4 1589486897 (by rfl) cell4_636
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1186101962 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 636 column5 1186101962 (by rfl) cell5_636
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1220144075 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 636 column6 1220144075 (by rfl) cell6_636
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1027232891 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 636 column7 1027232891 (by rfl) cell7_636
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple656_10 : Fin 16 → F := fun i => (([673192756,38070812,1453532835,1340577407,368420458,1834405704,270061815,711700631,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint656_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 656)) = tuple656_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((0 : Nat) : F) = ((673192756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 656 column8 673192756 (by rfl) cell8_656
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((0 : Nat) : F) = ((38070812 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 656 column9 38070812 (by rfl) cell9_656
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((0 : Nat) : F) = ((1453532835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 656 column10 1453532835 (by rfl) cell10_656
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((0 : Nat) : F) = ((1340577407 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 656 column11 1340577407 (by rfl) cell11_656
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((0 : Nat) : F) = ((368420458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 656 column12 368420458 (by rfl) cell12_656
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((0 : Nat) : F) = ((1834405704 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 656 column13 1834405704 (by rfl) cell13_656
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((0 : Nat) : F) = ((270061815 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 656 column14 270061815 (by rfl) cell14_656
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 656) + ((1051521018 : Nat) : F) = ((711700631 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 656 column15 1807663260 (by rfl) cell15_656)).trans
      (checked_offset 1807663260 1051521018 711700631 1 PTOP.Satisfier.OffsetCertificate.offset22)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple683_1 : Fin 16 → F := fun i => (([374983309,2077406127,1272378703,699832587,696743503,451907808,1217814023,1101367775,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint683_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 683)) = tuple683_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((374983309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 683 column0 374983309 (by rfl) cell0_683
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((2077406127 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 683 column1 2077406127 (by rfl) cell1_683
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((1272378703 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 683 column2 1272378703 (by rfl) cell2_683
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((699832587 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 683 column3 699832587 (by rfl) cell3_683
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((696743503 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 683 column4 696743503 (by rfl) cell4_683
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((451907808 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 683 column5 451907808 (by rfl) cell5_683
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((1217814023 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 683 column6 1217814023 (by rfl) cell6_683
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((1101367775 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 683 column7 1101367775 (by rfl) cell7_683
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple700_1 : Fin 16 → F := fun i => (([374983309,2077406127,1272378703,699832587,696743503,451907808,1217814023,1101367775,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint700_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 700)) = tuple700_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((374983309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 700 column0 374983309 (by rfl) cell0_700
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((2077406127 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 700 column1 2077406127 (by rfl) cell1_700
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((1272378703 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 700 column2 1272378703 (by rfl) cell2_700
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((699832587 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 700 column3 699832587 (by rfl) cell3_700
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((696743503 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 700 column4 696743503 (by rfl) cell4_700
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((451907808 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 700 column5 451907808 (by rfl) cell5_700
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((1217814023 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 700 column6 1217814023 (by rfl) cell6_700
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((1101367775 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 700 column7 1101367775 (by rfl) cell7_700
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple720_10 : Fin 16 → F := fun i => (([986339640,660349625,1012157959,454024326,987656904,622864739,1150440730,1280042062,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint720_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 720)) = tuple720_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((0 : Nat) : F) = ((986339640 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 720 column8 986339640 (by rfl) cell8_720
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((0 : Nat) : F) = ((660349625 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 720 column9 660349625 (by rfl) cell9_720
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((0 : Nat) : F) = ((1012157959 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 720 column10 1012157959 (by rfl) cell10_720
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((0 : Nat) : F) = ((454024326 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 720 column11 454024326 (by rfl) cell11_720
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((0 : Nat) : F) = ((987656904 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 720 column12 987656904 (by rfl) cell12_720
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((0 : Nat) : F) = ((622864739 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 720 column13 622864739 (by rfl) cell13_720
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((0 : Nat) : F) = ((1150440730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 720 column14 1150440730 (by rfl) cell14_720
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 720) + ((1051521018 : Nat) : F) = ((1280042062 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 720 column15 228521044 (by rfl) cell15_720)).trans
      (checked_offset 228521044 1051521018 1280042062 0 PTOP.Satisfier.OffsetCertificate.offset2)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple747_1 : Fin 16 → F := fun i => (([1425893823,2010581795,831074501,663975116,1870120319,377522686,416821271,52295810,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint747_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 747)) = tuple747_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((1425893823 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 747 column0 1425893823 (by rfl) cell0_747
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((2010581795 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 747 column1 2010581795 (by rfl) cell1_747
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((831074501 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 747 column2 831074501 (by rfl) cell2_747
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((663975116 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 747 column3 663975116 (by rfl) cell3_747
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((1870120319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 747 column4 1870120319 (by rfl) cell4_747
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((377522686 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 747 column5 377522686 (by rfl) cell5_747
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((416821271 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 747 column6 416821271 (by rfl) cell6_747
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((52295810 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 747 column7 52295810 (by rfl) cell7_747
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple764_1 : Fin 16 → F := fun i => (([1425893823,2010581795,831074501,663975116,1870120319,377522686,416821271,52295810,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint764_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 764)) = tuple764_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((1425893823 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 764 column0 1425893823 (by rfl) cell0_764
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((2010581795 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 764 column1 2010581795 (by rfl) cell1_764
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((831074501 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 764 column2 831074501 (by rfl) cell2_764
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((663975116 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 764 column3 663975116 (by rfl) cell3_764
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((1870120319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 764 column4 1870120319 (by rfl) cell4_764
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((377522686 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 764 column5 377522686 (by rfl) cell5_764
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((416821271 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 764 column6 416821271 (by rfl) cell6_764
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((52295810 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 764 column7 52295810 (by rfl) cell7_764
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple784_10 : Fin 16 → F := fun i => (([1796237568,1862343136,1954463912,1190686266,364700025,46960257,671215600,1214723477,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint784_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 784)) = tuple784_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((0 : Nat) : F) = ((1796237568 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 784 column8 1796237568 (by rfl) cell8_784
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((0 : Nat) : F) = ((1862343136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 784 column9 1862343136 (by rfl) cell9_784
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((0 : Nat) : F) = ((1954463912 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 784 column10 1954463912 (by rfl) cell10_784
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((0 : Nat) : F) = ((1190686266 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 784 column11 1190686266 (by rfl) cell11_784
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((0 : Nat) : F) = ((364700025 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 784 column12 364700025 (by rfl) cell12_784
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((0 : Nat) : F) = ((46960257 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 784 column13 46960257 (by rfl) cell13_784
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((0 : Nat) : F) = ((671215600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 784 column14 671215600 (by rfl) cell14_784
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 784) + ((1051521018 : Nat) : F) = ((1214723477 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 784 column15 163202459 (by rfl) cell15_784)).trans
      (checked_offset 163202459 1051521018 1214723477 0 PTOP.Satisfier.OffsetCertificate.offset1)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple811_1 : Fin 16 → F := fun i => (([1910332091,1898909424,418261854,1770177496,1021421352,1040401609,2005154090,995345229,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint811_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 811)) = tuple811_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1910332091 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 811 column0 1910332091 (by rfl) cell0_811
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1898909424 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 811 column1 1898909424 (by rfl) cell1_811
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((418261854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 811 column2 418261854 (by rfl) cell2_811
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1770177496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 811 column3 1770177496 (by rfl) cell3_811
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1021421352 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 811 column4 1021421352 (by rfl) cell4_811
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1040401609 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 811 column5 1040401609 (by rfl) cell5_811
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((2005154090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 811 column6 2005154090 (by rfl) cell6_811
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((995345229 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 811 column7 995345229 (by rfl) cell7_811
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple828_1 : Fin 16 → F := fun i => (([1910332091,1898909424,418261854,1770177496,1021421352,1040401609,2005154090,995345229,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint828_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 828)) = tuple828_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1910332091 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 828 column0 1910332091 (by rfl) cell0_828
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1898909424 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 828 column1 1898909424 (by rfl) cell1_828
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((418261854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 828 column2 418261854 (by rfl) cell2_828
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1770177496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 828 column3 1770177496 (by rfl) cell3_828
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1021421352 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 828 column4 1021421352 (by rfl) cell4_828
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1040401609 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 828 column5 1040401609 (by rfl) cell5_828
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((2005154090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 828 column6 2005154090 (by rfl) cell6_828
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((995345229 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 828 column7 995345229 (by rfl) cell7_828
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple848_10 : Fin 16 → F := fun i => (([19381883,1308966873,251977766,474343397,2069732268,1863820229,152153379,665567443,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint848_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 848)) = tuple848_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((0 : Nat) : F) = ((19381883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 848 column8 19381883 (by rfl) cell8_848
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((0 : Nat) : F) = ((1308966873 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 848 column9 1308966873 (by rfl) cell9_848
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((0 : Nat) : F) = ((251977766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 848 column10 251977766 (by rfl) cell10_848
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((0 : Nat) : F) = ((474343397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 848 column11 474343397 (by rfl) cell11_848
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((0 : Nat) : F) = ((2069732268 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 848 column12 2069732268 (by rfl) cell12_848
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((0 : Nat) : F) = ((1863820229 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 848 column13 1863820229 (by rfl) cell13_848
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((0 : Nat) : F) = ((152153379 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 848 column14 152153379 (by rfl) cell14_848
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 848) + ((1051521018 : Nat) : F) = ((665567443 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 848 column15 1761530072 (by rfl) cell15_848)).trans
      (checked_offset 1761530072 1051521018 665567443 1 PTOP.Satisfier.OffsetCertificate.offset20)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple876_1 : Fin 16 → F := fun i => (([978224299,634958587,1360872818,1250496332,1477585937,903977067,3697979,1054902921,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint876_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 876)) = tuple876_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((978224299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 876 column0 978224299 (by rfl) cell0_876
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((634958587 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 876 column1 634958587 (by rfl) cell1_876
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((1360872818 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 876 column2 1360872818 (by rfl) cell2_876
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((1250496332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 876 column3 1250496332 (by rfl) cell3_876
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((1477585937 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 876 column4 1477585937 (by rfl) cell4_876
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((903977067 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 876 column5 903977067 (by rfl) cell5_876
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3697979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 876 column6 3697979 (by rfl) cell6_876
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((1054902921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 876 column7 1054902921 (by rfl) cell7_876
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple896_10 : Fin 16 → F := fun i => (([1854352920,832816870,700423213,741487172,893344836,836942247,40251976,1163553508,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint896_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 896)) = tuple896_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((1854352920 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 896 column8 1854352920 (by rfl) cell8_896
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((832816870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 896 column9 832816870 (by rfl) cell9_896
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((700423213 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 896 column10 700423213 (by rfl) cell10_896
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((741487172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 896 column11 741487172 (by rfl) cell11_896
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((893344836 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 896 column12 893344836 (by rfl) cell12_896
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((836942247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 896 column13 836942247 (by rfl) cell13_896
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((40251976 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 896 column14 40251976 (by rfl) cell14_896
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((1051521018 : Nat) : F) = ((1163553508 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 896 column15 112032490 (by rfl) cell15_896)).trans
      (checked_offset 112032490 1051521018 1163553508 0 PTOP.Satisfier.OffsetCertificate.offset0)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple914_1 : Fin 16 → F := fun i => (([2107025898,1273105680,2094769904,2086002999,1132711858,972348851,1527713673,606444593,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint914_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 914)) = tuple914_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((2107025898 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 914 column0 2107025898 (by rfl) cell0_914
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1273105680 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 914 column1 1273105680 (by rfl) cell1_914
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((2094769904 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 914 column2 2094769904 (by rfl) cell2_914
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((2086002999 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 914 column3 2086002999 (by rfl) cell3_914
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1132711858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 914 column4 1132711858 (by rfl) cell4_914
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((972348851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 914 column5 972348851 (by rfl) cell5_914
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1527713673 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 914 column6 1527713673 (by rfl) cell6_914
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((606444593 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 914 column7 606444593 (by rfl) cell7_914
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple918_13 : Fin 16 → F := fun i => (([312742190,588883887,1907714748,1732564171,1707830483,1567043554,1008426545,668706262,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint918_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 918)) = tuple918_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((312742190 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 918 column8 312742190 (by rfl) cell8_918
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((588883887 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 918 column9 588883887 (by rfl) cell9_918
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1907714748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 918 column10 1907714748 (by rfl) cell10_918
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1732564171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 918 column11 1732564171 (by rfl) cell11_918
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1707830483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 918 column12 1707830483 (by rfl) cell12_918
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1567043554 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 918 column13 1567043554 (by rfl) cell13_918
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1008426545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 918 column14 1008426545 (by rfl) cell14_918
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((668706262 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 918 column15 668706262 (by rfl) cell15_918
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple925_12 : Fin 16 → F := fun i => (([1765770168,1737406305,790834575,802308689,698415972,149179118,1321867729,2098002574,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint925_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 925)) = tuple925_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((1765770168 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 925 column1 1765770168 (by rfl) cell1_925
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((1737406305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 925 column2 1737406305 (by rfl) cell2_925
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((790834575 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 925 column3 790834575 (by rfl) cell3_925
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((802308689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 925 column4 802308689 (by rfl) cell4_925
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((698415972 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 925 column5 698415972 (by rfl) cell5_925
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((149179118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 925 column6 149179118 (by rfl) cell6_925
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((1321867729 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 925 column7 1321867729 (by rfl) cell7_925
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((2098002574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 925 column8 2098002574 (by rfl) cell8_925
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple930_1 : Fin 16 → F := fun i => (([1948557856,1294228766,1699382434,1367599669,528317851,66696510,141767171,1707695283,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint930_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 930)) = tuple930_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1948557856 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 930 column0 1948557856 (by rfl) cell0_930
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1294228766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 930 column1 1294228766 (by rfl) cell1_930
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1699382434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 930 column2 1699382434 (by rfl) cell2_930
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1367599669 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 930 column3 1367599669 (by rfl) cell3_930
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((528317851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 930 column4 528317851 (by rfl) cell4_930
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((66696510 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 930 column5 66696510 (by rfl) cell5_930
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((141767171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 930 column6 141767171 (by rfl) cell6_930
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1707695283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 930 column7 1707695283 (by rfl) cell7_930
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple934_13 : Fin 16 → F := fun i => (([1410054462,673771449,940847521,274330358,1719505495,1690439941,203201419,1855504616,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint934_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 934)) = tuple934_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1410054462 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 934 column8 1410054462 (by rfl) cell8_934
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((673771449 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 934 column9 673771449 (by rfl) cell9_934
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((940847521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 934 column10 940847521 (by rfl) cell10_934
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((274330358 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 934 column11 274330358 (by rfl) cell11_934
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1719505495 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 934 column12 1719505495 (by rfl) cell12_934
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1690439941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 934 column13 1690439941 (by rfl) cell13_934
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((203201419 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 934 column14 203201419 (by rfl) cell14_934
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1855504616 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 934 column15 1855504616 (by rfl) cell15_934
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple941_12 : Fin 16 → F := fun i => (([592491531,1921464589,415577383,95777553,455452348,1925943269,1538705082,507372338,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint941_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 941)) = tuple941_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((592491531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 941 column1 592491531 (by rfl) cell1_941
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1921464589 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 941 column2 1921464589 (by rfl) cell2_941
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((415577383 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 941 column3 415577383 (by rfl) cell3_941
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((95777553 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 941 column4 95777553 (by rfl) cell4_941
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((455452348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 941 column5 455452348 (by rfl) cell5_941
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1925943269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 941 column6 1925943269 (by rfl) cell6_941
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1538705082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 941 column7 1538705082 (by rfl) cell7_941
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((507372338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 941 column8 507372338 (by rfl) cell8_941
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple946_1 : Fin 16 → F := fun i => (([1495251117,1088250491,79909733,1081248760,1641162178,365806400,1142276319,1516585873,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint946_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 946)) = tuple946_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1495251117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 946 column0 1495251117 (by rfl) cell0_946
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1088250491 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 946 column1 1088250491 (by rfl) cell1_946
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((79909733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 946 column2 79909733 (by rfl) cell2_946
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1081248760 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 946 column3 1081248760 (by rfl) cell3_946
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1641162178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 946 column4 1641162178 (by rfl) cell4_946
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((365806400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 946 column5 365806400 (by rfl) cell5_946
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1142276319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 946 column6 1142276319 (by rfl) cell6_946
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1516585873 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 946 column7 1516585873 (by rfl) cell7_946
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple950_13 : Fin 16 → F := fun i => (([27092219,1272373356,998194489,1458413288,887470405,1204987730,864453460,553704718,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint950_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 950)) = tuple950_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((27092219 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 950 column8 27092219 (by rfl) cell8_950
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1272373356 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 950 column9 1272373356 (by rfl) cell9_950
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((998194489 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 950 column10 998194489 (by rfl) cell10_950
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1458413288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 950 column11 1458413288 (by rfl) cell11_950
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((887470405 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 950 column12 887470405 (by rfl) cell12_950
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1204987730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 950 column13 1204987730 (by rfl) cell13_950
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((864453460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 950 column14 864453460 (by rfl) cell14_950
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((553704718 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 950 column15 553704718 (by rfl) cell15_950
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple957_12 : Fin 16 → F := fun i => (([384250099,601891249,258656721,132823024,935675180,327166287,1331266249,344691755,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint957_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 957)) = tuple957_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((384250099 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 957 column1 384250099 (by rfl) cell1_957
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((601891249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 957 column2 601891249 (by rfl) cell2_957
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((258656721 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 957 column3 258656721 (by rfl) cell3_957
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((132823024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 957 column4 132823024 (by rfl) cell4_957
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((935675180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 957 column5 935675180 (by rfl) cell5_957
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((327166287 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 957 column6 327166287 (by rfl) cell6_957
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((1331266249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 957 column7 1331266249 (by rfl) cell7_957
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((344691755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 957 column8 344691755 (by rfl) cell8_957
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple962_1 : Fin 16 → F := fun i => (([605059433,1757498029,473613889,8930865,759060886,485967609,736749428,589346684,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint962_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 962)) = tuple962_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((605059433 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 962 column0 605059433 (by rfl) cell0_962
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1757498029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 962 column1 1757498029 (by rfl) cell1_962
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((473613889 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 962 column2 473613889 (by rfl) cell2_962
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((8930865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 962 column3 8930865 (by rfl) cell3_962
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((759060886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 962 column4 759060886 (by rfl) cell4_962
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((485967609 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 962 column5 485967609 (by rfl) cell5_962
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((736749428 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 962 column6 736749428 (by rfl) cell6_962
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((589346684 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 962 column7 589346684 (by rfl) cell7_962
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple966_13 : Fin 16 → F := fun i => (([2118470693,1706590589,2128512933,167263577,409542414,1323179656,1880070613,2053396184,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint966_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 966)) = tuple966_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2118470693 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 966 column8 2118470693 (by rfl) cell8_966
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1706590589 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 966 column9 1706590589 (by rfl) cell9_966
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2128512933 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 966 column10 2128512933 (by rfl) cell10_966
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((167263577 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 966 column11 167263577 (by rfl) cell11_966
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((409542414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 966 column12 409542414 (by rfl) cell12_966
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1323179656 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 966 column13 1323179656 (by rfl) cell13_966
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1880070613 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 966 column14 1880070613 (by rfl) cell14_966
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2053396184 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 966 column15 2053396184 (by rfl) cell15_966
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple973_12 : Fin 16 → F := fun i => (([2091794252,1834292291,479065882,1922024013,1674323865,1106377958,1492249410,1024981764,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint973_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 973)) = tuple973_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((2091794252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 973 column1 2091794252 (by rfl) cell1_973
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1834292291 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 973 column2 1834292291 (by rfl) cell2_973
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((479065882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 973 column3 479065882 (by rfl) cell3_973
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1922024013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 973 column4 1922024013 (by rfl) cell4_973
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1674323865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 973 column5 1674323865 (by rfl) cell5_973
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1106377958 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 973 column6 1106377958 (by rfl) cell6_973
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1492249410 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 973 column7 1492249410 (by rfl) cell7_973
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1024981764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 973 column8 1024981764 (by rfl) cell8_973
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple978_1 : Fin 16 → F := fun i => (([1632599050,814009507,386719984,1702395985,778869042,1923495975,701633443,1468231817,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint978_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 978)) = tuple978_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1632599050 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 978 column0 1632599050 (by rfl) cell0_978
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((814009507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 978 column1 814009507 (by rfl) cell1_978
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((386719984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 978 column2 386719984 (by rfl) cell2_978
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1702395985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 978 column3 1702395985 (by rfl) cell3_978
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((778869042 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 978 column4 778869042 (by rfl) cell4_978
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1923495975 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 978 column5 1923495975 (by rfl) cell5_978
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((701633443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 978 column6 701633443 (by rfl) cell6_978
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1468231817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 978 column7 1468231817 (by rfl) cell7_978
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple982_13 : Fin 16 → F := fun i => (([1127845264,662862400,84021756,995080286,1419670571,1966281459,837284626,2083375353,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint982_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 982)) = tuple982_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1127845264 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 982 column8 1127845264 (by rfl) cell8_982
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((662862400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 982 column9 662862400 (by rfl) cell9_982
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((84021756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 982 column10 84021756 (by rfl) cell10_982
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((995080286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 982 column11 995080286 (by rfl) cell11_982
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1419670571 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 982 column12 1419670571 (by rfl) cell12_982
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1966281459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 982 column13 1966281459 (by rfl) cell13_982
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((837284626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 982 column14 837284626 (by rfl) cell14_982
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2083375353 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 982 column15 2083375353 (by rfl) cell15_982
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple989_12 : Fin 16 → F := fun i => (([362652883,2086199858,582538073,796688083,2048509397,1975126960,292034207,1095615407,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint989_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 989)) = tuple989_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((362652883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 989 column1 362652883 (by rfl) cell1_989
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((2086199858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 989 column2 2086199858 (by rfl) cell2_989
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((582538073 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 989 column3 582538073 (by rfl) cell3_989
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((796688083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 989 column4 796688083 (by rfl) cell4_989
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((2048509397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 989 column5 2048509397 (by rfl) cell5_989
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((1975126960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 989 column6 1975126960 (by rfl) cell6_989
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((292034207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 989 column7 292034207 (by rfl) cell7_989
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((1095615407 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 989 column8 1095615407 (by rfl) cell8_989
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple994_1 : Fin 16 → F := fun i => (([1530263730,1404482037,1357464360,652553144,970321978,1354118482,2001292083,1167115474,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint994_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 994)) = tuple994_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1530263730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 994 column0 1530263730 (by rfl) cell0_994
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1404482037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 994 column1 1404482037 (by rfl) cell1_994
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1357464360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 994 column2 1357464360 (by rfl) cell2_994
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((652553144 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 994 column3 652553144 (by rfl) cell3_994
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((970321978 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 994 column4 970321978 (by rfl) cell4_994
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1354118482 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 994 column5 1354118482 (by rfl) cell5_994
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2001292083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 994 column6 2001292083 (by rfl) cell6_994
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1167115474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 994 column7 1167115474 (by rfl) cell7_994
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple998_13 : Fin 16 → F := fun i => (([1016236836,1430805453,1549710318,188632746,399327951,1826300713,789888728,993460750,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint998_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 998)) = tuple998_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1016236836 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 998 column8 1016236836 (by rfl) cell8_998
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1430805453 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 998 column9 1430805453 (by rfl) cell9_998
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1549710318 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 998 column10 1549710318 (by rfl) cell10_998
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((188632746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 998 column11 188632746 (by rfl) cell11_998
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((399327951 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 998 column12 399327951 (by rfl) cell12_998
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1826300713 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 998 column13 1826300713 (by rfl) cell13_998
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((789888728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 998 column14 789888728 (by rfl) cell14_998
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((993460750 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 998 column15 993460750 (by rfl) cell15_998
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1005_12 : Fin 16 → F := fun i => (([793058632,336400000,1339364768,1297710693,2134882746,1374262145,2018324474,1223758479,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1005_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1005)) = tuple1005_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((793058632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1005 column1 793058632 (by rfl) cell1_1005
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((336400000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1005 column2 336400000 (by rfl) cell2_1005
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1339364768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1005 column3 1339364768 (by rfl) cell3_1005
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1297710693 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1005 column4 1297710693 (by rfl) cell4_1005
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((2134882746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1005 column5 2134882746 (by rfl) cell5_1005
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1374262145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1005 column6 1374262145 (by rfl) cell6_1005
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((2018324474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1005 column7 2018324474 (by rfl) cell7_1005
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1223758479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1005 column8 1223758479 (by rfl) cell8_1005
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1010_7 : Fin 16 → F := fun i => (([50000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1010_7 :
    R0P.copyPatternTuple (R0P.copyPatterns 7)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1010)) = tuple1010_7 := by
  funext i
  fin_cases i
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1010) + ((0 : Nat) : F) = ((50000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1010 column10 50000 (by rfl) cell10_1010
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1014_9 : Fin 16 → F := fun i => (([50000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1014_9 :
    R0P.copyPatternTuple (R0P.copyPatterns 9)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1014)) = tuple1014_9 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1014) + ((0 : Nat) : F) = ((50000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1014 column2 50000 (by rfl) cell2_1014
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1017_11 : Fin 16 → F := fun i => (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1017_11 :
    R0P.copyPatternTuple (R0P.copyPatterns 11)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1017)) = tuple1017_11 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1017 column2 0 (by rfl) cell2_1017
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1017 column3 0 (by rfl) cell3_1017
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1017 column4 0 (by rfl) cell4_1017
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1017 column5 0 (by rfl) cell5_1017
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1017 column6 0 (by rfl) cell6_1017
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1017 column7 0 (by rfl) cell7_1017
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1017 column8 0 (by rfl) cell8_1017
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1017 column9 0 (by rfl) cell9_1017
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

end PTOP.Satisfier.CopyReadback
end
