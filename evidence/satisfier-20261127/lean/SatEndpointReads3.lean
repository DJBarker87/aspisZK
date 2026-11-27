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

def tuple28_1 : Fin 16 → F := fun i => (([1486807216,1467982248,80349639,1192110506,1634615995,1246489663,1034489029,2134040966,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint28_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 28)) = tuple28_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1486807216 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 28 column0 1486807216 (by rfl) cell0_28
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1467982248 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 28 column1 1467982248 (by rfl) cell1_28
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((80349639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 28 column2 80349639 (by rfl) cell2_28
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1192110506 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 28 column3 1192110506 (by rfl) cell3_28
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1634615995 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 28 column4 1634615995 (by rfl) cell4_28
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1246489663 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 28 column5 1246489663 (by rfl) cell5_28
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((1034489029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 28 column6 1034489029 (by rfl) cell6_28
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 28) + ((0 : Nat) : F) = ((2134040966 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 28 column7 2134040966 (by rfl) cell7_28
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

def tuple44_6 : Fin 16 → F := fun i => (([1000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint44_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 44)) = tuple44_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((1000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 44 column0 1000 (by rfl) cell0_44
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

def tuple64_10 : Fin 16 → F := fun i => (([901,918,935,952,969,986,1003,1020,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint64_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 64)) = tuple64_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((901 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 64 column8 901 (by rfl) cell8_64
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((918 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 64 column9 918 (by rfl) cell9_64
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((935 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 64 column10 935 (by rfl) cell10_64
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((952 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 64 column11 952 (by rfl) cell11_64
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((969 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 64 column12 969 (by rfl) cell12_64
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((986 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 64 column13 986 (by rfl) cell13_64
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((0 : Nat) : F) = ((1003 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 64 column14 1003 (by rfl) cell14_64
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 64) + ((1051521018 : Nat) : F) = ((1020 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 64 column15 1095963649 (by rfl) cell15_64)).trans
      (checked_offset 1095963649 1051521018 1020 1 PTOP.Satisfier.OffsetCertificate.offset18)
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

def tuple91_1 : Fin 16 → F := fun i => (([1292573235,1255372443,1043307233,1891352131,920017154,1033317521,170537605,505604950,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint91_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 91)) = tuple91_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((1292573235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 91 column0 1292573235 (by rfl) cell0_91
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((1255372443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 91 column1 1255372443 (by rfl) cell1_91
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((1043307233 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 91 column2 1043307233 (by rfl) cell2_91
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((1891352131 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 91 column3 1891352131 (by rfl) cell3_91
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((920017154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 91 column4 920017154 (by rfl) cell4_91
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((1033317521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 91 column5 1033317521 (by rfl) cell5_91
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((170537605 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 91 column6 170537605 (by rfl) cell6_91
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 91) + ((0 : Nat) : F) = ((505604950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 91 column7 505604950 (by rfl) cell7_91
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

def tuple108_1 : Fin 16 → F := fun i => (([1292573235,1255372443,1043307233,1891352131,920017154,1033317521,170537605,505604950,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint108_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 108)) = tuple108_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((1292573235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 108 column0 1292573235 (by rfl) cell0_108
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((1255372443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 108 column1 1255372443 (by rfl) cell1_108
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((1043307233 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 108 column2 1043307233 (by rfl) cell2_108
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((1891352131 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 108 column3 1891352131 (by rfl) cell3_108
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((920017154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 108 column4 920017154 (by rfl) cell4_108
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((1033317521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 108 column5 1033317521 (by rfl) cell5_108
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((170537605 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 108 column6 170537605 (by rfl) cell6_108
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 108) + ((0 : Nat) : F) = ((505604950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 108 column7 505604950 (by rfl) cell7_108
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

def tuple128_10 : Fin 16 → F := fun i => (([2061,2078,2095,2112,2129,2146,2163,2180,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint128_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 128)) = tuple128_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2061 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 128 column8 2061 (by rfl) cell8_128
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 128 column9 2078 (by rfl) cell9_128
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 128 column10 2095 (by rfl) cell10_128
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2112 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 128 column11 2112 (by rfl) cell11_128
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2129 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 128 column12 2129 (by rfl) cell12_128
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2146 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 128 column13 2146 (by rfl) cell13_128
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((0 : Nat) : F) = ((2163 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 128 column14 2163 (by rfl) cell14_128
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 128) + ((1051521018 : Nat) : F) = ((2180 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 128 column15 1095964809 (by rfl) cell15_128)).trans
      (checked_offset 1095964809 1051521018 2180 1 PTOP.Satisfier.OffsetCertificate.offset21)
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

def tuple155_1 : Fin 16 → F := fun i => (([439700881,730194574,1601626633,1478607356,953523754,1749099081,333248178,1763090787,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint155_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 155)) = tuple155_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((439700881 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 155 column0 439700881 (by rfl) cell0_155
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((730194574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 155 column1 730194574 (by rfl) cell1_155
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1601626633 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 155 column2 1601626633 (by rfl) cell2_155
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1478607356 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 155 column3 1478607356 (by rfl) cell3_155
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((953523754 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 155 column4 953523754 (by rfl) cell4_155
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1749099081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 155 column5 1749099081 (by rfl) cell5_155
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((333248178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 155 column6 333248178 (by rfl) cell6_155
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 155) + ((0 : Nat) : F) = ((1763090787 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 155 column7 1763090787 (by rfl) cell7_155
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

def tuple172_1 : Fin 16 → F := fun i => (([2101,2118,2135,2152,2169,2186,2203,2220,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint172_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 172)) = tuple172_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 172 column0 2101 (by rfl) cell0_172
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 172 column1 2118 (by rfl) cell1_172
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 172 column2 2135 (by rfl) cell2_172
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2152 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 172 column3 2152 (by rfl) cell3_172
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 172 column4 2169 (by rfl) cell4_172
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2186 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 172 column5 2186 (by rfl) cell5_172
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2203 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 172 column6 2203 (by rfl) cell6_172
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 172) + ((0 : Nat) : F) = ((2220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 172 column7 2220 (by rfl) cell7_172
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

def tuple192_10 : Fin 16 → F := fun i => (([2141,2158,2175,2192,2209,2226,2243,2260,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint192_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 192)) = tuple192_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((2141 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 192 column8 2141 (by rfl) cell8_192
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((2158 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 192 column9 2158 (by rfl) cell9_192
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((2175 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 192 column10 2175 (by rfl) cell10_192
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((2192 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 192 column11 2192 (by rfl) cell11_192
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((2209 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 192 column12 2209 (by rfl) cell12_192
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((2226 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 192 column13 2226 (by rfl) cell13_192
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((0 : Nat) : F) = ((2243 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 192 column14 2243 (by rfl) cell14_192
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 192) + ((1051521018 : Nat) : F) = ((2260 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 192 column15 1095964889 (by rfl) cell15_192)).trans
      (checked_offset 1095964889 1051521018 2260 1 PTOP.Satisfier.OffsetCertificate.offset24)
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

def tuple219_1 : Fin 16 → F := fun i => (([1563279367,1990384079,1317503545,1053962530,1761249440,14780773,549276084,1614233662,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint219_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 219)) = tuple219_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1563279367 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 219 column0 1563279367 (by rfl) cell0_219
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1990384079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 219 column1 1990384079 (by rfl) cell1_219
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1317503545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 219 column2 1317503545 (by rfl) cell2_219
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1053962530 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 219 column3 1053962530 (by rfl) cell3_219
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1761249440 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 219 column4 1761249440 (by rfl) cell4_219
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((14780773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 219 column5 14780773 (by rfl) cell5_219
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((549276084 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 219 column6 549276084 (by rfl) cell6_219
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 219) + ((0 : Nat) : F) = ((1614233662 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 219 column7 1614233662 (by rfl) cell7_219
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

def tuple236_1 : Fin 16 → F := fun i => (([2181,2198,2215,2232,2249,2266,2283,2300,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint236_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 236)) = tuple236_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2181 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 236 column0 2181 (by rfl) cell0_236
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2198 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 236 column1 2198 (by rfl) cell1_236
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2215 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 236 column2 2215 (by rfl) cell2_236
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2232 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 236 column3 2232 (by rfl) cell3_236
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 236 column4 2249 (by rfl) cell4_236
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2266 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 236 column5 2266 (by rfl) cell5_236
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 236 column6 2283 (by rfl) cell6_236
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 236) + ((0 : Nat) : F) = ((2300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 236 column7 2300 (by rfl) cell7_236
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

def tuple256_10 : Fin 16 → F := fun i => (([2221,2238,2255,2272,2289,2306,2323,2340,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint256_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 256)) = tuple256_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((2221 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 256 column8 2221 (by rfl) cell8_256
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((2238 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 256 column9 2238 (by rfl) cell9_256
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((2255 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 256 column10 2255 (by rfl) cell10_256
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((2272 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 256 column11 2272 (by rfl) cell11_256
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((2289 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 256 column12 2289 (by rfl) cell12_256
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((2306 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 256 column13 2306 (by rfl) cell13_256
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((0 : Nat) : F) = ((2323 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 256 column14 2323 (by rfl) cell14_256
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 256) + ((1051521018 : Nat) : F) = ((2340 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 256 column15 1095964969 (by rfl) cell15_256)).trans
      (checked_offset 1095964969 1051521018 2340 1 PTOP.Satisfier.OffsetCertificate.offset26)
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

def tuple283_1 : Fin 16 → F := fun i => (([1675309617,1189999060,110604265,1111112896,1601727123,1630516452,660958964,1526316434,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint283_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 283)) = tuple283_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1675309617 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 283 column0 1675309617 (by rfl) cell0_283
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1189999060 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 283 column1 1189999060 (by rfl) cell1_283
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((110604265 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 283 column2 110604265 (by rfl) cell2_283
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1111112896 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 283 column3 1111112896 (by rfl) cell3_283
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1601727123 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 283 column4 1601727123 (by rfl) cell4_283
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1630516452 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 283 column5 1630516452 (by rfl) cell5_283
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((660958964 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 283 column6 660958964 (by rfl) cell6_283
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 283) + ((0 : Nat) : F) = ((1526316434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 283 column7 1526316434 (by rfl) cell7_283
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

def tuple300_1 : Fin 16 → F := fun i => (([1675309617,1189999060,110604265,1111112896,1601727123,1630516452,660958964,1526316434,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint300_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 300)) = tuple300_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1675309617 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 300 column0 1675309617 (by rfl) cell0_300
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1189999060 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 300 column1 1189999060 (by rfl) cell1_300
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((110604265 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 300 column2 110604265 (by rfl) cell2_300
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1111112896 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 300 column3 1111112896 (by rfl) cell3_300
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1601727123 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 300 column4 1601727123 (by rfl) cell4_300
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1630516452 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 300 column5 1630516452 (by rfl) cell5_300
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((660958964 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 300 column6 660958964 (by rfl) cell6_300
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 300) + ((0 : Nat) : F) = ((1526316434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 300 column7 1526316434 (by rfl) cell7_300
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

def tuple320_10 : Fin 16 → F := fun i => (([2301,2318,2335,2352,2369,2386,2403,2420,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint320_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 320)) = tuple320_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((2301 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 320 column8 2301 (by rfl) cell8_320
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((2318 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 320 column9 2318 (by rfl) cell9_320
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((2335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 320 column10 2335 (by rfl) cell10_320
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((2352 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 320 column11 2352 (by rfl) cell11_320
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((2369 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 320 column12 2369 (by rfl) cell12_320
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((2386 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 320 column13 2386 (by rfl) cell13_320
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((0 : Nat) : F) = ((2403 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 320 column14 2403 (by rfl) cell14_320
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 320) + ((1051521018 : Nat) : F) = ((2420 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 320 column15 1095965049 (by rfl) cell15_320)).trans
      (checked_offset 1095965049 1051521018 2420 1 PTOP.Satisfier.OffsetCertificate.offset29)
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

def tuple347_1 : Fin 16 → F := fun i => (([2136837586,679543585,225002526,1101048270,2134488188,1020968422,1342497638,1907691591,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint347_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 347)) = tuple347_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((2136837586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 347 column0 2136837586 (by rfl) cell0_347
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((679543585 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 347 column1 679543585 (by rfl) cell1_347
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((225002526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 347 column2 225002526 (by rfl) cell2_347
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((1101048270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 347 column3 1101048270 (by rfl) cell3_347
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((2134488188 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 347 column4 2134488188 (by rfl) cell4_347
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((1020968422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 347 column5 1020968422 (by rfl) cell5_347
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((1342497638 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 347 column6 1342497638 (by rfl) cell6_347
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 347) + ((0 : Nat) : F) = ((1907691591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 347 column7 1907691591 (by rfl) cell7_347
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

def tuple364_1 : Fin 16 → F := fun i => (([2136837586,679543585,225002526,1101048270,2134488188,1020968422,1342497638,1907691591,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint364_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 364)) = tuple364_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((2136837586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 364 column0 2136837586 (by rfl) cell0_364
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((679543585 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 364 column1 679543585 (by rfl) cell1_364
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((225002526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 364 column2 225002526 (by rfl) cell2_364
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((1101048270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 364 column3 1101048270 (by rfl) cell3_364
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((2134488188 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 364 column4 2134488188 (by rfl) cell4_364
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((1020968422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 364 column5 1020968422 (by rfl) cell5_364
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((1342497638 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 364 column6 1342497638 (by rfl) cell6_364
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 364) + ((0 : Nat) : F) = ((1907691591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 364 column7 1907691591 (by rfl) cell7_364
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

def tuple384_10 : Fin 16 → F := fun i => (([2381,2398,2415,2432,2449,2466,2483,2500,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint384_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 384)) = tuple384_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2381 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 384 column8 2381 (by rfl) cell8_384
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2398 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 384 column9 2398 (by rfl) cell9_384
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2415 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 384 column10 2415 (by rfl) cell10_384
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2432 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 384 column11 2432 (by rfl) cell11_384
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2449 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 384 column12 2449 (by rfl) cell12_384
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2466 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 384 column13 2466 (by rfl) cell13_384
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((0 : Nat) : F) = ((2483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 384 column14 2483 (by rfl) cell14_384
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 384) + ((1051521018 : Nat) : F) = ((2500 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 384 column15 1095965129 (by rfl) cell15_384)).trans
      (checked_offset 1095965129 1051521018 2500 1 PTOP.Satisfier.OffsetCertificate.offset31)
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

def tuple412_1 : Fin 16 → F := fun i => (([11,28,45,62,79,96,113,130,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint412_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 412)) = tuple412_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((11 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 412 column0 11 (by rfl) cell0_412
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((28 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 412 column1 28 (by rfl) cell1_412
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((45 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 412 column2 45 (by rfl) cell2_412
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((62 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 412 column3 62 (by rfl) cell3_412
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((79 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 412 column4 79 (by rfl) cell4_412
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((96 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 412 column5 96 (by rfl) cell5_412
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((113 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 412 column6 113 (by rfl) cell6_412
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 412) + ((0 : Nat) : F) = ((130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 412 column7 130 (by rfl) cell7_412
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

def tuple443_0 : Fin 16 → F := fun i => (([2142349696,632952015,243019942,1561436836,1020436789,55227704,1354638029,1231398462,1220349109,1514487249,1716044202,1422215276,1882740077,110355981,222565438,2035926413] : List Nat).getD i.val 0 : F)
theorem endpoint443_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 443)) = tuple443_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((2142349696 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 443 column0 2142349696 (by rfl) cell0_443
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((632952015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 443 column1 632952015 (by rfl) cell1_443
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((243019942 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 443 column2 243019942 (by rfl) cell2_443
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1561436836 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 443 column3 1561436836 (by rfl) cell3_443
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1020436789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 443 column4 1020436789 (by rfl) cell4_443
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((55227704 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 443 column5 55227704 (by rfl) cell5_443
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1354638029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 443 column6 1354638029 (by rfl) cell6_443
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1231398462 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 443 column7 1231398462 (by rfl) cell7_443
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1220349109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 443 column8 1220349109 (by rfl) cell8_443
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1514487249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 443 column9 1514487249 (by rfl) cell9_443
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1716044202 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 443 column10 1716044202 (by rfl) cell10_443
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1422215276 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 443 column11 1422215276 (by rfl) cell11_443
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((1882740077 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 443 column12 1882740077 (by rfl) cell12_443
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((110355981 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 443 column13 110355981 (by rfl) cell13_443
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((222565438 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 443 column14 222565438 (by rfl) cell14_443
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 443) + ((0 : Nat) : F) = ((2035926413 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 443 column15 2035926413 (by rfl) cell15_443

def tuple464_0 : Fin 16 → F := fun i => (([1903829569,618779166,556906812,259396479,539478308,142391747,1992553365,1853663224,1316773122,1614898217,1905284984,1356359869,1790887941,767284748,2017931058,665659179] : List Nat).getD i.val 0 : F)
theorem endpoint464_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 464)) = tuple464_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1903829569 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 464 column0 1903829569 (by rfl) cell0_464
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((618779166 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 464 column1 618779166 (by rfl) cell1_464
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((556906812 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 464 column2 556906812 (by rfl) cell2_464
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((259396479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 464 column3 259396479 (by rfl) cell3_464
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((539478308 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 464 column4 539478308 (by rfl) cell4_464
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((142391747 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 464 column5 142391747 (by rfl) cell5_464
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1992553365 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 464 column6 1992553365 (by rfl) cell6_464
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1853663224 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 464 column7 1853663224 (by rfl) cell7_464
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1316773122 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 464 column8 1316773122 (by rfl) cell8_464
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1614898217 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 464 column9 1614898217 (by rfl) cell9_464
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1905284984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 464 column10 1905284984 (by rfl) cell10_464
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1356359869 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 464 column11 1356359869 (by rfl) cell11_464
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((1790887941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 464 column12 1790887941 (by rfl) cell12_464
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((767284748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 464 column13 767284748 (by rfl) cell13_464
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((2017931058 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 464 column14 2017931058 (by rfl) cell14_464
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 464) + ((0 : Nat) : F) = ((665659179 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 464 column15 665659179 (by rfl) cell15_464

def tuple507_0 : Fin 16 → F := fun i => (([610922330,126079099,1982917466,933735870,584773491,1304060905,1184384122,1101204160,1241709131,291159182,1920935269,477452604,517989461,1708406445,652837039,1855831084] : List Nat).getD i.val 0 : F)
theorem endpoint507_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 507)) = tuple507_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((610922330 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 507 column0 610922330 (by rfl) cell0_507
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((126079099 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 507 column1 126079099 (by rfl) cell1_507
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1982917466 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 507 column2 1982917466 (by rfl) cell2_507
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((933735870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 507 column3 933735870 (by rfl) cell3_507
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((584773491 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 507 column4 584773491 (by rfl) cell4_507
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1304060905 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 507 column5 1304060905 (by rfl) cell5_507
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1184384122 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 507 column6 1184384122 (by rfl) cell6_507
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1101204160 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 507 column7 1101204160 (by rfl) cell7_507
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1241709131 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 507 column8 1241709131 (by rfl) cell8_507
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((291159182 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 507 column9 291159182 (by rfl) cell9_507
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1920935269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 507 column10 1920935269 (by rfl) cell10_507
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((477452604 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 507 column11 477452604 (by rfl) cell11_507
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((517989461 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 507 column12 517989461 (by rfl) cell12_507
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1708406445 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 507 column13 1708406445 (by rfl) cell13_507
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((652837039 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 507 column14 652837039 (by rfl) cell14_507
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 507) + ((0 : Nat) : F) = ((1855831084 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 507 column15 1855831084 (by rfl) cell15_507

def tuple528_10 : Fin 16 → F := fun i => (([109581603,2018382657,1175266929,551563770,389056008,563172097,1431420963,351017421,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint528_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 528)) = tuple528_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((109581603 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 528 column8 109581603 (by rfl) cell8_528
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((2018382657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 528 column9 2018382657 (by rfl) cell9_528
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((1175266929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 528 column10 1175266929 (by rfl) cell10_528
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((551563770 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 528 column11 551563770 (by rfl) cell11_528
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((389056008 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 528 column12 389056008 (by rfl) cell12_528
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((563172097 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 528 column13 563172097 (by rfl) cell13_528
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((0 : Nat) : F) = ((1431420963 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 528 column14 1431420963 (by rfl) cell14_528
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 528) + ((1051521018 : Nat) : F) = ((351017421 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 528 column15 1446980050 (by rfl) cell15_528)).trans
      (checked_offset 1446980050 1051521018 351017421 1 PTOP.Satisfier.OffsetCertificate.offset35)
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

def tuple555_1 : Fin 16 → F := fun i => (([1939205616,641788683,1281268521,866499727,385183050,1408789791,1189739305,569851020,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint555_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 555)) = tuple555_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1939205616 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 555 column0 1939205616 (by rfl) cell0_555
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((641788683 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 555 column1 641788683 (by rfl) cell1_555
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1281268521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 555 column2 1281268521 (by rfl) cell2_555
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((866499727 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 555 column3 866499727 (by rfl) cell3_555
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((385183050 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 555 column4 385183050 (by rfl) cell4_555
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1408789791 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 555 column5 1408789791 (by rfl) cell5_555
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((1189739305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 555 column6 1189739305 (by rfl) cell6_555
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 555) + ((0 : Nat) : F) = ((569851020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 555 column7 569851020 (by rfl) cell7_555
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

def tuple572_1 : Fin 16 → F := fun i => (([1939205616,641788683,1281268521,866499727,385183050,1408789791,1189739305,569851020,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint572_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 572)) = tuple572_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1939205616 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 572 column0 1939205616 (by rfl) cell0_572
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((641788683 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 572 column1 641788683 (by rfl) cell1_572
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1281268521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 572 column2 1281268521 (by rfl) cell2_572
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((866499727 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 572 column3 866499727 (by rfl) cell3_572
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((385183050 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 572 column4 385183050 (by rfl) cell4_572
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1408789791 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 572 column5 1408789791 (by rfl) cell5_572
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((1189739305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 572 column6 1189739305 (by rfl) cell6_572
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 572) + ((0 : Nat) : F) = ((569851020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 572 column7 569851020 (by rfl) cell7_572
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

def tuple592_10 : Fin 16 → F := fun i => (([1057897051,1132946363,794377079,1971564389,1255722275,926653737,2031728153,2024887573,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint592_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 592)) = tuple592_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((1057897051 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 592 column8 1057897051 (by rfl) cell8_592
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((1132946363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 592 column9 1132946363 (by rfl) cell9_592
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((794377079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 592 column10 794377079 (by rfl) cell10_592
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((1971564389 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 592 column11 1971564389 (by rfl) cell11_592
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((1255722275 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 592 column12 1255722275 (by rfl) cell12_592
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((926653737 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 592 column13 926653737 (by rfl) cell13_592
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((0 : Nat) : F) = ((2031728153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 592 column14 2031728153 (by rfl) cell14_592
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 592) + ((1051521018 : Nat) : F) = ((2024887573 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 592 column15 973366555 (by rfl) cell15_592)).trans
      (checked_offset 973366555 1051521018 2024887573 0 PTOP.Satisfier.OffsetCertificate.offset15)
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

def tuple619_1 : Fin 16 → F := fun i => (([1736209514,234715035,487763438,1135092556,1921147183,568436335,1137697966,357096408,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint619_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 619)) = tuple619_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1736209514 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 619 column0 1736209514 (by rfl) cell0_619
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((234715035 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 619 column1 234715035 (by rfl) cell1_619
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((487763438 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 619 column2 487763438 (by rfl) cell2_619
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1135092556 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 619 column3 1135092556 (by rfl) cell3_619
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1921147183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 619 column4 1921147183 (by rfl) cell4_619
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((568436335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 619 column5 568436335 (by rfl) cell5_619
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((1137697966 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 619 column6 1137697966 (by rfl) cell6_619
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 619) + ((0 : Nat) : F) = ((357096408 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 619 column7 357096408 (by rfl) cell7_619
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

def tuple636_1 : Fin 16 → F := fun i => (([1736209514,234715035,487763438,1135092556,1921147183,568436335,1137697966,357096408,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint636_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 636)) = tuple636_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1736209514 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 636 column0 1736209514 (by rfl) cell0_636
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((234715035 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 636 column1 234715035 (by rfl) cell1_636
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((487763438 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 636 column2 487763438 (by rfl) cell2_636
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1135092556 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 636 column3 1135092556 (by rfl) cell3_636
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1921147183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 636 column4 1921147183 (by rfl) cell4_636
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((568436335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 636 column5 568436335 (by rfl) cell5_636
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((1137697966 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 636 column6 1137697966 (by rfl) cell6_636
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 636) + ((0 : Nat) : F) = ((357096408 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 636 column7 357096408 (by rfl) cell7_636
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
      (checked_offset 1807663260 1051521018 711700631 1 PTOP.Satisfier.OffsetCertificate.offset41)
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

def tuple683_1 : Fin 16 → F := fun i => (([210048012,966687588,869731705,823470673,703197799,1759368079,456367603,772376783,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint683_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 683)) = tuple683_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((210048012 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 683 column0 210048012 (by rfl) cell0_683
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((966687588 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 683 column1 966687588 (by rfl) cell1_683
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((869731705 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 683 column2 869731705 (by rfl) cell2_683
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((823470673 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 683 column3 823470673 (by rfl) cell3_683
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((703197799 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 683 column4 703197799 (by rfl) cell4_683
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((1759368079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 683 column5 1759368079 (by rfl) cell5_683
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((456367603 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 683 column6 456367603 (by rfl) cell6_683
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 683) + ((0 : Nat) : F) = ((772376783 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 683 column7 772376783 (by rfl) cell7_683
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

def tuple700_1 : Fin 16 → F := fun i => (([210048012,966687588,869731705,823470673,703197799,1759368079,456367603,772376783,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint700_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 700)) = tuple700_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((210048012 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 700 column0 210048012 (by rfl) cell0_700
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((966687588 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 700 column1 966687588 (by rfl) cell1_700
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((869731705 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 700 column2 869731705 (by rfl) cell2_700
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((823470673 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 700 column3 823470673 (by rfl) cell3_700
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((703197799 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 700 column4 703197799 (by rfl) cell4_700
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((1759368079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 700 column5 1759368079 (by rfl) cell5_700
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((456367603 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 700 column6 456367603 (by rfl) cell6_700
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 700) + ((0 : Nat) : F) = ((772376783 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 700 column7 772376783 (by rfl) cell7_700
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
      (checked_offset 228521044 1051521018 1280042062 0 PTOP.Satisfier.OffsetCertificate.offset4)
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

def tuple747_1 : Fin 16 → F := fun i => (([1310587138,1547028228,724201667,460418645,1935078033,56710135,329156384,480377036,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint747_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 747)) = tuple747_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((1310587138 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 747 column0 1310587138 (by rfl) cell0_747
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((1547028228 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 747 column1 1547028228 (by rfl) cell1_747
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((724201667 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 747 column2 724201667 (by rfl) cell2_747
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((460418645 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 747 column3 460418645 (by rfl) cell3_747
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((1935078033 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 747 column4 1935078033 (by rfl) cell4_747
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((56710135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 747 column5 56710135 (by rfl) cell5_747
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((329156384 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 747 column6 329156384 (by rfl) cell6_747
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 747) + ((0 : Nat) : F) = ((480377036 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 747 column7 480377036 (by rfl) cell7_747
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

def tuple764_1 : Fin 16 → F := fun i => (([1310587138,1547028228,724201667,460418645,1935078033,56710135,329156384,480377036,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint764_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 764)) = tuple764_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((1310587138 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 764 column0 1310587138 (by rfl) cell0_764
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((1547028228 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 764 column1 1547028228 (by rfl) cell1_764
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((724201667 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 764 column2 724201667 (by rfl) cell2_764
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((460418645 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 764 column3 460418645 (by rfl) cell3_764
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((1935078033 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 764 column4 1935078033 (by rfl) cell4_764
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((56710135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 764 column5 56710135 (by rfl) cell5_764
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((329156384 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 764 column6 329156384 (by rfl) cell6_764
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 764) + ((0 : Nat) : F) = ((480377036 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 764 column7 480377036 (by rfl) cell7_764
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
      (checked_offset 163202459 1051521018 1214723477 0 PTOP.Satisfier.OffsetCertificate.offset3)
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

def tuple811_1 : Fin 16 → F := fun i => (([295651292,1528951695,967845926,1002855730,1691775382,1825776613,369526834,1655898863,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint811_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 811)) = tuple811_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((295651292 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 811 column0 295651292 (by rfl) cell0_811
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1528951695 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 811 column1 1528951695 (by rfl) cell1_811
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((967845926 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 811 column2 967845926 (by rfl) cell2_811
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1002855730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 811 column3 1002855730 (by rfl) cell3_811
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1691775382 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 811 column4 1691775382 (by rfl) cell4_811
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1825776613 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 811 column5 1825776613 (by rfl) cell5_811
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((369526834 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 811 column6 369526834 (by rfl) cell6_811
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 811) + ((0 : Nat) : F) = ((1655898863 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 811 column7 1655898863 (by rfl) cell7_811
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

def tuple828_1 : Fin 16 → F := fun i => (([295651292,1528951695,967845926,1002855730,1691775382,1825776613,369526834,1655898863,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint828_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 828)) = tuple828_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((295651292 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 828 column0 295651292 (by rfl) cell0_828
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1528951695 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 828 column1 1528951695 (by rfl) cell1_828
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((967845926 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 828 column2 967845926 (by rfl) cell2_828
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1002855730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 828 column3 1002855730 (by rfl) cell3_828
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1691775382 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 828 column4 1691775382 (by rfl) cell4_828
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1825776613 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 828 column5 1825776613 (by rfl) cell5_828
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((369526834 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 828 column6 369526834 (by rfl) cell6_828
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 828) + ((0 : Nat) : F) = ((1655898863 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 828 column7 1655898863 (by rfl) cell7_828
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
      (checked_offset 1761530072 1051521018 665567443 1 PTOP.Satisfier.OffsetCertificate.offset40)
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

def tuple876_1 : Fin 16 → F := fun i => (([3001,3018,3035,3052,3069,3086,3103,3120,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint876_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 876)) = tuple876_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 876 column0 3001 (by rfl) cell0_876
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3018 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 876 column1 3018 (by rfl) cell1_876
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3035 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 876 column2 3035 (by rfl) cell2_876
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3052 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 876 column3 3052 (by rfl) cell3_876
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3069 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 876 column4 3069 (by rfl) cell4_876
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3086 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 876 column5 3086 (by rfl) cell5_876
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3103 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 876 column6 3103 (by rfl) cell6_876
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 876) + ((0 : Nat) : F) = ((3120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 876 column7 3120 (by rfl) cell7_876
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

def tuple896_10 : Fin 16 → F := fun i => (([407525056,1458948676,1930040251,1044760048,961029422,441494278,1982425121,1368876468,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint896_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 896)) = tuple896_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((407525056 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 896 column8 407525056 (by rfl) cell8_896
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((1458948676 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 896 column9 1458948676 (by rfl) cell9_896
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((1930040251 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 896 column10 1930040251 (by rfl) cell10_896
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((1044760048 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 896 column11 1044760048 (by rfl) cell11_896
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((961029422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 896 column12 961029422 (by rfl) cell12_896
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((441494278 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 896 column13 441494278 (by rfl) cell13_896
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((0 : Nat) : F) = ((1982425121 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 896 column14 1982425121 (by rfl) cell14_896
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 896) + ((1051521018 : Nat) : F) = ((1368876468 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 896 column15 317355450 (by rfl) cell15_896)).trans
      (checked_offset 317355450 1051521018 1368876468 0 PTOP.Satisfier.OffsetCertificate.offset6)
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

def tuple914_1 : Fin 16 → F := fun i => (([2028667570,45893279,894642502,1930282162,1562116262,823639309,745717450,1034934647,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint914_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 914)) = tuple914_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((2028667570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 914 column0 2028667570 (by rfl) cell0_914
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((45893279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 914 column1 45893279 (by rfl) cell1_914
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((894642502 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 914 column2 894642502 (by rfl) cell2_914
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1930282162 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 914 column3 1930282162 (by rfl) cell3_914
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1562116262 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 914 column4 1562116262 (by rfl) cell4_914
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((823639309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 914 column5 823639309 (by rfl) cell5_914
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((745717450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 914 column6 745717450 (by rfl) cell6_914
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1034934647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 914 column7 1034934647 (by rfl) cell7_914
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

def tuple918_13 : Fin 16 → F := fun i => (([1055864870,1015153496,899228473,2043224478,1075657363,1804637297,712143154,1156362644,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint918_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 918)) = tuple918_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1055864870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 918 column8 1055864870 (by rfl) cell8_918
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1015153496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 918 column9 1015153496 (by rfl) cell9_918
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((899228473 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 918 column10 899228473 (by rfl) cell10_918
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2043224478 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 918 column11 2043224478 (by rfl) cell11_918
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1075657363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 918 column12 1075657363 (by rfl) cell12_918
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1804637297 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 918 column13 1804637297 (by rfl) cell13_918
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((712143154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 918 column14 712143154 (by rfl) cell14_918
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1156362644 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 918 column15 1156362644 (by rfl) cell15_918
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

def tuple925_12 : Fin 16 → F := fun i => (([1088882418,1343804471,734616548,13922508,2033036789,781570573,1154493927,1197511955,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint925_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 925)) = tuple925_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((1088882418 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 925 column1 1088882418 (by rfl) cell1_925
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((1343804471 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 925 column2 1343804471 (by rfl) cell2_925
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((734616548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 925 column3 734616548 (by rfl) cell3_925
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((13922508 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 925 column4 13922508 (by rfl) cell4_925
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((2033036789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 925 column5 2033036789 (by rfl) cell5_925
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((781570573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 925 column6 781570573 (by rfl) cell6_925
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((1154493927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 925 column7 1154493927 (by rfl) cell7_925
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 925) + ((0 : Nat) : F) = ((1197511955 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 925 column8 1197511955 (by rfl) cell8_925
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

def tuple930_1 : Fin 16 → F := fun i => (([600625215,237354909,439972622,263907834,1075778621,569932161,1744169643,1373371366,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint930_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 930)) = tuple930_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((600625215 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 930 column0 600625215 (by rfl) cell0_930
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((237354909 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 930 column1 237354909 (by rfl) cell1_930
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((439972622 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 930 column2 439972622 (by rfl) cell2_930
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((263907834 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 930 column3 263907834 (by rfl) cell3_930
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1075778621 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 930 column4 1075778621 (by rfl) cell4_930
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((569932161 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 930 column5 569932161 (by rfl) cell5_930
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1744169643 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 930 column6 1744169643 (by rfl) cell6_930
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1373371366 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 930 column7 1373371366 (by rfl) cell7_930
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

def tuple934_13 : Fin 16 → F := fun i => (([2081,2098,2115,2132,2149,2166,2183,2200,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint934_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 934)) = tuple934_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 934 column8 2081 (by rfl) cell8_934
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2098 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 934 column9 2098 (by rfl) cell9_934
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2115 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 934 column10 2115 (by rfl) cell10_934
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 934 column11 2132 (by rfl) cell11_934
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2149 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 934 column12 2149 (by rfl) cell12_934
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2166 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 934 column13 2166 (by rfl) cell13_934
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 934 column14 2183 (by rfl) cell14_934
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2200 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 934 column15 2200 (by rfl) cell15_934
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

def tuple941_12 : Fin 16 → F := fun i => (([891777458,519287294,1981395871,1193798350,1897410699,1175699129,1224545956,757035799,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint941_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 941)) = tuple941_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((891777458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 941 column1 891777458 (by rfl) cell1_941
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((519287294 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 941 column2 519287294 (by rfl) cell2_941
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1981395871 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 941 column3 1981395871 (by rfl) cell3_941
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1193798350 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 941 column4 1193798350 (by rfl) cell4_941
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1897410699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 941 column5 1897410699 (by rfl) cell5_941
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1175699129 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 941 column6 1175699129 (by rfl) cell6_941
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((1224545956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 941 column7 1224545956 (by rfl) cell7_941
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 941) + ((0 : Nat) : F) = ((757035799 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 941 column8 757035799 (by rfl) cell8_941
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

def tuple946_1 : Fin 16 → F := fun i => (([1134127212,1758195919,1492236623,1856566444,896074385,533821444,2118230281,1863638021,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint946_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 946)) = tuple946_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1134127212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 946 column0 1134127212 (by rfl) cell0_946
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1758195919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 946 column1 1758195919 (by rfl) cell1_946
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1492236623 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 946 column2 1492236623 (by rfl) cell2_946
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1856566444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 946 column3 1856566444 (by rfl) cell3_946
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((896074385 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 946 column4 896074385 (by rfl) cell4_946
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((533821444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 946 column5 533821444 (by rfl) cell5_946
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2118230281 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 946 column6 2118230281 (by rfl) cell6_946
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1863638021 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 946 column7 1863638021 (by rfl) cell7_946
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

def tuple950_13 : Fin 16 → F := fun i => (([785640667,939877614,365887579,1554146132,884924304,1762346545,308452542,617980080,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint950_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 950)) = tuple950_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((785640667 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 950 column8 785640667 (by rfl) cell8_950
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((939877614 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 950 column9 939877614 (by rfl) cell9_950
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((365887579 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 950 column10 365887579 (by rfl) cell10_950
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1554146132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 950 column11 1554146132 (by rfl) cell11_950
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((884924304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 950 column12 884924304 (by rfl) cell12_950
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1762346545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 950 column13 1762346545 (by rfl) cell13_950
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((308452542 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 950 column14 308452542 (by rfl) cell14_950
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((617980080 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 950 column15 617980080 (by rfl) cell15_950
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

def tuple957_12 : Fin 16 → F := fun i => (([620824211,300099494,1668011682,374649414,1359169338,1742041081,1575185854,1782871725,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint957_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 957)) = tuple957_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((620824211 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 957 column1 620824211 (by rfl) cell1_957
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((300099494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 957 column2 300099494 (by rfl) cell2_957
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((1668011682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 957 column3 1668011682 (by rfl) cell3_957
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((374649414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 957 column4 374649414 (by rfl) cell4_957
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((1359169338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 957 column5 1359169338 (by rfl) cell5_957
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((1742041081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 957 column6 1742041081 (by rfl) cell6_957
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((1575185854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 957 column7 1575185854 (by rfl) cell7_957
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 957) + ((0 : Nat) : F) = ((1782871725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 957 column8 1782871725 (by rfl) cell8_957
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

def tuple962_1 : Fin 16 → F := fun i => (([1843107484,377090426,1232835735,1598963180,1994057985,1261374148,1230772006,1621463387,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint962_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 962)) = tuple962_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1843107484 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 962 column0 1843107484 (by rfl) cell0_962
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((377090426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 962 column1 377090426 (by rfl) cell1_962
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1232835735 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 962 column2 1232835735 (by rfl) cell2_962
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1598963180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 962 column3 1598963180 (by rfl) cell3_962
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1994057985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 962 column4 1994057985 (by rfl) cell4_962
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1261374148 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 962 column5 1261374148 (by rfl) cell5_962
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1230772006 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 962 column6 1230772006 (by rfl) cell6_962
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1621463387 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 962 column7 1621463387 (by rfl) cell7_962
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

def tuple966_13 : Fin 16 → F := fun i => (([2241,2258,2275,2292,2309,2326,2343,2360,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint966_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 966)) = tuple966_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2241 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 966 column8 2241 (by rfl) cell8_966
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 966 column9 2258 (by rfl) cell9_966
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2275 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 966 column10 2275 (by rfl) cell10_966
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2292 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 966 column11 2292 (by rfl) cell11_966
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 966 column12 2309 (by rfl) cell12_966
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2326 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 966 column13 2326 (by rfl) cell13_966
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2343 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 966 column14 2343 (by rfl) cell14_966
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 966 column15 2360 (by rfl) cell15_966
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

def tuple973_12 : Fin 16 → F := fun i => (([493855764,1737005017,1044011334,780794261,292608247,1805935865,972083531,346637554,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint973_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 973)) = tuple973_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((493855764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 973 column1 493855764 (by rfl) cell1_973
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1737005017 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 973 column2 1737005017 (by rfl) cell2_973
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1044011334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 973 column3 1044011334 (by rfl) cell3_973
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((780794261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 973 column4 780794261 (by rfl) cell4_973
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((292608247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 973 column5 292608247 (by rfl) cell5_973
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((1805935865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 973 column6 1805935865 (by rfl) cell6_973
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((972083531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 973 column7 972083531 (by rfl) cell7_973
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 973) + ((0 : Nat) : F) = ((346637554 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 973 column8 346637554 (by rfl) cell8_973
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

def tuple978_1 : Fin 16 → F := fun i => (([516145591,463254876,1878652377,174797573,1017414220,839141147,732445005,1267400728,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint978_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 978)) = tuple978_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((516145591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 978 column0 516145591 (by rfl) cell0_978
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((463254876 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 978 column1 463254876 (by rfl) cell1_978
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1878652377 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 978 column2 1878652377 (by rfl) cell2_978
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((174797573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 978 column3 174797573 (by rfl) cell3_978
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1017414220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 978 column4 1017414220 (by rfl) cell4_978
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((839141147 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 978 column5 839141147 (by rfl) cell5_978
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((732445005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 978 column6 732445005 (by rfl) cell6_978
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1267400728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 978 column7 1267400728 (by rfl) cell7_978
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

def tuple982_13 : Fin 16 → F := fun i => (([1275343547,688077093,1851184479,402597576,2135776699,632730450,2036489921,1092402184,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint982_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 982)) = tuple982_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1275343547 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 982 column8 1275343547 (by rfl) cell8_982
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((688077093 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 982 column9 688077093 (by rfl) cell9_982
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1851184479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 982 column10 1851184479 (by rfl) cell10_982
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((402597576 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 982 column11 402597576 (by rfl) cell11_982
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2135776699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 982 column12 2135776699 (by rfl) cell12_982
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((632730450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 982 column13 632730450 (by rfl) cell13_982
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2036489921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 982 column14 2036489921 (by rfl) cell14_982
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1092402184 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 982 column15 1092402184 (by rfl) cell15_982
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

def tuple989_12 : Fin 16 → F := fun i => (([2081739590,582598927,447833412,1551242300,10472096,1276966930,111682118,132339882,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint989_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 989)) = tuple989_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((2081739590 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 989 column1 2081739590 (by rfl) cell1_989
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((582598927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 989 column2 582598927 (by rfl) cell2_989
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((447833412 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 989 column3 447833412 (by rfl) cell3_989
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((1551242300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 989 column4 1551242300 (by rfl) cell4_989
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((10472096 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 989 column5 10472096 (by rfl) cell5_989
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((1276966930 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 989 column6 1276966930 (by rfl) cell6_989
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((111682118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 989 column7 111682118 (by rfl) cell7_989
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 989) + ((0 : Nat) : F) = ((132339882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 989 column8 132339882 (by rfl) cell8_989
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

def tuple994_1 : Fin 16 → F := fun i => (([1272212618,615811090,570892109,1073257360,1217412274,1723220283,85709078,537745032,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint994_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 994)) = tuple994_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1272212618 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 994 column0 1272212618 (by rfl) cell0_994
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((615811090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 994 column1 615811090 (by rfl) cell1_994
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((570892109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 994 column2 570892109 (by rfl) cell2_994
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1073257360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 994 column3 1073257360 (by rfl) cell3_994
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1217412274 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 994 column4 1217412274 (by rfl) cell4_994
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1723220283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 994 column5 1723220283 (by rfl) cell5_994
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((85709078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 994 column6 85709078 (by rfl) cell6_994
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((537745032 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 994 column7 537745032 (by rfl) cell7_994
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

def tuple998_13 : Fin 16 → F := fun i => (([9991919,1366070145,2057247444,1742688934,729806222,499041299,1681224112,1485431753,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint998_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 998)) = tuple998_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((9991919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 998 column8 9991919 (by rfl) cell8_998
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1366070145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 998 column9 1366070145 (by rfl) cell9_998
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((2057247444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 998 column10 2057247444 (by rfl) cell10_998
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1742688934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 998 column11 1742688934 (by rfl) cell11_998
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((729806222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 998 column12 729806222 (by rfl) cell12_998
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((499041299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 998 column13 499041299 (by rfl) cell13_998
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1681224112 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 998 column14 1681224112 (by rfl) cell14_998
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1485431753 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 998 column15 1485431753 (by rfl) cell15_998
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

def tuple1005_12 : Fin 16 → F := fun i => (([407525056,1458948676,1930040251,1044760048,961029422,441494278,1982425121,1368876468,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1005_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1005)) = tuple1005_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((407525056 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1005 column1 407525056 (by rfl) cell1_1005
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1458948676 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1005 column2 1458948676 (by rfl) cell2_1005
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1930040251 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1005 column3 1930040251 (by rfl) cell3_1005
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1044760048 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1005 column4 1044760048 (by rfl) cell4_1005
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((961029422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1005 column5 961029422 (by rfl) cell5_1005
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((441494278 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1005 column6 441494278 (by rfl) cell6_1005
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1982425121 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1005 column7 1982425121 (by rfl) cell7_1005
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1005) + ((0 : Nat) : F) = ((1368876468 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1005 column8 1368876468 (by rfl) cell8_1005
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

def tuple1010_7 : Fin 16 → F := fun i => (([600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1010_7 :
    R0P.copyPatternTuple (R0P.copyPatterns 7)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1010)) = tuple1010_7 := by
  funext i
  fin_cases i
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1010) + ((0 : Nat) : F) = ((600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1010 column10 600 (by rfl) cell10_1010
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

def tuple1014_9 : Fin 16 → F := fun i => (([400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1014_9 :
    R0P.copyPatternTuple (R0P.copyPatterns 9)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1014)) = tuple1014_9 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1014) + ((0 : Nat) : F) = ((400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1014 column2 400 (by rfl) cell2_1014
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

def tuple1017_11 : Fin 16 → F := fun i => (([901,918,935,952,969,986,1003,1020,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1017_11 :
    R0P.copyPatternTuple (R0P.copyPatterns 11)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1017)) = tuple1017_11 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((901 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1017 column2 901 (by rfl) cell2_1017
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((918 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1017 column3 918 (by rfl) cell3_1017
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((935 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1017 column4 935 (by rfl) cell4_1017
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((952 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1017 column5 952 (by rfl) cell5_1017
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((969 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1017 column6 969 (by rfl) cell6_1017
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((986 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1017 column7 986 (by rfl) cell7_1017
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((1003 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1017 column8 1003 (by rfl) cell8_1017
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((1020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1017 column9 1020 (by rfl) cell9_1017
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
