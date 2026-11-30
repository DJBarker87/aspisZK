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

def tuple11_1 : Fin 16 → F := fun i => (([1486807216,1467982248,80349639,1192110506,1634615995,1246489663,1034489029,2134040966,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint11_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 11)) = tuple11_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1486807216 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 11 column0 1486807216 (by rfl) cell0_11
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1467982248 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 11 column1 1467982248 (by rfl) cell1_11
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((80349639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 11 column2 80349639 (by rfl) cell2_11
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1192110506 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 11 column3 1192110506 (by rfl) cell3_11
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1634615995 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 11 column4 1634615995 (by rfl) cell4_11
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1246489663 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 11 column5 1246489663 (by rfl) cell5_11
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1034489029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 11 column6 1034489029 (by rfl) cell6_11
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((2134040966 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 11 column7 2134040966 (by rfl) cell7_11
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple32_0 : Fin 16 → F := fun i => (([1946206803,48538015,696994726,1059389847,1447429399,645037116,548601256,1757160991,810523887,1816883202,718849816,1097309788,53346212,255319321,163548979,897757192] : List Nat).getD i.val 0 : F)
theorem endpoint32_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 32)) = tuple32_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1946206803 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 32 column0 1946206803 (by rfl) cell0_32
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((48538015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 32 column1 48538015 (by rfl) cell1_32
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((696994726 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 32 column2 696994726 (by rfl) cell2_32
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1059389847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 32 column3 1059389847 (by rfl) cell3_32
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1447429399 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 32 column4 1447429399 (by rfl) cell4_32
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((645037116 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 32 column5 645037116 (by rfl) cell5_32
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((548601256 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 32 column6 548601256 (by rfl) cell6_32
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1757160991 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 32 column7 1757160991 (by rfl) cell7_32
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((810523887 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 32 column8 810523887 (by rfl) cell8_32
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1816883202 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 32 column9 1816883202 (by rfl) cell9_32
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((718849816 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 32 column10 718849816 (by rfl) cell10_32
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1097309788 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 32 column11 1097309788 (by rfl) cell11_32
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((53346212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 32 column12 53346212 (by rfl) cell12_32
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((255319321 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 32 column13 255319321 (by rfl) cell13_32
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((163548979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 32 column14 163548979 (by rfl) cell14_32
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((897757192 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 32 column15 897757192 (by rfl) cell15_32

def tuple48_0 : Fin 16 → F := fun i => (([405419764,1027628538,1140951105,1729111010,2021606037,1836155018,2082386700,1774696272,1370644119,1555755447,720886835,429669998,140531686,1776788274,649735172,1287248828] : List Nat).getD i.val 0 : F)
theorem endpoint48_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 48)) = tuple48_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((405419764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 48 column0 405419764 (by rfl) cell0_48
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1027628538 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 48 column1 1027628538 (by rfl) cell1_48
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1140951105 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 48 column2 1140951105 (by rfl) cell2_48
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1729111010 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 48 column3 1729111010 (by rfl) cell3_48
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((2021606037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 48 column4 2021606037 (by rfl) cell4_48
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1836155018 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 48 column5 1836155018 (by rfl) cell5_48
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((2082386700 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 48 column6 2082386700 (by rfl) cell6_48
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1774696272 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 48 column7 1774696272 (by rfl) cell7_48
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1370644119 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 48 column8 1370644119 (by rfl) cell8_48
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1555755447 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 48 column9 1555755447 (by rfl) cell9_48
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((720886835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 48 column10 720886835 (by rfl) cell10_48
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((429669998 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 48 column11 429669998 (by rfl) cell11_48
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((140531686 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 48 column12 140531686 (by rfl) cell12_48
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1776788274 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 48 column13 1776788274 (by rfl) cell13_48
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((649735172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 48 column14 649735172 (by rfl) cell14_48
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1287248828 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 48 column15 1287248828 (by rfl) cell15_48

def tuple75_1 : Fin 16 → F := fun i => (([1055864870,1015153496,899228473,2043224478,1075657363,1804637297,712143154,1156362644,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint75_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 75)) = tuple75_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1055864870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 75 column0 1055864870 (by rfl) cell0_75
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1015153496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 75 column1 1015153496 (by rfl) cell1_75
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((899228473 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 75 column2 899228473 (by rfl) cell2_75
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((2043224478 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 75 column3 2043224478 (by rfl) cell3_75
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1075657363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 75 column4 1075657363 (by rfl) cell4_75
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1804637297 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 75 column5 1804637297 (by rfl) cell5_75
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((712143154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 75 column6 712143154 (by rfl) cell6_75
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1156362644 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 75 column7 1156362644 (by rfl) cell7_75
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple92_1 : Fin 16 → F := fun i => (([2001,2018,2035,2052,2069,2086,2103,2120,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint92_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 92)) = tuple92_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 92 column0 2001 (by rfl) cell0_92
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2018 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 92 column1 2018 (by rfl) cell1_92
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2035 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 92 column2 2035 (by rfl) cell2_92
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2052 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 92 column3 2052 (by rfl) cell3_92
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2069 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 92 column4 2069 (by rfl) cell4_92
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2086 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 92 column5 2086 (by rfl) cell5_92
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2103 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 92 column6 2103 (by rfl) cell6_92
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 92 column7 2120 (by rfl) cell7_92
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple112_10 : Fin 16 → F := fun i => (([2041,2058,2075,2092,2109,2126,2143,2160,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint112_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 112)) = tuple112_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((2041 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 112 column8 2041 (by rfl) cell8_112
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((2058 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 112 column9 2058 (by rfl) cell9_112
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((2075 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 112 column10 2075 (by rfl) cell10_112
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((2092 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 112 column11 2092 (by rfl) cell11_112
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((2109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 112 column12 2109 (by rfl) cell12_112
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((2126 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 112 column13 2126 (by rfl) cell13_112
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((2143 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 112 column14 2143 (by rfl) cell14_112
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((1051521018 : Nat) : F) = ((2160 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 112 column15 1095964789 (by rfl) cell15_112)).trans
      (checked_offset 1095964789 1051521018 2160 1 PTOP.Satisfier.OffsetCertificate.offset20)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple139_1 : Fin 16 → F := fun i => (([1180202183,1734852885,1208353062,189889914,943421826,507090805,389529953,896398700,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint139_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 139)) = tuple139_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((1180202183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 139 column0 1180202183 (by rfl) cell0_139
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((1734852885 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 139 column1 1734852885 (by rfl) cell1_139
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((1208353062 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 139 column2 1208353062 (by rfl) cell2_139
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((189889914 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 139 column3 189889914 (by rfl) cell3_139
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((943421826 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 139 column4 943421826 (by rfl) cell4_139
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((507090805 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 139 column5 507090805 (by rfl) cell5_139
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((389529953 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 139 column6 389529953 (by rfl) cell6_139
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((896398700 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 139 column7 896398700 (by rfl) cell7_139
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple156_1 : Fin 16 → F := fun i => (([1180202183,1734852885,1208353062,189889914,943421826,507090805,389529953,896398700,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint156_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 156)) = tuple156_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((1180202183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 156 column0 1180202183 (by rfl) cell0_156
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((1734852885 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 156 column1 1734852885 (by rfl) cell1_156
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((1208353062 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 156 column2 1208353062 (by rfl) cell2_156
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((189889914 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 156 column3 189889914 (by rfl) cell3_156
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((943421826 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 156 column4 943421826 (by rfl) cell4_156
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((507090805 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 156 column5 507090805 (by rfl) cell5_156
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((389529953 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 156 column6 389529953 (by rfl) cell6_156
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((896398700 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 156 column7 896398700 (by rfl) cell7_156
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple176_10 : Fin 16 → F := fun i => (([2121,2138,2155,2172,2189,2206,2223,2240,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint176_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 176)) = tuple176_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2121 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 176 column8 2121 (by rfl) cell8_176
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2138 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 176 column9 2138 (by rfl) cell9_176
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2155 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 176 column10 2155 (by rfl) cell10_176
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 176 column11 2172 (by rfl) cell11_176
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2189 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 176 column12 2189 (by rfl) cell12_176
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 176 column13 2206 (by rfl) cell13_176
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2223 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 176 column14 2223 (by rfl) cell14_176
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((1051521018 : Nat) : F) = ((2240 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 176 column15 1095964869 (by rfl) cell15_176)).trans
      (checked_offset 1095964869 1051521018 2240 1 PTOP.Satisfier.OffsetCertificate.offset23)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple203_1 : Fin 16 → F := fun i => (([785640667,939877614,365887579,1554146132,884924304,1762346545,308452542,617980080,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint203_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 203)) = tuple203_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((785640667 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 203 column0 785640667 (by rfl) cell0_203
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((939877614 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 203 column1 939877614 (by rfl) cell1_203
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((365887579 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 203 column2 365887579 (by rfl) cell2_203
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((1554146132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 203 column3 1554146132 (by rfl) cell3_203
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((884924304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 203 column4 884924304 (by rfl) cell4_203
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((1762346545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 203 column5 1762346545 (by rfl) cell5_203
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((308452542 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 203 column6 308452542 (by rfl) cell6_203
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((617980080 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 203 column7 617980080 (by rfl) cell7_203
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple220_1 : Fin 16 → F := fun i => (([2161,2178,2195,2212,2229,2246,2263,2280,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint220_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 220)) = tuple220_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2161 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 220 column0 2161 (by rfl) cell0_220
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 220 column1 2178 (by rfl) cell1_220
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2195 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 220 column2 2195 (by rfl) cell2_220
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 220 column3 2212 (by rfl) cell3_220
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2229 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 220 column4 2229 (by rfl) cell4_220
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2246 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 220 column5 2246 (by rfl) cell5_220
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2263 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 220 column6 2263 (by rfl) cell6_220
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((2280 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 220 column7 2280 (by rfl) cell7_220
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple240_10 : Fin 16 → F := fun i => (([2201,2218,2235,2252,2269,2286,2303,2320,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint240_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 240)) = tuple240_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2201 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 240 column8 2201 (by rfl) cell8_240
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 240 column9 2218 (by rfl) cell9_240
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 240 column10 2235 (by rfl) cell10_240
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 240 column11 2252 (by rfl) cell11_240
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 240 column12 2269 (by rfl) cell12_240
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 240 column13 2286 (by rfl) cell13_240
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 240 column14 2303 (by rfl) cell14_240
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((1051521018 : Nat) : F) = ((2320 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 240 column15 1095964949 (by rfl) cell15_240)).trans
      (checked_offset 1095964949 1051521018 2320 1 PTOP.Satisfier.OffsetCertificate.offset25)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple267_1 : Fin 16 → F := fun i => (([784754526,653487580,1331396859,1248357024,70404971,1215624494,880337038,1016952666,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint267_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 267)) = tuple267_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((784754526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 267 column0 784754526 (by rfl) cell0_267
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((653487580 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 267 column1 653487580 (by rfl) cell1_267
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((1331396859 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 267 column2 1331396859 (by rfl) cell2_267
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((1248357024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 267 column3 1248357024 (by rfl) cell3_267
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((70404971 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 267 column4 70404971 (by rfl) cell4_267
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((1215624494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 267 column5 1215624494 (by rfl) cell5_267
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((880337038 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 267 column6 880337038 (by rfl) cell6_267
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((1016952666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 267 column7 1016952666 (by rfl) cell7_267
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple284_1 : Fin 16 → F := fun i => (([784754526,653487580,1331396859,1248357024,70404971,1215624494,880337038,1016952666,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint284_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 284)) = tuple284_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((784754526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 284 column0 784754526 (by rfl) cell0_284
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((653487580 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 284 column1 653487580 (by rfl) cell1_284
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((1331396859 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 284 column2 1331396859 (by rfl) cell2_284
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((1248357024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 284 column3 1248357024 (by rfl) cell3_284
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((70404971 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 284 column4 70404971 (by rfl) cell4_284
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((1215624494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 284 column5 1215624494 (by rfl) cell5_284
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((880337038 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 284 column6 880337038 (by rfl) cell6_284
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((1016952666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 284 column7 1016952666 (by rfl) cell7_284
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple304_10 : Fin 16 → F := fun i => (([493855764,1737005017,1044011334,780794261,292608247,1805935865,972083531,346637554,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint304_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 304)) = tuple304_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((493855764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 304 column8 493855764 (by rfl) cell8_304
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((1737005017 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 304 column9 1737005017 (by rfl) cell9_304
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((1044011334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 304 column10 1044011334 (by rfl) cell10_304
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((780794261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 304 column11 780794261 (by rfl) cell11_304
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((292608247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 304 column12 292608247 (by rfl) cell12_304
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((1805935865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 304 column13 1805935865 (by rfl) cell13_304
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((972083531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 304 column14 972083531 (by rfl) cell14_304
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((1051521018 : Nat) : F) = ((346637554 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 304 column15 1442600183 (by rfl) cell15_304)).trans
      (checked_offset 1442600183 1051521018 346637554 1 PTOP.Satisfier.OffsetCertificate.offset34)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple331_1 : Fin 16 → F := fun i => (([1275343547,688077093,1851184479,402597576,2135776699,632730450,2036489921,1092402184,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint331_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 331)) = tuple331_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1275343547 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 331 column0 1275343547 (by rfl) cell0_331
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((688077093 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 331 column1 688077093 (by rfl) cell1_331
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1851184479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 331 column2 1851184479 (by rfl) cell2_331
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((402597576 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 331 column3 402597576 (by rfl) cell3_331
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((2135776699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 331 column4 2135776699 (by rfl) cell4_331
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((632730450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 331 column5 632730450 (by rfl) cell5_331
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((2036489921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 331 column6 2036489921 (by rfl) cell6_331
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1092402184 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 331 column7 1092402184 (by rfl) cell7_331
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple348_1 : Fin 16 → F := fun i => (([2321,2338,2355,2372,2389,2406,2423,2440,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint348_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 348)) = tuple348_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2321 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 348 column0 2321 (by rfl) cell0_348
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 348 column1 2338 (by rfl) cell1_348
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2355 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 348 column2 2355 (by rfl) cell2_348
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2372 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 348 column3 2372 (by rfl) cell3_348
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2389 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 348 column4 2389 (by rfl) cell4_348
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2406 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 348 column5 2406 (by rfl) cell5_348
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2423 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 348 column6 2423 (by rfl) cell6_348
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((2440 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 348 column7 2440 (by rfl) cell7_348
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple368_10 : Fin 16 → F := fun i => (([2081739590,582598927,447833412,1551242300,10472096,1276966930,111682118,132339882,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint368_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 368)) = tuple368_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((2081739590 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 368 column8 2081739590 (by rfl) cell8_368
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((582598927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 368 column9 582598927 (by rfl) cell9_368
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((447833412 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 368 column10 447833412 (by rfl) cell10_368
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((1551242300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 368 column11 1551242300 (by rfl) cell11_368
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((10472096 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 368 column12 10472096 (by rfl) cell12_368
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((1276966930 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 368 column13 1276966930 (by rfl) cell13_368
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((111682118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 368 column14 111682118 (by rfl) cell14_368
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((1051521018 : Nat) : F) = ((132339882 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 368 column15 1228302511 (by rfl) cell15_368)).trans
      (checked_offset 1228302511 1051521018 132339882 1 PTOP.Satisfier.OffsetCertificate.offset33)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple395_1 : Fin 16 → F := fun i => (([9991919,1366070145,2057247444,1742688934,729806222,499041299,1681224112,1485431753,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint395_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 395)) = tuple395_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((9991919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 395 column0 9991919 (by rfl) cell0_395
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1366070145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 395 column1 1366070145 (by rfl) cell1_395
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((2057247444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 395 column2 2057247444 (by rfl) cell2_395
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1742688934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 395 column3 1742688934 (by rfl) cell3_395
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((729806222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 395 column4 729806222 (by rfl) cell4_395
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((499041299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 395 column5 499041299 (by rfl) cell5_395
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1681224112 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 395 column6 1681224112 (by rfl) cell6_395
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1485431753 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 395 column7 1485431753 (by rfl) cell7_395
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple416_0 : Fin 16 → F := fun i => (([1509501854,1054326288,990027500,639862859,434148632,2026900882,821792967,1955070469,2126048206,1654414616,1959107133,943087239,609987601,1346814918,58140128,1000734734] : List Nat).getD i.val 0 : F)
theorem endpoint416_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 416)) = tuple416_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1509501854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 416 column0 1509501854 (by rfl) cell0_416
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1054326288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 416 column1 1054326288 (by rfl) cell1_416
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((990027500 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 416 column2 990027500 (by rfl) cell2_416
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((639862859 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 416 column3 639862859 (by rfl) cell3_416
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((434148632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 416 column4 434148632 (by rfl) cell4_416
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((2026900882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 416 column5 2026900882 (by rfl) cell5_416
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((821792967 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 416 column6 821792967 (by rfl) cell6_416
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1955070469 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 416 column7 1955070469 (by rfl) cell7_416
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((2126048206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 416 column8 2126048206 (by rfl) cell8_416
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1654414616 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 416 column9 1654414616 (by rfl) cell9_416
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1959107133 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 416 column10 1959107133 (by rfl) cell10_416
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((943087239 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 416 column11 943087239 (by rfl) cell11_416
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((609987601 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 416 column12 609987601 (by rfl) cell12_416
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1346814918 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 416 column13 1346814918 (by rfl) cell13_416
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((58140128 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 416 column14 58140128 (by rfl) cell14_416
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1000734734 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 416 column15 1000734734 (by rfl) cell15_416

def tuple448_0 : Fin 16 → F := fun i => (([2142349696,632952015,243019942,1561436836,1020436789,55227704,1354638029,1231398462,1220349109,1514487249,1716044202,1422215276,1882740077,110355981,222565438,2035926413] : List Nat).getD i.val 0 : F)
theorem endpoint448_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 448)) = tuple448_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((2142349696 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 448 column0 2142349696 (by rfl) cell0_448
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((632952015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 448 column1 632952015 (by rfl) cell1_448
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((243019942 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 448 column2 243019942 (by rfl) cell2_448
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1561436836 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 448 column3 1561436836 (by rfl) cell3_448
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1020436789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 448 column4 1020436789 (by rfl) cell4_448
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((55227704 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 448 column5 55227704 (by rfl) cell5_448
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1354638029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 448 column6 1354638029 (by rfl) cell6_448
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1231398462 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 448 column7 1231398462 (by rfl) cell7_448
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1220349109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 448 column8 1220349109 (by rfl) cell8_448
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1514487249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 448 column9 1514487249 (by rfl) cell9_448
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1716044202 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 448 column10 1716044202 (by rfl) cell10_448
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1422215276 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 448 column11 1422215276 (by rfl) cell11_448
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1882740077 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 448 column12 1882740077 (by rfl) cell12_448
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((110355981 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 448 column13 110355981 (by rfl) cell13_448
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((222565438 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 448 column14 222565438 (by rfl) cell14_448
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((2035926413 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 448 column15 2035926413 (by rfl) cell15_448

def tuple475_1 : Fin 16 → F := fun i => (([1443258150,390107157,739124880,1925983251,420127778,800761649,949547039,74873928,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint475_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 475)) = tuple475_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((1443258150 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 475 column0 1443258150 (by rfl) cell0_475
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((390107157 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 475 column1 390107157 (by rfl) cell1_475
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((739124880 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 475 column2 739124880 (by rfl) cell2_475
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((1925983251 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 475 column3 1925983251 (by rfl) cell3_475
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((420127778 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 475 column4 420127778 (by rfl) cell4_475
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((800761649 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 475 column5 800761649 (by rfl) cell5_475
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((949547039 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 475 column6 949547039 (by rfl) cell6_475
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((74873928 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 475 column7 74873928 (by rfl) cell7_475
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple508_6 : Fin 16 → F := fun i => (([400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint508_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 508)) = tuple508_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 508) + ((0 : Nat) : F) = ((400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 508 column0 400 (by rfl) cell0_508
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple539_1 : Fin 16 → F := fun i => (([1134794151,415789335,111944968,1818281472,628958070,505282998,905808425,2134856457,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint539_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 539)) = tuple539_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((1134794151 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 539 column0 1134794151 (by rfl) cell0_539
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((415789335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 539 column1 415789335 (by rfl) cell1_539
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((111944968 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 539 column2 111944968 (by rfl) cell2_539
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((1818281472 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 539 column3 1818281472 (by rfl) cell3_539
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((628958070 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 539 column4 628958070 (by rfl) cell4_539
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((505282998 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 539 column5 505282998 (by rfl) cell5_539
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((905808425 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 539 column6 905808425 (by rfl) cell6_539
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((2134856457 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 539 column7 2134856457 (by rfl) cell7_539
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple556_1 : Fin 16 → F := fun i => (([1134794151,415789335,111944968,1818281472,628958070,505282998,905808425,2134856457,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint556_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 556)) = tuple556_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((1134794151 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 556 column0 1134794151 (by rfl) cell0_556
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((415789335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 556 column1 415789335 (by rfl) cell1_556
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((111944968 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 556 column2 111944968 (by rfl) cell2_556
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((1818281472 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 556 column3 1818281472 (by rfl) cell3_556
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((628958070 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 556 column4 628958070 (by rfl) cell4_556
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((505282998 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 556 column5 505282998 (by rfl) cell5_556
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((905808425 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 556 column6 905808425 (by rfl) cell6_556
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((2134856457 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 556 column7 2134856457 (by rfl) cell7_556
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple576_10 : Fin 16 → F := fun i => (([1119858538,128294437,939091034,659145897,1933666768,903679201,1182639487,1398246146,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint576_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 576)) = tuple576_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((0 : Nat) : F) = ((1119858538 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 576 column8 1119858538 (by rfl) cell8_576
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((0 : Nat) : F) = ((128294437 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 576 column9 128294437 (by rfl) cell9_576
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((0 : Nat) : F) = ((939091034 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 576 column10 939091034 (by rfl) cell10_576
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((0 : Nat) : F) = ((659145897 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 576 column11 659145897 (by rfl) cell11_576
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((0 : Nat) : F) = ((1933666768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 576 column12 1933666768 (by rfl) cell12_576
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((0 : Nat) : F) = ((903679201 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 576 column13 903679201 (by rfl) cell13_576
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((0 : Nat) : F) = ((1182639487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 576 column14 1182639487 (by rfl) cell14_576
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 576) + ((1051521018 : Nat) : F) = ((1398246146 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 576 column15 346725128 (by rfl) cell15_576)).trans
      (checked_offset 346725128 1051521018 1398246146 0 PTOP.Satisfier.OffsetCertificate.offset7)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple603_1 : Fin 16 → F := fun i => (([650311058,434968666,41653783,849815005,1944690526,1561873308,545397838,336751789,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint603_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 603)) = tuple603_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((650311058 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 603 column0 650311058 (by rfl) cell0_603
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((434968666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 603 column1 434968666 (by rfl) cell1_603
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((41653783 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 603 column2 41653783 (by rfl) cell2_603
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((849815005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 603 column3 849815005 (by rfl) cell3_603
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((1944690526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 603 column4 1944690526 (by rfl) cell4_603
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((1561873308 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 603 column5 1561873308 (by rfl) cell5_603
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((545397838 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 603 column6 545397838 (by rfl) cell6_603
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((336751789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 603 column7 336751789 (by rfl) cell7_603
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple620_1 : Fin 16 → F := fun i => (([650311058,434968666,41653783,849815005,1944690526,1561873308,545397838,336751789,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint620_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 620)) = tuple620_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((650311058 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 620 column0 650311058 (by rfl) cell0_620
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((434968666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 620 column1 434968666 (by rfl) cell1_620
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((41653783 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 620 column2 41653783 (by rfl) cell2_620
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((849815005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 620 column3 849815005 (by rfl) cell3_620
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((1944690526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 620 column4 1944690526 (by rfl) cell4_620
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((1561873308 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 620 column5 1561873308 (by rfl) cell5_620
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((545397838 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 620 column6 545397838 (by rfl) cell6_620
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((336751789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 620 column7 336751789 (by rfl) cell7_620
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple640_10 : Fin 16 → F := fun i => (([244193611,984304317,1467689208,2063463197,1766003332,1300835127,1578947755,745931587,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint640_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 640)) = tuple640_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((0 : Nat) : F) = ((244193611 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 640 column8 244193611 (by rfl) cell8_640
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((0 : Nat) : F) = ((984304317 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 640 column9 984304317 (by rfl) cell9_640
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((0 : Nat) : F) = ((1467689208 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 640 column10 1467689208 (by rfl) cell10_640
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((0 : Nat) : F) = ((2063463197 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 640 column11 2063463197 (by rfl) cell11_640
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((0 : Nat) : F) = ((1766003332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 640 column12 1766003332 (by rfl) cell12_640
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((0 : Nat) : F) = ((1300835127 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 640 column13 1300835127 (by rfl) cell13_640
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((0 : Nat) : F) = ((1578947755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 640 column14 1578947755 (by rfl) cell14_640
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 640) + ((1051521018 : Nat) : F) = ((745931587 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 640 column15 1841894216 (by rfl) cell15_640)).trans
      (checked_offset 1841894216 1051521018 745931587 1 PTOP.Satisfier.OffsetCertificate.offset42)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple667_1 : Fin 16 → F := fun i => (([985515685,670227816,320139735,164221359,586867065,504851391,659699442,1594817757,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint667_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 667)) = tuple667_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((985515685 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 667 column0 985515685 (by rfl) cell0_667
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((670227816 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 667 column1 670227816 (by rfl) cell1_667
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((320139735 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 667 column2 320139735 (by rfl) cell2_667
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((164221359 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 667 column3 164221359 (by rfl) cell3_667
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((586867065 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 667 column4 586867065 (by rfl) cell4_667
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((504851391 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 667 column5 504851391 (by rfl) cell5_667
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((659699442 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 667 column6 659699442 (by rfl) cell6_667
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((1594817757 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 667 column7 1594817757 (by rfl) cell7_667
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple684_1 : Fin 16 → F := fun i => (([985515685,670227816,320139735,164221359,586867065,504851391,659699442,1594817757,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint684_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 684)) = tuple684_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((985515685 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 684 column0 985515685 (by rfl) cell0_684
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((670227816 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 684 column1 670227816 (by rfl) cell1_684
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((320139735 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 684 column2 320139735 (by rfl) cell2_684
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((164221359 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 684 column3 164221359 (by rfl) cell3_684
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((586867065 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 684 column4 586867065 (by rfl) cell4_684
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((504851391 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 684 column5 504851391 (by rfl) cell5_684
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((659699442 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 684 column6 659699442 (by rfl) cell6_684
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((1594817757 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 684 column7 1594817757 (by rfl) cell7_684
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple704_10 : Fin 16 → F := fun i => (([418360492,472096212,871749117,98906847,2026788776,1504737042,407274798,1800828893,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint704_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 704)) = tuple704_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((0 : Nat) : F) = ((418360492 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 704 column8 418360492 (by rfl) cell8_704
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((0 : Nat) : F) = ((472096212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 704 column9 472096212 (by rfl) cell9_704
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((0 : Nat) : F) = ((871749117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 704 column10 871749117 (by rfl) cell10_704
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((0 : Nat) : F) = ((98906847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 704 column11 98906847 (by rfl) cell11_704
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((0 : Nat) : F) = ((2026788776 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 704 column12 2026788776 (by rfl) cell12_704
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((0 : Nat) : F) = ((1504737042 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 704 column13 1504737042 (by rfl) cell13_704
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((0 : Nat) : F) = ((407274798 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 704 column14 407274798 (by rfl) cell14_704
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 704) + ((1051521018 : Nat) : F) = ((1800828893 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 704 column15 749307875 (by rfl) cell15_704)).trans
      (checked_offset 749307875 1051521018 1800828893 0 PTOP.Satisfier.OffsetCertificate.offset13)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple731_1 : Fin 16 → F := fun i => (([1033316416,1871077402,1557962334,322514877,1982083472,813203847,1866642001,508617919,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint731_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 731)) = tuple731_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1033316416 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 731 column0 1033316416 (by rfl) cell0_731
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1871077402 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 731 column1 1871077402 (by rfl) cell1_731
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1557962334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 731 column2 1557962334 (by rfl) cell2_731
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((322514877 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 731 column3 322514877 (by rfl) cell3_731
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1982083472 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 731 column4 1982083472 (by rfl) cell4_731
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((813203847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 731 column5 813203847 (by rfl) cell5_731
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1866642001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 731 column6 1866642001 (by rfl) cell6_731
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((508617919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 731 column7 508617919 (by rfl) cell7_731
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple748_1 : Fin 16 → F := fun i => (([1033316416,1871077402,1557962334,322514877,1982083472,813203847,1866642001,508617919,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint748_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 748)) = tuple748_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1033316416 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 748 column0 1033316416 (by rfl) cell0_748
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1871077402 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 748 column1 1871077402 (by rfl) cell1_748
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1557962334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 748 column2 1557962334 (by rfl) cell2_748
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((322514877 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 748 column3 322514877 (by rfl) cell3_748
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1982083472 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 748 column4 1982083472 (by rfl) cell4_748
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((813203847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 748 column5 813203847 (by rfl) cell5_748
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1866642001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 748 column6 1866642001 (by rfl) cell6_748
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((508617919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 748 column7 508617919 (by rfl) cell7_748
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple768_10 : Fin 16 → F := fun i => (([1239966481,992485427,1397515674,466658549,2071909237,712995354,2047452742,1680224983,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint768_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 768)) = tuple768_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((0 : Nat) : F) = ((1239966481 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 768 column8 1239966481 (by rfl) cell8_768
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((0 : Nat) : F) = ((992485427 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 768 column9 992485427 (by rfl) cell9_768
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((0 : Nat) : F) = ((1397515674 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 768 column10 1397515674 (by rfl) cell10_768
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((0 : Nat) : F) = ((466658549 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 768 column11 466658549 (by rfl) cell11_768
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((0 : Nat) : F) = ((2071909237 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 768 column12 2071909237 (by rfl) cell12_768
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((0 : Nat) : F) = ((712995354 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 768 column13 712995354 (by rfl) cell13_768
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((0 : Nat) : F) = ((2047452742 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 768 column14 2047452742 (by rfl) cell14_768
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 768) + ((1051521018 : Nat) : F) = ((1680224983 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 768 column15 628703965 (by rfl) cell15_768)).trans
      (checked_offset 628703965 1051521018 1680224983 0 PTOP.Satisfier.OffsetCertificate.offset11)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple795_1 : Fin 16 → F := fun i => (([659928130,1737073822,588385416,571209364,294479194,1572976171,358772057,1351134296,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint795_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 795)) = tuple795_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((659928130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 795 column0 659928130 (by rfl) cell0_795
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((1737073822 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 795 column1 1737073822 (by rfl) cell1_795
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((588385416 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 795 column2 588385416 (by rfl) cell2_795
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((571209364 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 795 column3 571209364 (by rfl) cell3_795
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((294479194 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 795 column4 294479194 (by rfl) cell4_795
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((1572976171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 795 column5 1572976171 (by rfl) cell5_795
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((358772057 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 795 column6 358772057 (by rfl) cell6_795
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((1351134296 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 795 column7 1351134296 (by rfl) cell7_795
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple812_1 : Fin 16 → F := fun i => (([659928130,1737073822,588385416,571209364,294479194,1572976171,358772057,1351134296,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint812_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 812)) = tuple812_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((659928130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 812 column0 659928130 (by rfl) cell0_812
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((1737073822 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 812 column1 1737073822 (by rfl) cell1_812
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((588385416 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 812 column2 588385416 (by rfl) cell2_812
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((571209364 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 812 column3 571209364 (by rfl) cell3_812
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((294479194 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 812 column4 294479194 (by rfl) cell4_812
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((1572976171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 812 column5 1572976171 (by rfl) cell5_812
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((358772057 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 812 column6 358772057 (by rfl) cell6_812
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((1351134296 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 812 column7 1351134296 (by rfl) cell7_812
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple832_10 : Fin 16 → F := fun i => (([1519171444,1235587172,1671492368,1449613582,547369941,1621086153,266860322,450526803,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint832_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 832)) = tuple832_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((0 : Nat) : F) = ((1519171444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 832 column8 1519171444 (by rfl) cell8_832
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((0 : Nat) : F) = ((1235587172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 832 column9 1235587172 (by rfl) cell9_832
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((0 : Nat) : F) = ((1671492368 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 832 column10 1671492368 (by rfl) cell10_832
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((0 : Nat) : F) = ((1449613582 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 832 column11 1449613582 (by rfl) cell11_832
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((0 : Nat) : F) = ((547369941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 832 column12 547369941 (by rfl) cell12_832
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((0 : Nat) : F) = ((1621086153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 832 column13 1621086153 (by rfl) cell13_832
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((0 : Nat) : F) = ((266860322 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 832 column14 266860322 (by rfl) cell14_832
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 832) + ((1051521018 : Nat) : F) = ((450526803 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 832 column15 1546489432 (by rfl) cell15_832)).trans
      (checked_offset 1546489432 1051521018 450526803 1 PTOP.Satisfier.OffsetCertificate.offset36)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple860_1 : Fin 16 → F := fun i => (([1186265903,415151008,1902434632,1450931092,922955725,1977809658,160284130,1987330095,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint860_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 860)) = tuple860_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1186265903 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 860 column0 1186265903 (by rfl) cell0_860
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((415151008 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 860 column1 415151008 (by rfl) cell1_860
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1902434632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 860 column2 1902434632 (by rfl) cell2_860
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1450931092 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 860 column3 1450931092 (by rfl) cell3_860
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((922955725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 860 column4 922955725 (by rfl) cell4_860
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1977809658 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 860 column5 1977809658 (by rfl) cell5_860
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((160284130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 860 column6 160284130 (by rfl) cell6_860
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1987330095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 860 column7 1987330095 (by rfl) cell7_860
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple880_10 : Fin 16 → F := fun i => (([3101,3118,3135,3152,3169,3186,3203,3220,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint880_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 880)) = tuple880_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((3101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 880 column8 3101 (by rfl) cell8_880
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((3118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 880 column9 3118 (by rfl) cell9_880
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((3135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 880 column10 3135 (by rfl) cell10_880
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((3152 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 880 column11 3152 (by rfl) cell11_880
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((3169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 880 column12 3169 (by rfl) cell12_880
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((3186 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 880 column13 3186 (by rfl) cell13_880
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((3203 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 880 column14 3203 (by rfl) cell14_880
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((1051521018 : Nat) : F) = ((3220 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 880 column15 1095965849 (by rfl) cell15_880)).trans
      (checked_offset 1095965849 1051521018 3220 1 PTOP.Satisfier.OffsetCertificate.offset32)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple908_1 : Fin 16 → F := fun i => (([3201,3218,3235,3252,3269,3286,3303,3320,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint908_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 908)) = tuple908_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3201 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 908 column0 3201 (by rfl) cell0_908
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 908 column1 3218 (by rfl) cell1_908
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 908 column2 3235 (by rfl) cell2_908
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 908 column3 3252 (by rfl) cell3_908
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 908 column4 3269 (by rfl) cell4_908
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 908 column5 3286 (by rfl) cell5_908
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 908 column6 3303 (by rfl) cell6_908
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((3320 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 908 column7 3320 (by rfl) cell7_908
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple914_13 : Fin 16 → F := fun i => (([901,918,935,952,969,986,1003,1020,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint914_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 914)) = tuple914_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((901 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 914 column8 901 (by rfl) cell8_914
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((918 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 914 column9 918 (by rfl) cell9_914
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((935 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 914 column10 935 (by rfl) cell10_914
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((952 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 914 column11 952 (by rfl) cell11_914
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((969 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 914 column12 969 (by rfl) cell12_914
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((986 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 914 column13 986 (by rfl) cell13_914
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1003 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 914 column14 1003 (by rfl) cell14_914
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((1020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 914 column15 1020 (by rfl) cell15_914
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple921_12 : Fin 16 → F := fun i => (([1292573235,1255372443,1043307233,1891352131,920017154,1033317521,170537605,505604950,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint921_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 921)) = tuple921_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((1292573235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 921 column1 1292573235 (by rfl) cell1_921
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((1255372443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 921 column2 1255372443 (by rfl) cell2_921
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((1043307233 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 921 column3 1043307233 (by rfl) cell3_921
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((1891352131 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 921 column4 1891352131 (by rfl) cell4_921
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((920017154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 921 column5 920017154 (by rfl) cell5_921
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((1033317521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 921 column6 1033317521 (by rfl) cell6_921
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((170537605 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 921 column7 170537605 (by rfl) cell7_921
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((505604950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 921 column8 505604950 (by rfl) cell8_921
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple926_1 : Fin 16 → F := fun i => (([1088882418,1343804471,734616548,13922508,2033036789,781570573,1154493927,1197511955,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint926_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 926)) = tuple926_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1088882418 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 926 column0 1088882418 (by rfl) cell0_926
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1343804471 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 926 column1 1343804471 (by rfl) cell1_926
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((734616548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 926 column2 734616548 (by rfl) cell2_926
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((13922508 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 926 column3 13922508 (by rfl) cell3_926
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2033036789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 926 column4 2033036789 (by rfl) cell4_926
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((781570573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 926 column5 781570573 (by rfl) cell5_926
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1154493927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 926 column6 1154493927 (by rfl) cell6_926
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1197511955 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 926 column7 1197511955 (by rfl) cell7_926
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple930_13 : Fin 16 → F := fun i => (([2061,2078,2095,2112,2129,2146,2163,2180,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint930_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 930)) = tuple930_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2061 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 930 column8 2061 (by rfl) cell8_930
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 930 column9 2078 (by rfl) cell9_930
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 930 column10 2095 (by rfl) cell10_930
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2112 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 930 column11 2112 (by rfl) cell11_930
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2129 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 930 column12 2129 (by rfl) cell12_930
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2146 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 930 column13 2146 (by rfl) cell13_930
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2163 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 930 column14 2163 (by rfl) cell14_930
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 930 column15 2180 (by rfl) cell15_930
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple937_12 : Fin 16 → F := fun i => (([439700881,730194574,1601626633,1478607356,953523754,1749099081,333248178,1763090787,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint937_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 937)) = tuple937_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((439700881 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 937 column1 439700881 (by rfl) cell1_937
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((730194574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 937 column2 730194574 (by rfl) cell2_937
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1601626633 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 937 column3 1601626633 (by rfl) cell3_937
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1478607356 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 937 column4 1478607356 (by rfl) cell4_937
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((953523754 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 937 column5 953523754 (by rfl) cell5_937
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1749099081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 937 column6 1749099081 (by rfl) cell6_937
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((333248178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 937 column7 333248178 (by rfl) cell7_937
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1763090787 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 937 column8 1763090787 (by rfl) cell8_937
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple942_1 : Fin 16 → F := fun i => (([891777458,519287294,1981395871,1193798350,1897410699,1175699129,1224545956,757035799,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint942_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 942)) = tuple942_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((891777458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 942 column0 891777458 (by rfl) cell0_942
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((519287294 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 942 column1 519287294 (by rfl) cell1_942
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1981395871 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 942 column2 1981395871 (by rfl) cell2_942
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1193798350 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 942 column3 1193798350 (by rfl) cell3_942
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1897410699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 942 column4 1897410699 (by rfl) cell4_942
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1175699129 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 942 column5 1175699129 (by rfl) cell5_942
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1224545956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 942 column6 1224545956 (by rfl) cell6_942
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((757035799 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 942 column7 757035799 (by rfl) cell7_942
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple946_13 : Fin 16 → F := fun i => (([2141,2158,2175,2192,2209,2226,2243,2260,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint946_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 946)) = tuple946_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2141 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 946 column8 2141 (by rfl) cell8_946
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2158 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 946 column9 2158 (by rfl) cell9_946
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2175 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 946 column10 2175 (by rfl) cell10_946
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2192 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 946 column11 2192 (by rfl) cell11_946
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2209 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 946 column12 2209 (by rfl) cell12_946
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2226 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 946 column13 2226 (by rfl) cell13_946
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2243 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 946 column14 2243 (by rfl) cell14_946
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((2260 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 946 column15 2260 (by rfl) cell15_946
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple953_12 : Fin 16 → F := fun i => (([1563279367,1990384079,1317503545,1053962530,1761249440,14780773,549276084,1614233662,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint953_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 953)) = tuple953_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1563279367 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 953 column1 1563279367 (by rfl) cell1_953
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1990384079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 953 column2 1990384079 (by rfl) cell2_953
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1317503545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 953 column3 1317503545 (by rfl) cell3_953
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1053962530 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 953 column4 1053962530 (by rfl) cell4_953
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1761249440 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 953 column5 1761249440 (by rfl) cell5_953
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((14780773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 953 column6 14780773 (by rfl) cell6_953
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((549276084 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 953 column7 549276084 (by rfl) cell7_953
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1614233662 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 953 column8 1614233662 (by rfl) cell8_953
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple958_1 : Fin 16 → F := fun i => (([620824211,300099494,1668011682,374649414,1359169338,1742041081,1575185854,1782871725,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint958_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 958)) = tuple958_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((620824211 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 958 column0 620824211 (by rfl) cell0_958
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((300099494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 958 column1 300099494 (by rfl) cell1_958
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1668011682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 958 column2 1668011682 (by rfl) cell2_958
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((374649414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 958 column3 374649414 (by rfl) cell3_958
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1359169338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 958 column4 1359169338 (by rfl) cell4_958
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1742041081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 958 column5 1742041081 (by rfl) cell5_958
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1575185854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 958 column6 1575185854 (by rfl) cell6_958
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1782871725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 958 column7 1782871725 (by rfl) cell7_958
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple962_13 : Fin 16 → F := fun i => (([2221,2238,2255,2272,2289,2306,2323,2340,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint962_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 962)) = tuple962_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2221 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 962 column8 2221 (by rfl) cell8_962
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2238 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 962 column9 2238 (by rfl) cell9_962
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2255 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 962 column10 2255 (by rfl) cell10_962
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2272 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 962 column11 2272 (by rfl) cell11_962
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2289 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 962 column12 2289 (by rfl) cell12_962
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2306 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 962 column13 2306 (by rfl) cell13_962
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2323 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 962 column14 2323 (by rfl) cell14_962
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((2340 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 962 column15 2340 (by rfl) cell15_962
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple969_12 : Fin 16 → F := fun i => (([1675309617,1189999060,110604265,1111112896,1601727123,1630516452,660958964,1526316434,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint969_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 969)) = tuple969_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1675309617 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 969 column1 1675309617 (by rfl) cell1_969
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1189999060 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 969 column2 1189999060 (by rfl) cell2_969
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((110604265 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 969 column3 110604265 (by rfl) cell3_969
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1111112896 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 969 column4 1111112896 (by rfl) cell4_969
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1601727123 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 969 column5 1601727123 (by rfl) cell5_969
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1630516452 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 969 column6 1630516452 (by rfl) cell6_969
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((660958964 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 969 column7 660958964 (by rfl) cell7_969
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1526316434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 969 column8 1526316434 (by rfl) cell8_969
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple974_1 : Fin 16 → F := fun i => (([2281,2298,2315,2332,2349,2366,2383,2400,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint974_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 974)) = tuple974_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2281 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 974 column0 2281 (by rfl) cell0_974
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2298 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 974 column1 2298 (by rfl) cell1_974
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2315 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 974 column2 2315 (by rfl) cell2_974
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 974 column3 2332 (by rfl) cell3_974
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2349 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 974 column4 2349 (by rfl) cell4_974
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2366 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 974 column5 2366 (by rfl) cell5_974
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2383 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 974 column6 2383 (by rfl) cell6_974
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 974 column7 2400 (by rfl) cell7_974
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple978_13 : Fin 16 → F := fun i => (([2301,2318,2335,2352,2369,2386,2403,2420,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint978_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 978)) = tuple978_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2301 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 978 column8 2301 (by rfl) cell8_978
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2318 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 978 column9 2318 (by rfl) cell9_978
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 978 column10 2335 (by rfl) cell10_978
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2352 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 978 column11 2352 (by rfl) cell11_978
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2369 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 978 column12 2369 (by rfl) cell12_978
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2386 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 978 column13 2386 (by rfl) cell13_978
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2403 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 978 column14 2403 (by rfl) cell14_978
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((2420 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 978 column15 2420 (by rfl) cell15_978
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple985_12 : Fin 16 → F := fun i => (([2136837586,679543585,225002526,1101048270,2134488188,1020968422,1342497638,1907691591,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint985_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 985)) = tuple985_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((2136837586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 985 column1 2136837586 (by rfl) cell1_985
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((679543585 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 985 column2 679543585 (by rfl) cell2_985
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((225002526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 985 column3 225002526 (by rfl) cell3_985
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((1101048270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 985 column4 1101048270 (by rfl) cell4_985
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((2134488188 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 985 column5 2134488188 (by rfl) cell5_985
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((1020968422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 985 column6 1020968422 (by rfl) cell6_985
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((1342497638 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 985 column7 1342497638 (by rfl) cell7_985
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((1907691591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 985 column8 1907691591 (by rfl) cell8_985
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple990_1 : Fin 16 → F := fun i => (([2361,2378,2395,2412,2429,2446,2463,2480,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint990_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 990)) = tuple990_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2361 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 990 column0 2361 (by rfl) cell0_990
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2378 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 990 column1 2378 (by rfl) cell1_990
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2395 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 990 column2 2395 (by rfl) cell2_990
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2412 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 990 column3 2412 (by rfl) cell3_990
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2429 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 990 column4 2429 (by rfl) cell4_990
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2446 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 990 column5 2446 (by rfl) cell5_990
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2463 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 990 column6 2463 (by rfl) cell6_990
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2480 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 990 column7 2480 (by rfl) cell7_990
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple994_13 : Fin 16 → F := fun i => (([2381,2398,2415,2432,2449,2466,2483,2500,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint994_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 994)) = tuple994_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2381 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 994 column8 2381 (by rfl) cell8_994
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2398 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 994 column9 2398 (by rfl) cell9_994
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2415 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 994 column10 2415 (by rfl) cell10_994
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2432 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 994 column11 2432 (by rfl) cell11_994
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2449 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 994 column12 2449 (by rfl) cell12_994
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2466 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 994 column13 2466 (by rfl) cell13_994
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 994 column14 2483 (by rfl) cell14_994
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2500 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 994 column15 2500 (by rfl) cell15_994
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1001_12 : Fin 16 → F := fun i => (([1542818520,1882037664,1251951877,1554108809,81746851,159927545,2111428769,132405182,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1001_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1001)) = tuple1001_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1542818520 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1001 column1 1542818520 (by rfl) cell1_1001
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1882037664 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1001 column2 1882037664 (by rfl) cell2_1001
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1251951877 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1001 column3 1251951877 (by rfl) cell3_1001
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1554108809 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1001 column4 1554108809 (by rfl) cell4_1001
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((81746851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1001 column5 81746851 (by rfl) cell5_1001
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((159927545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1001 column6 159927545 (by rfl) cell6_1001
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((2111428769 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1001 column7 2111428769 (by rfl) cell7_1001
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((132405182 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1001 column8 132405182 (by rfl) cell8_1001
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1006_1 : Fin 16 → F := fun i => (([3201,3218,3235,3252,3269,3286,3303,3320,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1006_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1006)) = tuple1006_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3201 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1006 column0 3201 (by rfl) cell0_1006
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1006 column1 3218 (by rfl) cell1_1006
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1006 column2 3235 (by rfl) cell2_1006
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1006 column3 3252 (by rfl) cell3_1006
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1006 column4 3269 (by rfl) cell4_1006
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1006 column5 3286 (by rfl) cell5_1006
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1006 column6 3303 (by rfl) cell6_1006
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((3320 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1006 column7 3320 (by rfl) cell7_1006
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1012_7 : Fin 16 → F := fun i => (([400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1012_7 :
    R0P.copyPatternTuple (R0P.copyPatterns 7)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1012)) = tuple1012_7 := by
  funext i
  fin_cases i
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1012) + ((0 : Nat) : F) = ((400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1012 column10 400 (by rfl) cell10_1012
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1015_6 : Fin 16 → F := fun i => (([400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1015_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1015)) = tuple1015_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1015) + ((0 : Nat) : F) = ((400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1015 column0 400 (by rfl) cell0_1015
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1018_11 : Fin 16 → F := fun i => (([109581603,2018382657,1175266929,551563770,389056008,563172097,1431420963,351017421,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1018_11 :
    R0P.copyPatternTuple (R0P.copyPatterns 11)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1018)) = tuple1018_11 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((109581603 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1018 column2 109581603 (by rfl) cell2_1018
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((2018382657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1018 column3 2018382657 (by rfl) cell3_1018
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((1175266929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1018 column4 1175266929 (by rfl) cell4_1018
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((551563770 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1018 column5 551563770 (by rfl) cell5_1018
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((389056008 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1018 column6 389056008 (by rfl) cell6_1018
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((563172097 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1018 column7 563172097 (by rfl) cell7_1018
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((1431420963 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1018 column8 1431420963 (by rfl) cell8_1018
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((351017421 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1018 column9 351017421 (by rfl) cell9_1018
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
