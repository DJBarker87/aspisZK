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

def tuple27_0 : Fin 16 → F := fun i => (([1946206803,48538015,696994726,1059389847,1447429399,645037116,548601256,1757160991,810523887,1816883202,718849816,1097309788,53346212,255319321,163548979,897757192] : List Nat).getD i.val 0 : F)
theorem endpoint27_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 27)) = tuple27_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1946206803 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 27 column0 1946206803 (by rfl) cell0_27
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((48538015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 27 column1 48538015 (by rfl) cell1_27
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((696994726 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 27 column2 696994726 (by rfl) cell2_27
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1059389847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 27 column3 1059389847 (by rfl) cell3_27
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1447429399 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 27 column4 1447429399 (by rfl) cell4_27
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((645037116 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 27 column5 645037116 (by rfl) cell5_27
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((548601256 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 27 column6 548601256 (by rfl) cell6_27
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1757160991 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 27 column7 1757160991 (by rfl) cell7_27
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((810523887 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 27 column8 810523887 (by rfl) cell8_27
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1816883202 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 27 column9 1816883202 (by rfl) cell9_27
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((718849816 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 27 column10 718849816 (by rfl) cell10_27
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1097309788 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 27 column11 1097309788 (by rfl) cell11_27
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((53346212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 27 column12 53346212 (by rfl) cell12_27
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((255319321 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 27 column13 255319321 (by rfl) cell13_27
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((163548979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 27 column14 163548979 (by rfl) cell14_27
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((897757192 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 27 column15 897757192 (by rfl) cell15_27

def tuple44_2 : Fin 16 → F := fun i => (([101,118,135,152,169,186,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint44_2 :
    R0P.copyPatternTuple (R0P.copyPatterns 2)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 44)) = tuple44_2 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 44 column2 101 (by rfl) cell2_44
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 44 column3 118 (by rfl) cell3_44
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 44 column4 135 (by rfl) cell4_44
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((152 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 44 column5 152 (by rfl) cell5_44
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 44 column6 169 (by rfl) cell6_44
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((186 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 44 column7 186 (by rfl) cell7_44
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple60_4 : Fin 16 → F := fun i => (([203,220,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint60_4 :
    R0P.copyPatternTuple (R0P.copyPatterns 4)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 60)) = tuple60_4 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 60) + ((0 : Nat) : F) = ((203 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 60 column0 203 (by rfl) cell0_60
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 60) + ((0 : Nat) : F) = ((220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 60 column1 220 (by rfl) cell1_60
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple80_10 : Fin 16 → F := fun i => (([1055864870,1015153496,899228473,2043224478,1075657363,1804637297,712143154,1156362644,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint80_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 80)) = tuple80_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1055864870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 80 column8 1055864870 (by rfl) cell8_80
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1015153496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 80 column9 1015153496 (by rfl) cell9_80
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((899228473 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 80 column10 899228473 (by rfl) cell10_80
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((2043224478 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 80 column11 2043224478 (by rfl) cell11_80
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1075657363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 80 column12 1075657363 (by rfl) cell12_80
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1804637297 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 80 column13 1804637297 (by rfl) cell13_80
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((712143154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 80 column14 712143154 (by rfl) cell14_80
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((1051521018 : Nat) : F) = ((1156362644 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 80 column15 104841626 (by rfl) cell15_80)).trans
      (checked_offset 104841626 1051521018 1156362644 0 PTOP.Satisfier.OffsetCertificate.offset2)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple107_1 : Fin 16 → F := fun i => (([1088882418,1343804471,734616548,13922508,2033036789,781570573,1154493927,1197511955,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint107_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 107)) = tuple107_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((1088882418 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 107 column0 1088882418 (by rfl) cell0_107
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((1343804471 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 107 column1 1343804471 (by rfl) cell1_107
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((734616548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 107 column2 734616548 (by rfl) cell2_107
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((13922508 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 107 column3 13922508 (by rfl) cell3_107
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((2033036789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 107 column4 2033036789 (by rfl) cell4_107
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((781570573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 107 column5 781570573 (by rfl) cell5_107
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((1154493927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 107 column6 1154493927 (by rfl) cell6_107
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((1197511955 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 107 column7 1197511955 (by rfl) cell7_107
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple124_1 : Fin 16 → F := fun i => (([1088882418,1343804471,734616548,13922508,2033036789,781570573,1154493927,1197511955,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint124_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 124)) = tuple124_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1088882418 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 124 column0 1088882418 (by rfl) cell0_124
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1343804471 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 124 column1 1343804471 (by rfl) cell1_124
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((734616548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 124 column2 734616548 (by rfl) cell2_124
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((13922508 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 124 column3 13922508 (by rfl) cell3_124
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((2033036789 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 124 column4 2033036789 (by rfl) cell4_124
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((781570573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 124 column5 781570573 (by rfl) cell5_124
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1154493927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 124 column6 1154493927 (by rfl) cell6_124
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1197511955 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 124 column7 1197511955 (by rfl) cell7_124
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple144_10 : Fin 16 → F := fun i => (([2081,2098,2115,2132,2149,2166,2183,2200,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint144_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 144)) = tuple144_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((2081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 144 column8 2081 (by rfl) cell8_144
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((2098 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 144 column9 2098 (by rfl) cell9_144
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((2115 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 144 column10 2115 (by rfl) cell10_144
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((2132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 144 column11 2132 (by rfl) cell11_144
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((2149 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 144 column12 2149 (by rfl) cell12_144
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((2166 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 144 column13 2166 (by rfl) cell13_144
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((2183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 144 column14 2183 (by rfl) cell14_144
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((1051521018 : Nat) : F) = ((2200 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 144 column15 1095964829 (by rfl) cell15_144)).trans
      (checked_offset 1095964829 1051521018 2200 1 PTOP.Satisfier.OffsetCertificate.offset22)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple171_1 : Fin 16 → F := fun i => (([891777458,519287294,1981395871,1193798350,1897410699,1175699129,1224545956,757035799,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint171_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 171)) = tuple171_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((891777458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 171 column0 891777458 (by rfl) cell0_171
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((519287294 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 171 column1 519287294 (by rfl) cell1_171
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1981395871 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 171 column2 1981395871 (by rfl) cell2_171
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1193798350 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 171 column3 1193798350 (by rfl) cell3_171
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1897410699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 171 column4 1897410699 (by rfl) cell4_171
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1175699129 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 171 column5 1175699129 (by rfl) cell5_171
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1224545956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 171 column6 1224545956 (by rfl) cell6_171
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((757035799 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 171 column7 757035799 (by rfl) cell7_171
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple188_1 : Fin 16 → F := fun i => (([891777458,519287294,1981395871,1193798350,1897410699,1175699129,1224545956,757035799,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint188_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 188)) = tuple188_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((891777458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 188 column0 891777458 (by rfl) cell0_188
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((519287294 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 188 column1 519287294 (by rfl) cell1_188
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1981395871 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 188 column2 1981395871 (by rfl) cell2_188
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1193798350 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 188 column3 1193798350 (by rfl) cell3_188
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1897410699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 188 column4 1897410699 (by rfl) cell4_188
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1175699129 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 188 column5 1175699129 (by rfl) cell5_188
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1224545956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 188 column6 1224545956 (by rfl) cell6_188
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((757035799 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 188 column7 757035799 (by rfl) cell7_188
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple208_10 : Fin 16 → F := fun i => (([785640667,939877614,365887579,1554146132,884924304,1762346545,308452542,617980080,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint208_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 208)) = tuple208_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((785640667 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 208 column8 785640667 (by rfl) cell8_208
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((939877614 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 208 column9 939877614 (by rfl) cell9_208
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((365887579 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 208 column10 365887579 (by rfl) cell10_208
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((1554146132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 208 column11 1554146132 (by rfl) cell11_208
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((884924304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 208 column12 884924304 (by rfl) cell12_208
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((1762346545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 208 column13 1762346545 (by rfl) cell13_208
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((308452542 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 208 column14 308452542 (by rfl) cell14_208
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((1051521018 : Nat) : F) = ((617980080 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 208 column15 1713942709 (by rfl) cell15_208)).trans
      (checked_offset 1713942709 1051521018 617980080 1 PTOP.Satisfier.OffsetCertificate.offset39)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple235_1 : Fin 16 → F := fun i => (([620824211,300099494,1668011682,374649414,1359169338,1742041081,1575185854,1782871725,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint235_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 235)) = tuple235_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((620824211 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 235 column0 620824211 (by rfl) cell0_235
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((300099494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 235 column1 300099494 (by rfl) cell1_235
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((1668011682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 235 column2 1668011682 (by rfl) cell2_235
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((374649414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 235 column3 374649414 (by rfl) cell3_235
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((1359169338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 235 column4 1359169338 (by rfl) cell4_235
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((1742041081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 235 column5 1742041081 (by rfl) cell5_235
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((1575185854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 235 column6 1575185854 (by rfl) cell6_235
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((1782871725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 235 column7 1782871725 (by rfl) cell7_235
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple252_1 : Fin 16 → F := fun i => (([620824211,300099494,1668011682,374649414,1359169338,1742041081,1575185854,1782871725,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint252_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 252)) = tuple252_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((620824211 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 252 column0 620824211 (by rfl) cell0_252
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((300099494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 252 column1 300099494 (by rfl) cell1_252
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((1668011682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 252 column2 1668011682 (by rfl) cell2_252
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((374649414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 252 column3 374649414 (by rfl) cell3_252
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((1359169338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 252 column4 1359169338 (by rfl) cell4_252
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((1742041081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 252 column5 1742041081 (by rfl) cell5_252
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((1575185854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 252 column6 1575185854 (by rfl) cell6_252
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((1782871725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 252 column7 1782871725 (by rfl) cell7_252
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple272_10 : Fin 16 → F := fun i => (([2241,2258,2275,2292,2309,2326,2343,2360,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint272_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 272)) = tuple272_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2241 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 272 column8 2241 (by rfl) cell8_272
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 272 column9 2258 (by rfl) cell9_272
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2275 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 272 column10 2275 (by rfl) cell10_272
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2292 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 272 column11 2292 (by rfl) cell11_272
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 272 column12 2309 (by rfl) cell12_272
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2326 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 272 column13 2326 (by rfl) cell13_272
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2343 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 272 column14 2343 (by rfl) cell14_272
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((1051521018 : Nat) : F) = ((2360 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 272 column15 1095964989 (by rfl) cell15_272)).trans
      (checked_offset 1095964989 1051521018 2360 1 PTOP.Satisfier.OffsetCertificate.offset27)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple299_1 : Fin 16 → F := fun i => (([493855764,1737005017,1044011334,780794261,292608247,1805935865,972083531,346637554,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint299_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 299)) = tuple299_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((493855764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 299 column0 493855764 (by rfl) cell0_299
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1737005017 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 299 column1 1737005017 (by rfl) cell1_299
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1044011334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 299 column2 1044011334 (by rfl) cell2_299
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((780794261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 299 column3 780794261 (by rfl) cell3_299
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((292608247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 299 column4 292608247 (by rfl) cell4_299
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1805935865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 299 column5 1805935865 (by rfl) cell5_299
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((972083531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 299 column6 972083531 (by rfl) cell6_299
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((346637554 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 299 column7 346637554 (by rfl) cell7_299
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple316_1 : Fin 16 → F := fun i => (([2281,2298,2315,2332,2349,2366,2383,2400,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint316_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 316)) = tuple316_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2281 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 316 column0 2281 (by rfl) cell0_316
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2298 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 316 column1 2298 (by rfl) cell1_316
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2315 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 316 column2 2315 (by rfl) cell2_316
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 316 column3 2332 (by rfl) cell3_316
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2349 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 316 column4 2349 (by rfl) cell4_316
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2366 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 316 column5 2366 (by rfl) cell5_316
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2383 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 316 column6 2383 (by rfl) cell6_316
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 316 column7 2400 (by rfl) cell7_316
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple336_10 : Fin 16 → F := fun i => (([1275343547,688077093,1851184479,402597576,2135776699,632730450,2036489921,1092402184,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint336_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 336)) = tuple336_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((1275343547 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 336 column8 1275343547 (by rfl) cell8_336
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((688077093 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 336 column9 688077093 (by rfl) cell9_336
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((1851184479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 336 column10 1851184479 (by rfl) cell10_336
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((402597576 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 336 column11 402597576 (by rfl) cell11_336
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((2135776699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 336 column12 2135776699 (by rfl) cell12_336
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((632730450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 336 column13 632730450 (by rfl) cell13_336
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((2036489921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 336 column14 2036489921 (by rfl) cell14_336
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((1051521018 : Nat) : F) = ((1092402184 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 336 column15 40881166 (by rfl) cell15_336)).trans
      (checked_offset 40881166 1051521018 1092402184 0 PTOP.Satisfier.OffsetCertificate.offset0)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple363_1 : Fin 16 → F := fun i => (([2081739590,582598927,447833412,1551242300,10472096,1276966930,111682118,132339882,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint363_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 363)) = tuple363_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((2081739590 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 363 column0 2081739590 (by rfl) cell0_363
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((582598927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 363 column1 582598927 (by rfl) cell1_363
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((447833412 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 363 column2 447833412 (by rfl) cell2_363
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((1551242300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 363 column3 1551242300 (by rfl) cell3_363
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((10472096 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 363 column4 10472096 (by rfl) cell4_363
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((1276966930 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 363 column5 1276966930 (by rfl) cell5_363
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((111682118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 363 column6 111682118 (by rfl) cell6_363
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((132339882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 363 column7 132339882 (by rfl) cell7_363
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple380_1 : Fin 16 → F := fun i => (([2361,2378,2395,2412,2429,2446,2463,2480,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint380_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 380)) = tuple380_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2361 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 380 column0 2361 (by rfl) cell0_380
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2378 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 380 column1 2378 (by rfl) cell1_380
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2395 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 380 column2 2395 (by rfl) cell2_380
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2412 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 380 column3 2412 (by rfl) cell3_380
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2429 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 380 column4 2429 (by rfl) cell4_380
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2446 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 380 column5 2446 (by rfl) cell5_380
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2463 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 380 column6 2463 (by rfl) cell6_380
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2480 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 380 column7 2480 (by rfl) cell7_380
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple411_0 : Fin 16 → F := fun i => (([1509501854,1054326288,990027500,639862859,434148632,2026900882,821792967,1955070469,2126048206,1654414616,1959107133,943087239,609987601,1346814918,58140128,1000734734] : List Nat).getD i.val 0 : F)
theorem endpoint411_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 411)) = tuple411_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1509501854 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 411 column0 1509501854 (by rfl) cell0_411
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1054326288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 411 column1 1054326288 (by rfl) cell1_411
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((990027500 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 411 column2 990027500 (by rfl) cell2_411
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((639862859 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 411 column3 639862859 (by rfl) cell3_411
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((434148632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 411 column4 434148632 (by rfl) cell4_411
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((2026900882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 411 column5 2026900882 (by rfl) cell5_411
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((821792967 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 411 column6 821792967 (by rfl) cell6_411
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1955070469 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 411 column7 1955070469 (by rfl) cell7_411
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((2126048206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 411 column8 2126048206 (by rfl) cell8_411
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1654414616 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 411 column9 1654414616 (by rfl) cell9_411
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1959107133 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 411 column10 1959107133 (by rfl) cell10_411
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((943087239 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 411 column11 943087239 (by rfl) cell11_411
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((609987601 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 411 column12 609987601 (by rfl) cell12_411
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1346814918 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 411 column13 1346814918 (by rfl) cell13_411
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((58140128 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 411 column14 58140128 (by rfl) cell14_411
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1000734734 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 411 column15 1000734734 (by rfl) cell15_411

def tuple428_5 : Fin 16 → F := fun i => (([203,220,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint428_5 :
    R0P.copyPatternTuple (R0P.copyPatterns 5)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 428)) = tuple428_5 := by
  funext i
  fin_cases i
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((203 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 428 column6 203 (by rfl) cell6_428
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 428 column7 220 (by rfl) cell7_428
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple460_6 : Fin 16 → F := fun i => (([600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint460_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 460)) = tuple460_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 460) + ((0 : Nat) : F) = ((600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 460 column0 600 (by rfl) cell0_460
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple496_0 : Fin 16 → F := fun i => (([820016234,1956929333,1636680544,160014571,2049519928,517510962,7711739,2135764756,1052160426,1760438459,984102268,2100198862,1388088310,2056866746,1028884314,340520453] : List Nat).getD i.val 0 : F)
theorem endpoint496_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 496)) = tuple496_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((820016234 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 496 column0 820016234 (by rfl) cell0_496
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1956929333 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 496 column1 1956929333 (by rfl) cell1_496
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1636680544 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 496 column2 1636680544 (by rfl) cell2_496
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((160014571 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 496 column3 160014571 (by rfl) cell3_496
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((2049519928 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 496 column4 2049519928 (by rfl) cell4_496
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((517510962 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 496 column5 517510962 (by rfl) cell5_496
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((7711739 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 496 column6 7711739 (by rfl) cell6_496
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((2135764756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 496 column7 2135764756 (by rfl) cell7_496
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1052160426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 496 column8 1052160426 (by rfl) cell8_496
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1760438459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 496 column9 1760438459 (by rfl) cell9_496
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((984102268 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 496 column10 984102268 (by rfl) cell10_496
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((2100198862 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 496 column11 2100198862 (by rfl) cell11_496
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1388088310 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 496 column12 1388088310 (by rfl) cell12_496
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((2056866746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 496 column13 2056866746 (by rfl) cell13_496
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1028884314 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 496 column14 1028884314 (by rfl) cell14_496
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((340520453 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 496 column15 340520453 (by rfl) cell15_496

def tuple523_1 : Fin 16 → F := fun i => (([109581603,2018382657,1175266929,551563770,389056008,563172097,1431420963,351017421,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint523_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 523)) = tuple523_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((109581603 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 523 column0 109581603 (by rfl) cell0_523
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((2018382657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 523 column1 2018382657 (by rfl) cell1_523
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((1175266929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 523 column2 1175266929 (by rfl) cell2_523
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((551563770 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 523 column3 551563770 (by rfl) cell3_523
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((389056008 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 523 column4 389056008 (by rfl) cell4_523
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((563172097 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 523 column5 563172097 (by rfl) cell5_523
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((1431420963 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 523 column6 1431420963 (by rfl) cell6_523
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((351017421 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 523 column7 351017421 (by rfl) cell7_523
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple544_10 : Fin 16 → F := fun i => (([1438900896,782233260,1544844157,891350894,986827501,300047813,266092546,1155026732,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint544_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 544)) = tuple544_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((1438900896 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 544 column8 1438900896 (by rfl) cell8_544
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((782233260 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 544 column9 782233260 (by rfl) cell9_544
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((1544844157 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 544 column10 1544844157 (by rfl) cell10_544
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((891350894 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 544 column11 891350894 (by rfl) cell11_544
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((986827501 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 544 column12 986827501 (by rfl) cell12_544
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((300047813 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 544 column13 300047813 (by rfl) cell13_544
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((266092546 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 544 column14 266092546 (by rfl) cell14_544
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((1051521018 : Nat) : F) = ((1155026732 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 544 column15 103505714 (by rfl) cell15_544)).trans
      (checked_offset 103505714 1051521018 1155026732 0 PTOP.Satisfier.OffsetCertificate.offset1)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple571_1 : Fin 16 → F := fun i => (([1133998657,190536997,632216762,2145002820,1218690534,1341831920,1813986794,962659369,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint571_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 571)) = tuple571_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((1133998657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 571 column0 1133998657 (by rfl) cell0_571
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((190536997 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 571 column1 190536997 (by rfl) cell1_571
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((632216762 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 571 column2 632216762 (by rfl) cell2_571
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((2145002820 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 571 column3 2145002820 (by rfl) cell3_571
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((1218690534 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 571 column4 1218690534 (by rfl) cell4_571
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((1341831920 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 571 column5 1341831920 (by rfl) cell5_571
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((1813986794 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 571 column6 1813986794 (by rfl) cell6_571
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((962659369 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 571 column7 962659369 (by rfl) cell7_571
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple588_1 : Fin 16 → F := fun i => (([1133998657,190536997,632216762,2145002820,1218690534,1341831920,1813986794,962659369,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint588_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 588)) = tuple588_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((1133998657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 588 column0 1133998657 (by rfl) cell0_588
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((190536997 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 588 column1 190536997 (by rfl) cell1_588
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((632216762 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 588 column2 632216762 (by rfl) cell2_588
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((2145002820 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 588 column3 2145002820 (by rfl) cell3_588
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((1218690534 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 588 column4 1218690534 (by rfl) cell4_588
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((1341831920 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 588 column5 1341831920 (by rfl) cell5_588
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((1813986794 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 588 column6 1813986794 (by rfl) cell6_588
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((962659369 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 588 column7 962659369 (by rfl) cell7_588
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple608_10 : Fin 16 → F := fun i => (([1410054462,673771449,940847521,274330358,1719505495,1690439941,203201419,1855504616,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint608_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 608)) = tuple608_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((0 : Nat) : F) = ((1410054462 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 608 column8 1410054462 (by rfl) cell8_608
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((0 : Nat) : F) = ((673771449 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 608 column9 673771449 (by rfl) cell9_608
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((0 : Nat) : F) = ((940847521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 608 column10 940847521 (by rfl) cell10_608
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((0 : Nat) : F) = ((274330358 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 608 column11 274330358 (by rfl) cell11_608
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((0 : Nat) : F) = ((1719505495 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 608 column12 1719505495 (by rfl) cell12_608
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((0 : Nat) : F) = ((1690439941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 608 column13 1690439941 (by rfl) cell13_608
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((0 : Nat) : F) = ((203201419 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 608 column14 203201419 (by rfl) cell14_608
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 608) + ((1051521018 : Nat) : F) = ((1855504616 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 608 column15 803983598 (by rfl) cell15_608)).trans
      (checked_offset 803983598 1051521018 1855504616 0 PTOP.Satisfier.OffsetCertificate.offset14)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple635_1 : Fin 16 → F := fun i => (([874162269,1451641120,2103371390,1001754857,1905791956,1847859879,128353993,1497851806,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint635_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 635)) = tuple635_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((874162269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 635 column0 874162269 (by rfl) cell0_635
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((1451641120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 635 column1 1451641120 (by rfl) cell1_635
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((2103371390 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 635 column2 2103371390 (by rfl) cell2_635
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((1001754857 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 635 column3 1001754857 (by rfl) cell3_635
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((1905791956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 635 column4 1905791956 (by rfl) cell4_635
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((1847859879 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 635 column5 1847859879 (by rfl) cell5_635
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((128353993 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 635 column6 128353993 (by rfl) cell6_635
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((1497851806 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 635 column7 1497851806 (by rfl) cell7_635
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple652_1 : Fin 16 → F := fun i => (([874162269,1451641120,2103371390,1001754857,1905791956,1847859879,128353993,1497851806,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint652_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 652)) = tuple652_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((874162269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 652 column0 874162269 (by rfl) cell0_652
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((1451641120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 652 column1 1451641120 (by rfl) cell1_652
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((2103371390 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 652 column2 2103371390 (by rfl) cell2_652
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((1001754857 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 652 column3 1001754857 (by rfl) cell3_652
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((1905791956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 652 column4 1905791956 (by rfl) cell4_652
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((1847859879 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 652 column5 1847859879 (by rfl) cell5_652
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((128353993 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 652 column6 128353993 (by rfl) cell6_652
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((1497851806 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 652 column7 1497851806 (by rfl) cell7_652
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple672_10 : Fin 16 → F := fun i => (([27092219,1272373356,998194489,1458413288,887470405,1204987730,864453460,553704718,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint672_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 672)) = tuple672_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((0 : Nat) : F) = ((27092219 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 672 column8 27092219 (by rfl) cell8_672
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((0 : Nat) : F) = ((1272373356 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 672 column9 1272373356 (by rfl) cell9_672
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((0 : Nat) : F) = ((998194489 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 672 column10 998194489 (by rfl) cell10_672
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((0 : Nat) : F) = ((1458413288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 672 column11 1458413288 (by rfl) cell11_672
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((0 : Nat) : F) = ((887470405 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 672 column12 887470405 (by rfl) cell12_672
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((0 : Nat) : F) = ((1204987730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 672 column13 1204987730 (by rfl) cell13_672
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((0 : Nat) : F) = ((864453460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 672 column14 864453460 (by rfl) cell14_672
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 672) + ((1051521018 : Nat) : F) = ((553704718 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 672 column15 1649667347 (by rfl) cell15_672)).trans
      (checked_offset 1649667347 1051521018 553704718 1 PTOP.Satisfier.OffsetCertificate.offset37)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple699_1 : Fin 16 → F := fun i => (([1483663627,500119681,2118402728,174107570,654106964,85317403,1579623758,1770549948,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint699_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 699)) = tuple699_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((1483663627 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 699 column0 1483663627 (by rfl) cell0_699
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((500119681 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 699 column1 500119681 (by rfl) cell1_699
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((2118402728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 699 column2 2118402728 (by rfl) cell2_699
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((174107570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 699 column3 174107570 (by rfl) cell3_699
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((654106964 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 699 column4 654106964 (by rfl) cell4_699
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((85317403 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 699 column5 85317403 (by rfl) cell5_699
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((1579623758 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 699 column6 1579623758 (by rfl) cell6_699
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((1770549948 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 699 column7 1770549948 (by rfl) cell7_699
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple716_1 : Fin 16 → F := fun i => (([1483663627,500119681,2118402728,174107570,654106964,85317403,1579623758,1770549948,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint716_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 716)) = tuple716_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((1483663627 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 716 column0 1483663627 (by rfl) cell0_716
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((500119681 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 716 column1 500119681 (by rfl) cell1_716
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((2118402728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 716 column2 2118402728 (by rfl) cell2_716
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((174107570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 716 column3 174107570 (by rfl) cell3_716
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((654106964 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 716 column4 654106964 (by rfl) cell4_716
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((85317403 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 716 column5 85317403 (by rfl) cell5_716
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((1579623758 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 716 column6 1579623758 (by rfl) cell6_716
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((1770549948 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 716 column7 1770549948 (by rfl) cell7_716
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple736_10 : Fin 16 → F := fun i => (([2118470693,1706590589,2128512933,167263577,409542414,1323179656,1880070613,2053396184,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint736_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 736)) = tuple736_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((0 : Nat) : F) = ((2118470693 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 736 column8 2118470693 (by rfl) cell8_736
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((0 : Nat) : F) = ((1706590589 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 736 column9 1706590589 (by rfl) cell9_736
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((0 : Nat) : F) = ((2128512933 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 736 column10 2128512933 (by rfl) cell10_736
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((0 : Nat) : F) = ((167263577 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 736 column11 167263577 (by rfl) cell11_736
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((0 : Nat) : F) = ((409542414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 736 column12 409542414 (by rfl) cell12_736
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((0 : Nat) : F) = ((1323179656 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 736 column13 1323179656 (by rfl) cell13_736
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((0 : Nat) : F) = ((1880070613 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 736 column14 1880070613 (by rfl) cell14_736
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 736) + ((1051521018 : Nat) : F) = ((2053396184 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 736 column15 1001875166 (by rfl) cell15_736)).trans
      (checked_offset 1001875166 1051521018 2053396184 0 PTOP.Satisfier.OffsetCertificate.offset16)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple763_1 : Fin 16 → F := fun i => (([126701447,2048228689,1569040746,816942090,934340682,707737539,1640113194,1531834504,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint763_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 763)) = tuple763_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((126701447 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 763 column0 126701447 (by rfl) cell0_763
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((2048228689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 763 column1 2048228689 (by rfl) cell1_763
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1569040746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 763 column2 1569040746 (by rfl) cell2_763
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((816942090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 763 column3 816942090 (by rfl) cell3_763
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((934340682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 763 column4 934340682 (by rfl) cell4_763
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((707737539 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 763 column5 707737539 (by rfl) cell5_763
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1640113194 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 763 column6 1640113194 (by rfl) cell6_763
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1531834504 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 763 column7 1531834504 (by rfl) cell7_763
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple780_1 : Fin 16 → F := fun i => (([126701447,2048228689,1569040746,816942090,934340682,707737539,1640113194,1531834504,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint780_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 780)) = tuple780_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((126701447 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 780 column0 126701447 (by rfl) cell0_780
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((2048228689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 780 column1 2048228689 (by rfl) cell1_780
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1569040746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 780 column2 1569040746 (by rfl) cell2_780
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((816942090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 780 column3 816942090 (by rfl) cell3_780
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((934340682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 780 column4 934340682 (by rfl) cell4_780
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((707737539 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 780 column5 707737539 (by rfl) cell5_780
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1640113194 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 780 column6 1640113194 (by rfl) cell6_780
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1531834504 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 780 column7 1531834504 (by rfl) cell7_780
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple800_10 : Fin 16 → F := fun i => (([1127845264,662862400,84021756,995080286,1419670571,1966281459,837284626,2083375353,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint800_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 800)) = tuple800_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((0 : Nat) : F) = ((1127845264 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 800 column8 1127845264 (by rfl) cell8_800
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((0 : Nat) : F) = ((662862400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 800 column9 662862400 (by rfl) cell9_800
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((0 : Nat) : F) = ((84021756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 800 column10 84021756 (by rfl) cell10_800
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((0 : Nat) : F) = ((995080286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 800 column11 995080286 (by rfl) cell11_800
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((0 : Nat) : F) = ((1419670571 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 800 column12 1419670571 (by rfl) cell12_800
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((0 : Nat) : F) = ((1966281459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 800 column13 1966281459 (by rfl) cell13_800
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((0 : Nat) : F) = ((837284626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 800 column14 837284626 (by rfl) cell14_800
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 800) + ((1051521018 : Nat) : F) = ((2083375353 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 800 column15 1031854335 (by rfl) cell15_800)).trans
      (checked_offset 1031854335 1051521018 2083375353 0 PTOP.Satisfier.OffsetCertificate.offset17)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple827_1 : Fin 16 → F := fun i => (([1660714618,58624303,617770228,599383446,771361068,1834589194,51322319,276611708,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint827_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 827)) = tuple827_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1660714618 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 827 column0 1660714618 (by rfl) cell0_827
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((58624303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 827 column1 58624303 (by rfl) cell1_827
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((617770228 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 827 column2 617770228 (by rfl) cell2_827
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((599383446 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 827 column3 599383446 (by rfl) cell3_827
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((771361068 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 827 column4 771361068 (by rfl) cell4_827
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1834589194 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 827 column5 1834589194 (by rfl) cell5_827
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((51322319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 827 column6 51322319 (by rfl) cell6_827
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((276611708 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 827 column7 276611708 (by rfl) cell7_827
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple844_1 : Fin 16 → F := fun i => (([1660714618,58624303,617770228,599383446,771361068,1834589194,51322319,276611708,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint844_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 844)) = tuple844_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1660714618 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 844 column0 1660714618 (by rfl) cell0_844
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((58624303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 844 column1 58624303 (by rfl) cell1_844
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((617770228 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 844 column2 617770228 (by rfl) cell2_844
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((599383446 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 844 column3 599383446 (by rfl) cell3_844
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((771361068 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 844 column4 771361068 (by rfl) cell4_844
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1834589194 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 844 column5 1834589194 (by rfl) cell5_844
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((51322319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 844 column6 51322319 (by rfl) cell6_844
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((276611708 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 844 column7 276611708 (by rfl) cell7_844
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple875_1 : Fin 16 → F := fun i => (([1542818520,1882037664,1251951877,1554108809,81746851,159927545,2111428769,132405182,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint875_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 875)) = tuple875_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1542818520 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 875 column0 1542818520 (by rfl) cell0_875
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1882037664 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 875 column1 1882037664 (by rfl) cell1_875
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1251951877 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 875 column2 1251951877 (by rfl) cell2_875
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1554108809 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 875 column3 1554108809 (by rfl) cell3_875
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((81746851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 875 column4 81746851 (by rfl) cell4_875
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((159927545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 875 column5 159927545 (by rfl) cell5_875
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((2111428769 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 875 column6 2111428769 (by rfl) cell6_875
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((132405182 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 875 column7 132405182 (by rfl) cell7_875
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple892_1 : Fin 16 → F := fun i => (([1542818520,1882037664,1251951877,1554108809,81746851,159927545,2111428769,132405182,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint892_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 892)) = tuple892_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1542818520 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 892 column0 1542818520 (by rfl) cell0_892
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1882037664 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 892 column1 1882037664 (by rfl) cell1_892
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1251951877 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 892 column2 1251951877 (by rfl) cell2_892
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1554108809 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 892 column3 1554108809 (by rfl) cell3_892
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((81746851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 892 column4 81746851 (by rfl) cell4_892
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((159927545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 892 column5 159927545 (by rfl) cell5_892
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((2111428769 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 892 column6 2111428769 (by rfl) cell6_892
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((132405182 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 892 column7 132405182 (by rfl) cell7_892
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple913_12 : Fin 16 → F := fun i => (([2028667570,45893279,894642502,1930282162,1562116262,823639309,745717450,1034934647,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint913_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 913)) = tuple913_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((2028667570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 913 column1 2028667570 (by rfl) cell1_913
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((45893279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 913 column2 45893279 (by rfl) cell2_913
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((894642502 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 913 column3 894642502 (by rfl) cell3_913
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((1930282162 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 913 column4 1930282162 (by rfl) cell4_913
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((1562116262 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 913 column5 1562116262 (by rfl) cell5_913
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((823639309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 913 column6 823639309 (by rfl) cell6_913
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((745717450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 913 column7 745717450 (by rfl) cell7_913
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((1034934647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 913 column8 1034934647 (by rfl) cell8_913
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple918_1 : Fin 16 → F := fun i => (([2001,2018,2035,2052,2069,2086,2103,2120,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint918_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 918)) = tuple918_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 918 column0 2001 (by rfl) cell0_918
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2018 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 918 column1 2018 (by rfl) cell1_918
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2035 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 918 column2 2035 (by rfl) cell2_918
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2052 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 918 column3 2052 (by rfl) cell3_918
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2069 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 918 column4 2069 (by rfl) cell4_918
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2086 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 918 column5 2086 (by rfl) cell5_918
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2103 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 918 column6 2103 (by rfl) cell6_918
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 918 column7 2120 (by rfl) cell7_918
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple922_13 : Fin 16 → F := fun i => (([2021,2038,2055,2072,2089,2106,2123,2140,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint922_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 922)) = tuple922_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2021 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 922 column8 2021 (by rfl) cell8_922
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2038 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 922 column9 2038 (by rfl) cell9_922
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2055 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 922 column10 2055 (by rfl) cell10_922
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2072 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 922 column11 2072 (by rfl) cell11_922
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2089 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 922 column12 2089 (by rfl) cell12_922
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2106 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 922 column13 2106 (by rfl) cell13_922
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2123 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 922 column14 2123 (by rfl) cell14_922
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((2140 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 922 column15 2140 (by rfl) cell15_922
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple929_12 : Fin 16 → F := fun i => (([600625215,237354909,439972622,263907834,1075778621,569932161,1744169643,1373371366,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint929_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 929)) = tuple929_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((600625215 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 929 column1 600625215 (by rfl) cell1_929
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((237354909 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 929 column2 237354909 (by rfl) cell2_929
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((439972622 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 929 column3 439972622 (by rfl) cell3_929
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((263907834 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 929 column4 263907834 (by rfl) cell4_929
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1075778621 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 929 column5 1075778621 (by rfl) cell5_929
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((569932161 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 929 column6 569932161 (by rfl) cell6_929
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1744169643 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 929 column7 1744169643 (by rfl) cell7_929
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1373371366 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 929 column8 1373371366 (by rfl) cell8_929
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple934_1 : Fin 16 → F := fun i => (([1180202183,1734852885,1208353062,189889914,943421826,507090805,389529953,896398700,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint934_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 934)) = tuple934_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1180202183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 934 column0 1180202183 (by rfl) cell0_934
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1734852885 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 934 column1 1734852885 (by rfl) cell1_934
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1208353062 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 934 column2 1208353062 (by rfl) cell2_934
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((189889914 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 934 column3 189889914 (by rfl) cell3_934
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((943421826 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 934 column4 943421826 (by rfl) cell4_934
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((507090805 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 934 column5 507090805 (by rfl) cell5_934
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((389529953 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 934 column6 389529953 (by rfl) cell6_934
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((896398700 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 934 column7 896398700 (by rfl) cell7_934
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple938_13 : Fin 16 → F := fun i => (([439700881,730194574,1601626633,1478607356,953523754,1749099081,333248178,1763090787,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint938_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 938)) = tuple938_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((439700881 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 938 column8 439700881 (by rfl) cell8_938
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((730194574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 938 column9 730194574 (by rfl) cell9_938
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1601626633 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 938 column10 1601626633 (by rfl) cell10_938
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1478607356 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 938 column11 1478607356 (by rfl) cell11_938
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((953523754 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 938 column12 953523754 (by rfl) cell12_938
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1749099081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 938 column13 1749099081 (by rfl) cell13_938
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((333248178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 938 column14 333248178 (by rfl) cell14_938
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1763090787 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 938 column15 1763090787 (by rfl) cell15_938
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple945_12 : Fin 16 → F := fun i => (([1134127212,1758195919,1492236623,1856566444,896074385,533821444,2118230281,1863638021,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint945_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 945)) = tuple945_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1134127212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 945 column1 1134127212 (by rfl) cell1_945
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1758195919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 945 column2 1758195919 (by rfl) cell2_945
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1492236623 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 945 column3 1492236623 (by rfl) cell3_945
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1856566444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 945 column4 1856566444 (by rfl) cell4_945
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((896074385 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 945 column5 896074385 (by rfl) cell5_945
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((533821444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 945 column6 533821444 (by rfl) cell6_945
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((2118230281 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 945 column7 2118230281 (by rfl) cell7_945
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1863638021 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 945 column8 1863638021 (by rfl) cell8_945
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple950_1 : Fin 16 → F := fun i => (([2161,2178,2195,2212,2229,2246,2263,2280,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint950_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 950)) = tuple950_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2161 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 950 column0 2161 (by rfl) cell0_950
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 950 column1 2178 (by rfl) cell1_950
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2195 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 950 column2 2195 (by rfl) cell2_950
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 950 column3 2212 (by rfl) cell3_950
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2229 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 950 column4 2229 (by rfl) cell4_950
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2246 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 950 column5 2246 (by rfl) cell5_950
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2263 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 950 column6 2263 (by rfl) cell6_950
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((2280 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 950 column7 2280 (by rfl) cell7_950
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple954_13 : Fin 16 → F := fun i => (([1563279367,1990384079,1317503545,1053962530,1761249440,14780773,549276084,1614233662,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint954_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 954)) = tuple954_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1563279367 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 954 column8 1563279367 (by rfl) cell8_954
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1990384079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 954 column9 1990384079 (by rfl) cell9_954
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1317503545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 954 column10 1317503545 (by rfl) cell10_954
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1053962530 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 954 column11 1053962530 (by rfl) cell11_954
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1761249440 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 954 column12 1761249440 (by rfl) cell12_954
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((14780773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 954 column13 14780773 (by rfl) cell13_954
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((549276084 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 954 column14 549276084 (by rfl) cell14_954
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1614233662 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 954 column15 1614233662 (by rfl) cell15_954
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple961_12 : Fin 16 → F := fun i => (([1843107484,377090426,1232835735,1598963180,1994057985,1261374148,1230772006,1621463387,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint961_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 961)) = tuple961_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1843107484 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 961 column1 1843107484 (by rfl) cell1_961
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((377090426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 961 column2 377090426 (by rfl) cell2_961
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1232835735 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 961 column3 1232835735 (by rfl) cell3_961
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1598963180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 961 column4 1598963180 (by rfl) cell4_961
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1994057985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 961 column5 1994057985 (by rfl) cell5_961
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1261374148 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 961 column6 1261374148 (by rfl) cell6_961
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1230772006 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 961 column7 1230772006 (by rfl) cell7_961
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1621463387 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 961 column8 1621463387 (by rfl) cell8_961
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple966_1 : Fin 16 → F := fun i => (([784754526,653487580,1331396859,1248357024,70404971,1215624494,880337038,1016952666,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint966_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 966)) = tuple966_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((784754526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 966 column0 784754526 (by rfl) cell0_966
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((653487580 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 966 column1 653487580 (by rfl) cell1_966
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1331396859 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 966 column2 1331396859 (by rfl) cell2_966
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1248357024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 966 column3 1248357024 (by rfl) cell3_966
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((70404971 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 966 column4 70404971 (by rfl) cell4_966
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1215624494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 966 column5 1215624494 (by rfl) cell5_966
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((880337038 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 966 column6 880337038 (by rfl) cell6_966
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1016952666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 966 column7 1016952666 (by rfl) cell7_966
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple970_13 : Fin 16 → F := fun i => (([2261,2278,2295,2312,2329,2346,2363,2380,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint970_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 970)) = tuple970_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 970 column8 2261 (by rfl) cell8_970
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2278 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 970 column9 2278 (by rfl) cell9_970
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 970 column10 2295 (by rfl) cell10_970
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2312 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 970 column11 2312 (by rfl) cell11_970
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2329 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 970 column12 2329 (by rfl) cell12_970
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2346 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 970 column13 2346 (by rfl) cell13_970
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 970 column14 2363 (by rfl) cell14_970
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2380 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 970 column15 2380 (by rfl) cell15_970
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple977_12 : Fin 16 → F := fun i => (([516145591,463254876,1878652377,174797573,1017414220,839141147,732445005,1267400728,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint977_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 977)) = tuple977_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((516145591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 977 column1 516145591 (by rfl) cell1_977
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((463254876 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 977 column2 463254876 (by rfl) cell2_977
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((1878652377 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 977 column3 1878652377 (by rfl) cell3_977
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((174797573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 977 column4 174797573 (by rfl) cell4_977
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((1017414220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 977 column5 1017414220 (by rfl) cell5_977
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((839141147 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 977 column6 839141147 (by rfl) cell6_977
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((732445005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 977 column7 732445005 (by rfl) cell7_977
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((1267400728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 977 column8 1267400728 (by rfl) cell8_977
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple982_1 : Fin 16 → F := fun i => (([2321,2338,2355,2372,2389,2406,2423,2440,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint982_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 982)) = tuple982_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2321 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 982 column0 2321 (by rfl) cell0_982
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 982 column1 2338 (by rfl) cell1_982
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2355 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 982 column2 2355 (by rfl) cell2_982
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2372 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 982 column3 2372 (by rfl) cell3_982
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2389 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 982 column4 2389 (by rfl) cell4_982
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2406 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 982 column5 2406 (by rfl) cell5_982
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2423 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 982 column6 2423 (by rfl) cell6_982
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((2440 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 982 column7 2440 (by rfl) cell7_982
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple986_13 : Fin 16 → F := fun i => (([2341,2358,2375,2392,2409,2426,2443,2460,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint986_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 986)) = tuple986_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2341 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 986 column8 2341 (by rfl) cell8_986
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2358 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 986 column9 2358 (by rfl) cell9_986
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2375 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 986 column10 2375 (by rfl) cell10_986
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2392 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 986 column11 2392 (by rfl) cell11_986
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2409 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 986 column12 2409 (by rfl) cell12_986
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 986 column13 2426 (by rfl) cell13_986
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 986 column14 2443 (by rfl) cell14_986
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 986 column15 2460 (by rfl) cell15_986
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple993_12 : Fin 16 → F := fun i => (([1272212618,615811090,570892109,1073257360,1217412274,1723220283,85709078,537745032,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint993_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 993)) = tuple993_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1272212618 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 993 column1 1272212618 (by rfl) cell1_993
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((615811090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 993 column2 615811090 (by rfl) cell2_993
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((570892109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 993 column3 570892109 (by rfl) cell3_993
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1073257360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 993 column4 1073257360 (by rfl) cell4_993
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1217412274 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 993 column5 1217412274 (by rfl) cell5_993
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1723220283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 993 column6 1723220283 (by rfl) cell6_993
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((85709078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 993 column7 85709078 (by rfl) cell7_993
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((537745032 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 993 column8 537745032 (by rfl) cell8_993
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple998_1 : Fin 16 → F := fun i => (([3001,3018,3035,3052,3069,3086,3103,3120,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint998_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 998)) = tuple998_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 998 column0 3001 (by rfl) cell0_998
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3018 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 998 column1 3018 (by rfl) cell1_998
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3035 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 998 column2 3035 (by rfl) cell2_998
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3052 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 998 column3 3052 (by rfl) cell3_998
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3069 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 998 column4 3069 (by rfl) cell4_998
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3086 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 998 column5 3086 (by rfl) cell5_998
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3103 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 998 column6 3103 (by rfl) cell6_998
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 998 column7 3120 (by rfl) cell7_998
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1002_13 : Fin 16 → F := fun i => (([3101,3118,3135,3152,3169,3186,3203,3220,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1002_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1002)) = tuple1002_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1002 column8 3101 (by rfl) cell8_1002
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1002 column9 3118 (by rfl) cell9_1002
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1002 column10 3135 (by rfl) cell10_1002
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3152 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 1002 column11 3152 (by rfl) cell11_1002
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 1002 column12 3169 (by rfl) cell12_1002
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3186 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 1002 column13 3186 (by rfl) cell13_1002
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3203 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 1002 column14 3203 (by rfl) cell14_1002
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((3220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 1002 column15 3220 (by rfl) cell15_1002
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1008_7 : Fin 16 → F := fun i => (([1000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1008_7 :
    R0P.copyPatternTuple (R0P.copyPatterns 7)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1008)) = tuple1008_7 := by
  funext i
  fin_cases i
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1008) + ((0 : Nat) : F) = ((1000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1008 column10 1000 (by rfl) cell10_1008
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1014_8 : Fin 16 → F := fun i => (([600,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1014_8 :
    R0P.copyPatternTuple (R0P.copyPatterns 8)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1014)) = tuple1014_8 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1014) + ((0 : Nat) : F) = ((600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1014 column1 600 (by rfl) cell1_1014
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1017_7 : Fin 16 → F := fun i => (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1017_7 :
    R0P.copyPatternTuple (R0P.copyPatterns 7)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1017)) = tuple1017_7 := by
  funext i
  fin_cases i
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1017) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1017 column10 0 (by rfl) cell10_1017
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
