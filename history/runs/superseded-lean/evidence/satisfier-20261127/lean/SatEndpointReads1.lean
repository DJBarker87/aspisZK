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

def tuple12_1 : Fin 16 → F := fun i => (([11,28,45,62,79,96,113,130,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint12_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 12)) = tuple12_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((11 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 12 column0 11 (by rfl) cell0_12
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((28 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 12 column1 28 (by rfl) cell1_12
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((45 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 12 column2 45 (by rfl) cell2_12
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((62 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 12 column3 62 (by rfl) cell3_12
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((79 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 12 column4 79 (by rfl) cell4_12
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((96 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 12 column5 96 (by rfl) cell5_12
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((113 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 12 column6 113 (by rfl) cell6_12
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 12 column7 130 (by rfl) cell7_12
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple43_0 : Fin 16 → F := fun i => (([405419764,1027628538,1140951105,1729111010,2021606037,1836155018,2082386700,1774696272,1370644119,1555755447,720886835,429669998,140531686,1776788274,649735172,1287248828] : List Nat).getD i.val 0 : F)
theorem endpoint43_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 43)) = tuple43_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((405419764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 43 column0 405419764 (by rfl) cell0_43
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1027628538 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 43 column1 1027628538 (by rfl) cell1_43
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1140951105 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 43 column2 1140951105 (by rfl) cell2_43
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1729111010 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 43 column3 1729111010 (by rfl) cell3_43
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((2021606037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 43 column4 2021606037 (by rfl) cell4_43
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1836155018 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 43 column5 1836155018 (by rfl) cell5_43
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((2082386700 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 43 column6 2082386700 (by rfl) cell6_43
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1774696272 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 43 column7 1774696272 (by rfl) cell7_43
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1370644119 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 43 column8 1370644119 (by rfl) cell8_43
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1555755447 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 43 column9 1555755447 (by rfl) cell9_43
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((720886835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 43 column10 720886835 (by rfl) cell10_43
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((429669998 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 43 column11 429669998 (by rfl) cell11_43
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((140531686 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 43 column12 140531686 (by rfl) cell12_43
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1776788274 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 43 column13 1776788274 (by rfl) cell13_43
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((649735172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 43 column14 649735172 (by rfl) cell14_43
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1287248828 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 43 column15 1287248828 (by rfl) cell15_43

def tuple59_1 : Fin 16 → F := fun i => (([2028667570,45893279,894642502,1930282162,1562116262,823639309,745717450,1034934647,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint59_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 59)) = tuple59_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((2028667570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 59 column0 2028667570 (by rfl) cell0_59
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((45893279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 59 column1 45893279 (by rfl) cell1_59
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((894642502 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 59 column2 894642502 (by rfl) cell2_59
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((1930282162 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 59 column3 1930282162 (by rfl) cell3_59
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((1562116262 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 59 column4 1562116262 (by rfl) cell4_59
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((823639309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 59 column5 823639309 (by rfl) cell5_59
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((745717450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 59 column6 745717450 (by rfl) cell6_59
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((1034934647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 59 column7 1034934647 (by rfl) cell7_59
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple76_1 : Fin 16 → F := fun i => (([2028667570,45893279,894642502,1930282162,1562116262,823639309,745717450,1034934647,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint76_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 76)) = tuple76_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((2028667570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 76 column0 2028667570 (by rfl) cell0_76
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((45893279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 76 column1 45893279 (by rfl) cell1_76
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((894642502 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 76 column2 894642502 (by rfl) cell2_76
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((1930282162 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 76 column3 1930282162 (by rfl) cell3_76
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((1562116262 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 76 column4 1562116262 (by rfl) cell4_76
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((823639309 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 76 column5 823639309 (by rfl) cell5_76
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((745717450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 76 column6 745717450 (by rfl) cell6_76
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((1034934647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 76 column7 1034934647 (by rfl) cell7_76
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple96_10 : Fin 16 → F := fun i => (([2021,2038,2055,2072,2089,2106,2123,2140,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint96_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 96)) = tuple96_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((2021 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 96 column8 2021 (by rfl) cell8_96
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((2038 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 96 column9 2038 (by rfl) cell9_96
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((2055 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 96 column10 2055 (by rfl) cell10_96
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((2072 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 96 column11 2072 (by rfl) cell11_96
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((2089 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 96 column12 2089 (by rfl) cell12_96
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((2106 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 96 column13 2106 (by rfl) cell13_96
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((2123 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 96 column14 2123 (by rfl) cell14_96
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((1051521018 : Nat) : F) = ((2140 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 96 column15 1095964769 (by rfl) cell15_96)).trans
      (checked_offset 1095964769 1051521018 2140 1 PTOP.Satisfier.OffsetCertificate.offset19)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple123_1 : Fin 16 → F := fun i => (([600625215,237354909,439972622,263907834,1075778621,569932161,1744169643,1373371366,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint123_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 123)) = tuple123_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((600625215 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 123 column0 600625215 (by rfl) cell0_123
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((237354909 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 123 column1 237354909 (by rfl) cell1_123
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((439972622 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 123 column2 439972622 (by rfl) cell2_123
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((263907834 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 123 column3 263907834 (by rfl) cell3_123
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1075778621 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 123 column4 1075778621 (by rfl) cell4_123
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((569932161 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 123 column5 569932161 (by rfl) cell5_123
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1744169643 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 123 column6 1744169643 (by rfl) cell6_123
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1373371366 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 123 column7 1373371366 (by rfl) cell7_123
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple140_1 : Fin 16 → F := fun i => (([600625215,237354909,439972622,263907834,1075778621,569932161,1744169643,1373371366,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint140_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 140)) = tuple140_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((600625215 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 140 column0 600625215 (by rfl) cell0_140
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((237354909 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 140 column1 237354909 (by rfl) cell1_140
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((439972622 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 140 column2 439972622 (by rfl) cell2_140
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((263907834 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 140 column3 263907834 (by rfl) cell3_140
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1075778621 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 140 column4 1075778621 (by rfl) cell4_140
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((569932161 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 140 column5 569932161 (by rfl) cell5_140
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1744169643 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 140 column6 1744169643 (by rfl) cell6_140
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1373371366 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 140 column7 1373371366 (by rfl) cell7_140
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple160_10 : Fin 16 → F := fun i => (([439700881,730194574,1601626633,1478607356,953523754,1749099081,333248178,1763090787,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint160_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 160)) = tuple160_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((439700881 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 160 column8 439700881 (by rfl) cell8_160
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((730194574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 160 column9 730194574 (by rfl) cell9_160
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1601626633 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 160 column10 1601626633 (by rfl) cell10_160
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1478607356 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 160 column11 1478607356 (by rfl) cell11_160
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((953523754 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 160 column12 953523754 (by rfl) cell12_160
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1749099081 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 160 column13 1749099081 (by rfl) cell13_160
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((333248178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 160 column14 333248178 (by rfl) cell14_160
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((1051521018 : Nat) : F) = ((1763090787 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 160 column15 711569769 (by rfl) cell15_160)).trans
      (checked_offset 711569769 1051521018 1763090787 0 PTOP.Satisfier.OffsetCertificate.offset12)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple187_1 : Fin 16 → F := fun i => (([1134127212,1758195919,1492236623,1856566444,896074385,533821444,2118230281,1863638021,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint187_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 187)) = tuple187_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1134127212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 187 column0 1134127212 (by rfl) cell0_187
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1758195919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 187 column1 1758195919 (by rfl) cell1_187
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1492236623 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 187 column2 1492236623 (by rfl) cell2_187
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1856566444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 187 column3 1856566444 (by rfl) cell3_187
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((896074385 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 187 column4 896074385 (by rfl) cell4_187
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((533821444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 187 column5 533821444 (by rfl) cell5_187
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((2118230281 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 187 column6 2118230281 (by rfl) cell6_187
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1863638021 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 187 column7 1863638021 (by rfl) cell7_187
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple204_1 : Fin 16 → F := fun i => (([1134127212,1758195919,1492236623,1856566444,896074385,533821444,2118230281,1863638021,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint204_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 204)) = tuple204_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1134127212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 204 column0 1134127212 (by rfl) cell0_204
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1758195919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 204 column1 1758195919 (by rfl) cell1_204
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1492236623 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 204 column2 1492236623 (by rfl) cell2_204
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1856566444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 204 column3 1856566444 (by rfl) cell3_204
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((896074385 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 204 column4 896074385 (by rfl) cell4_204
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((533821444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 204 column5 533821444 (by rfl) cell5_204
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((2118230281 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 204 column6 2118230281 (by rfl) cell6_204
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1863638021 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 204 column7 1863638021 (by rfl) cell7_204
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple224_10 : Fin 16 → F := fun i => (([1563279367,1990384079,1317503545,1053962530,1761249440,14780773,549276084,1614233662,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint224_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 224)) = tuple224_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1563279367 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 224 column8 1563279367 (by rfl) cell8_224
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1990384079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 224 column9 1990384079 (by rfl) cell9_224
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1317503545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 224 column10 1317503545 (by rfl) cell10_224
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1053962530 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 224 column11 1053962530 (by rfl) cell11_224
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1761249440 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 224 column12 1761249440 (by rfl) cell12_224
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((14780773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 224 column13 14780773 (by rfl) cell13_224
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((549276084 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 224 column14 549276084 (by rfl) cell14_224
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((1051521018 : Nat) : F) = ((1614233662 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 224 column15 562712644 (by rfl) cell15_224)).trans
      (checked_offset 562712644 1051521018 1614233662 0 PTOP.Satisfier.OffsetCertificate.offset9)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple251_1 : Fin 16 → F := fun i => (([1843107484,377090426,1232835735,1598963180,1994057985,1261374148,1230772006,1621463387,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint251_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 251)) = tuple251_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1843107484 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 251 column0 1843107484 (by rfl) cell0_251
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((377090426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 251 column1 377090426 (by rfl) cell1_251
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1232835735 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 251 column2 1232835735 (by rfl) cell2_251
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1598963180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 251 column3 1598963180 (by rfl) cell3_251
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1994057985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 251 column4 1994057985 (by rfl) cell4_251
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1261374148 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 251 column5 1261374148 (by rfl) cell5_251
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1230772006 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 251 column6 1230772006 (by rfl) cell6_251
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1621463387 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 251 column7 1621463387 (by rfl) cell7_251
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple268_1 : Fin 16 → F := fun i => (([1843107484,377090426,1232835735,1598963180,1994057985,1261374148,1230772006,1621463387,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint268_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 268)) = tuple268_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1843107484 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 268 column0 1843107484 (by rfl) cell0_268
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((377090426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 268 column1 377090426 (by rfl) cell1_268
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1232835735 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 268 column2 1232835735 (by rfl) cell2_268
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1598963180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 268 column3 1598963180 (by rfl) cell3_268
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1994057985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 268 column4 1994057985 (by rfl) cell4_268
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1261374148 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 268 column5 1261374148 (by rfl) cell5_268
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1230772006 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 268 column6 1230772006 (by rfl) cell6_268
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1621463387 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 268 column7 1621463387 (by rfl) cell7_268
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple288_10 : Fin 16 → F := fun i => (([2261,2278,2295,2312,2329,2346,2363,2380,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint288_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 288)) = tuple288_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 288 column8 2261 (by rfl) cell8_288
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2278 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 288 column9 2278 (by rfl) cell9_288
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 288 column10 2295 (by rfl) cell10_288
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2312 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 288 column11 2312 (by rfl) cell11_288
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2329 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 288 column12 2329 (by rfl) cell12_288
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2346 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 288 column13 2346 (by rfl) cell13_288
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 288 column14 2363 (by rfl) cell14_288
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((1051521018 : Nat) : F) = ((2380 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 288 column15 1095965009 (by rfl) cell15_288)).trans
      (checked_offset 1095965009 1051521018 2380 1 PTOP.Satisfier.OffsetCertificate.offset28)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple315_1 : Fin 16 → F := fun i => (([516145591,463254876,1878652377,174797573,1017414220,839141147,732445005,1267400728,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint315_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 315)) = tuple315_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((516145591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 315 column0 516145591 (by rfl) cell0_315
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((463254876 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 315 column1 463254876 (by rfl) cell1_315
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((1878652377 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 315 column2 1878652377 (by rfl) cell2_315
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((174797573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 315 column3 174797573 (by rfl) cell3_315
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((1017414220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 315 column4 1017414220 (by rfl) cell4_315
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((839141147 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 315 column5 839141147 (by rfl) cell5_315
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((732445005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 315 column6 732445005 (by rfl) cell6_315
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((1267400728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 315 column7 1267400728 (by rfl) cell7_315
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple332_1 : Fin 16 → F := fun i => (([516145591,463254876,1878652377,174797573,1017414220,839141147,732445005,1267400728,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint332_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 332)) = tuple332_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((516145591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 332 column0 516145591 (by rfl) cell0_332
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((463254876 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 332 column1 463254876 (by rfl) cell1_332
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((1878652377 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 332 column2 1878652377 (by rfl) cell2_332
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((174797573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 332 column3 174797573 (by rfl) cell3_332
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((1017414220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 332 column4 1017414220 (by rfl) cell4_332
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((839141147 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 332 column5 839141147 (by rfl) cell5_332
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((732445005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 332 column6 732445005 (by rfl) cell6_332
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((1267400728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 332 column7 1267400728 (by rfl) cell7_332
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple352_10 : Fin 16 → F := fun i => (([2341,2358,2375,2392,2409,2426,2443,2460,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint352_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 352)) = tuple352_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((2341 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 352 column8 2341 (by rfl) cell8_352
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((2358 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 352 column9 2358 (by rfl) cell9_352
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((2375 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 352 column10 2375 (by rfl) cell10_352
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((2392 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 352 column11 2392 (by rfl) cell11_352
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((2409 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 352 column12 2409 (by rfl) cell12_352
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((2426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 352 column13 2426 (by rfl) cell13_352
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((2443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 352 column14 2443 (by rfl) cell14_352
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((1051521018 : Nat) : F) = ((2460 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 352 column15 1095965089 (by rfl) cell15_352)).trans
      (checked_offset 1095965089 1051521018 2460 1 PTOP.Satisfier.OffsetCertificate.offset30)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple379_1 : Fin 16 → F := fun i => (([1272212618,615811090,570892109,1073257360,1217412274,1723220283,85709078,537745032,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint379_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 379)) = tuple379_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1272212618 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 379 column0 1272212618 (by rfl) cell0_379
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((615811090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 379 column1 615811090 (by rfl) cell1_379
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((570892109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 379 column2 570892109 (by rfl) cell2_379
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1073257360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 379 column3 1073257360 (by rfl) cell3_379
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1217412274 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 379 column4 1217412274 (by rfl) cell4_379
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1723220283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 379 column5 1723220283 (by rfl) cell5_379
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((85709078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 379 column6 85709078 (by rfl) cell6_379
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((537745032 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 379 column7 537745032 (by rfl) cell7_379
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple396_1 : Fin 16 → F := fun i => (([1272212618,615811090,570892109,1073257360,1217412274,1723220283,85709078,537745032,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint396_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 396)) = tuple396_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1272212618 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 396 column0 1272212618 (by rfl) cell0_396
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((615811090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 396 column1 615811090 (by rfl) cell1_396
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((570892109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 396 column2 570892109 (by rfl) cell2_396
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1073257360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 396 column3 1073257360 (by rfl) cell3_396
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1217412274 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 396 column4 1217412274 (by rfl) cell4_396
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1723220283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 396 column5 1723220283 (by rfl) cell5_396
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((85709078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 396 column6 85709078 (by rfl) cell6_396
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((537745032 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 396 column7 537745032 (by rfl) cell7_396
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple428_3 : Fin 16 → F := fun i => (([101,118,135,152,169,186,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint428_3 :
    R0P.copyPatternTuple (R0P.copyPatterns 3)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 428)) = tuple428_3 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 428 column0 101 (by rfl) cell0_428
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 428 column1 118 (by rfl) cell1_428
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 428 column2 135 (by rfl) cell2_428
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((152 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 428 column3 152 (by rfl) cell3_428
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 428 column4 169 (by rfl) cell4_428
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((186 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 428 column5 186 (by rfl) cell5_428
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple459_0 : Fin 16 → F := fun i => (([1903829569,618779166,556906812,259396479,539478308,142391747,1992553365,1853663224,1316773122,1614898217,1905284984,1356359869,1790887941,767284748,2017931058,665659179] : List Nat).getD i.val 0 : F)
theorem endpoint459_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 459)) = tuple459_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1903829569 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 459 column0 1903829569 (by rfl) cell0_459
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((618779166 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 459 column1 618779166 (by rfl) cell1_459
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((556906812 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 459 column2 556906812 (by rfl) cell2_459
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((259396479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 459 column3 259396479 (by rfl) cell3_459
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((539478308 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 459 column4 539478308 (by rfl) cell4_459
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((142391747 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 459 column5 142391747 (by rfl) cell5_459
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1992553365 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 459 column6 1992553365 (by rfl) cell6_459
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1853663224 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 459 column7 1853663224 (by rfl) cell7_459
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1316773122 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 459 column8 1316773122 (by rfl) cell8_459
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1614898217 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 459 column9 1614898217 (by rfl) cell9_459
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1905284984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 459 column10 1905284984 (by rfl) cell10_459
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1356359869 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 459 column11 1356359869 (by rfl) cell11_459
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1790887941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 459 column12 1790887941 (by rfl) cell12_459
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((767284748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 459 column13 767284748 (by rfl) cell13_459
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((2017931058 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 459 column14 2017931058 (by rfl) cell14_459
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((665659179 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 459 column15 665659179 (by rfl) cell15_459

def tuple491_0 : Fin 16 → F := fun i => (([820016234,1956929333,1636680544,160014571,2049519928,517510962,7711739,2135764756,1052160426,1760438459,984102268,2100198862,1388088310,2056866746,1028884314,340520453] : List Nat).getD i.val 0 : F)
theorem endpoint491_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 491)) = tuple491_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((820016234 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 491 column0 820016234 (by rfl) cell0_491
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1956929333 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 491 column1 1956929333 (by rfl) cell1_491
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1636680544 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 491 column2 1636680544 (by rfl) cell2_491
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((160014571 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 491 column3 160014571 (by rfl) cell3_491
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((2049519928 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 491 column4 2049519928 (by rfl) cell4_491
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((517510962 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 491 column5 517510962 (by rfl) cell5_491
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((7711739 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 491 column6 7711739 (by rfl) cell6_491
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((2135764756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 491 column7 2135764756 (by rfl) cell7_491
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1052160426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 491 column8 1052160426 (by rfl) cell8_491
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1760438459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 491 column9 1760438459 (by rfl) cell9_491
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((984102268 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 491 column10 984102268 (by rfl) cell10_491
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((2100198862 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 491 column11 2100198862 (by rfl) cell11_491
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1388088310 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 491 column12 1388088310 (by rfl) cell12_491
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((2056866746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 491 column13 2056866746 (by rfl) cell13_491
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1028884314 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 491 column14 1028884314 (by rfl) cell14_491
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((340520453 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 491 column15 340520453 (by rfl) cell15_491

def tuple512_0 : Fin 16 → F := fun i => (([610922330,126079099,1982917466,933735870,584773491,1304060905,1184384122,1101204160,1241709131,291159182,1920935269,477452604,517989461,1708406445,652837039,1855831084] : List Nat).getD i.val 0 : F)
theorem endpoint512_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 512)) = tuple512_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((610922330 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 512 column0 610922330 (by rfl) cell0_512
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((126079099 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 512 column1 126079099 (by rfl) cell1_512
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1982917466 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 512 column2 1982917466 (by rfl) cell2_512
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((933735870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 512 column3 933735870 (by rfl) cell3_512
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((584773491 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 512 column4 584773491 (by rfl) cell4_512
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1304060905 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 512 column5 1304060905 (by rfl) cell5_512
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1184384122 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 512 column6 1184384122 (by rfl) cell6_512
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1101204160 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 512 column7 1101204160 (by rfl) cell7_512
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1241709131 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 512 column8 1241709131 (by rfl) cell8_512
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((291159182 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 512 column9 291159182 (by rfl) cell9_512
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1920935269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 512 column10 1920935269 (by rfl) cell10_512
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((477452604 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 512 column11 477452604 (by rfl) cell11_512
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((517989461 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 512 column12 517989461 (by rfl) cell12_512
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1708406445 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 512 column13 1708406445 (by rfl) cell13_512
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((652837039 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 512 column14 652837039 (by rfl) cell14_512
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1855831084 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 512 column15 1855831084 (by rfl) cell15_512

def tuple540_1 : Fin 16 → F := fun i => (([1443258150,390107157,739124880,1925983251,420127778,800761649,949547039,74873928,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint540_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 540)) = tuple540_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((1443258150 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 540 column0 1443258150 (by rfl) cell0_540
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((390107157 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 540 column1 390107157 (by rfl) cell1_540
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((739124880 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 540 column2 739124880 (by rfl) cell2_540
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((1925983251 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 540 column3 1925983251 (by rfl) cell3_540
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((420127778 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 540 column4 420127778 (by rfl) cell4_540
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((800761649 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 540 column5 800761649 (by rfl) cell5_540
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((949547039 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 540 column6 949547039 (by rfl) cell6_540
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((74873928 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 540 column7 74873928 (by rfl) cell7_540
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple560_10 : Fin 16 → F := fun i => (([141619947,1448060902,524379093,1944458907,1832113773,579270723,752346270,1038346536,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint560_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 560)) = tuple560_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((0 : Nat) : F) = ((141619947 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 560 column8 141619947 (by rfl) cell8_560
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((0 : Nat) : F) = ((1448060902 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 560 column9 1448060902 (by rfl) cell9_560
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((0 : Nat) : F) = ((524379093 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 560 column10 524379093 (by rfl) cell10_560
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((0 : Nat) : F) = ((1944458907 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 560 column11 1944458907 (by rfl) cell11_560
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((0 : Nat) : F) = ((1832113773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 560 column12 1832113773 (by rfl) cell12_560
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((0 : Nat) : F) = ((579270723 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 560 column13 579270723 (by rfl) cell13_560
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((0 : Nat) : F) = ((752346270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 560 column14 752346270 (by rfl) cell14_560
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 560) + ((1051521018 : Nat) : F) = ((1038346536 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 560 column15 2134309165 (by rfl) cell15_560)).trans
      (checked_offset 2134309165 1051521018 1038346536 1 PTOP.Satisfier.OffsetCertificate.offset44)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple587_1 : Fin 16 → F := fun i => (([1061398933,509112012,1799578086,482877258,2025164722,672733548,359961336,1470147015,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint587_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 587)) = tuple587_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((1061398933 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 587 column0 1061398933 (by rfl) cell0_587
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((509112012 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 587 column1 509112012 (by rfl) cell1_587
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((1799578086 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 587 column2 1799578086 (by rfl) cell2_587
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((482877258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 587 column3 482877258 (by rfl) cell3_587
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((2025164722 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 587 column4 2025164722 (by rfl) cell4_587
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((672733548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 587 column5 672733548 (by rfl) cell5_587
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((359961336 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 587 column6 359961336 (by rfl) cell6_587
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((1470147015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 587 column7 1470147015 (by rfl) cell7_587
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple604_1 : Fin 16 → F := fun i => (([1061398933,509112012,1799578086,482877258,2025164722,672733548,359961336,1470147015,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint604_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 604)) = tuple604_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((1061398933 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 604 column0 1061398933 (by rfl) cell0_604
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((509112012 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 604 column1 509112012 (by rfl) cell1_604
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((1799578086 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 604 column2 1799578086 (by rfl) cell2_604
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((482877258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 604 column3 482877258 (by rfl) cell3_604
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((2025164722 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 604 column4 2025164722 (by rfl) cell4_604
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((672733548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 604 column5 672733548 (by rfl) cell5_604
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((359961336 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 604 column6 359961336 (by rfl) cell6_604
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((1470147015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 604 column7 1470147015 (by rfl) cell7_604
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple624_10 : Fin 16 → F := fun i => (([1442759752,1540325866,188964047,101815282,1883549730,1774537487,1306717763,561084592,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint624_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 624)) = tuple624_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((0 : Nat) : F) = ((1442759752 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 624 column8 1442759752 (by rfl) cell8_624
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((0 : Nat) : F) = ((1540325866 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 624 column9 1540325866 (by rfl) cell9_624
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((0 : Nat) : F) = ((188964047 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 624 column10 188964047 (by rfl) cell10_624
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((0 : Nat) : F) = ((101815282 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 624 column11 101815282 (by rfl) cell11_624
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((0 : Nat) : F) = ((1883549730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 624 column12 1883549730 (by rfl) cell12_624
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((0 : Nat) : F) = ((1774537487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 624 column13 1774537487 (by rfl) cell13_624
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((0 : Nat) : F) = ((1306717763 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 624 column14 1306717763 (by rfl) cell14_624
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 624) + ((1051521018 : Nat) : F) = ((561084592 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 624 column15 1657047221 (by rfl) cell15_624)).trans
      (checked_offset 1657047221 1051521018 561084592 1 PTOP.Satisfier.OffsetCertificate.offset38)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple651_1 : Fin 16 → F := fun i => (([779813195,274765226,1694692007,261106508,380728998,546229929,1098356305,1560230773,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint651_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 651)) = tuple651_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((779813195 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 651 column0 779813195 (by rfl) cell0_651
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((274765226 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 651 column1 274765226 (by rfl) cell1_651
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1694692007 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 651 column2 1694692007 (by rfl) cell2_651
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((261106508 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 651 column3 261106508 (by rfl) cell3_651
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((380728998 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 651 column4 380728998 (by rfl) cell4_651
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((546229929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 651 column5 546229929 (by rfl) cell5_651
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1098356305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 651 column6 1098356305 (by rfl) cell6_651
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1560230773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 651 column7 1560230773 (by rfl) cell7_651
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple668_1 : Fin 16 → F := fun i => (([779813195,274765226,1694692007,261106508,380728998,546229929,1098356305,1560230773,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint668_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 668)) = tuple668_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((779813195 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 668 column0 779813195 (by rfl) cell0_668
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((274765226 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 668 column1 274765226 (by rfl) cell1_668
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1694692007 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 668 column2 1694692007 (by rfl) cell2_668
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((261106508 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 668 column3 261106508 (by rfl) cell3_668
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((380728998 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 668 column4 380728998 (by rfl) cell4_668
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((546229929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 668 column5 546229929 (by rfl) cell5_668
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1098356305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 668 column6 1098356305 (by rfl) cell6_668
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1560230773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 668 column7 1560230773 (by rfl) cell7_668
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple688_10 : Fin 16 → F := fun i => (([1972918328,1234090299,977162835,1704494754,1617603773,1819200880,906453206,1653526885,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint688_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 688)) = tuple688_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((0 : Nat) : F) = ((1972918328 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 688 column8 1972918328 (by rfl) cell8_688
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((0 : Nat) : F) = ((1234090299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 688 column9 1234090299 (by rfl) cell9_688
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((0 : Nat) : F) = ((977162835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 688 column10 977162835 (by rfl) cell10_688
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((0 : Nat) : F) = ((1704494754 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 688 column11 1704494754 (by rfl) cell11_688
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((0 : Nat) : F) = ((1617603773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 688 column12 1617603773 (by rfl) cell12_688
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((0 : Nat) : F) = ((1819200880 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 688 column13 1819200880 (by rfl) cell13_688
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((0 : Nat) : F) = ((906453206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 688 column14 906453206 (by rfl) cell14_688
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 688) + ((1051521018 : Nat) : F) = ((1653526885 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 688 column15 602005867 (by rfl) cell15_688)).trans
      (checked_offset 602005867 1051521018 1653526885 0 PTOP.Satisfier.OffsetCertificate.offset10)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple715_1 : Fin 16 → F := fun i => (([578338833,1226544375,1719735936,2046596019,1635531819,454303639,1556588950,1520337232,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint715_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 715)) = tuple715_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((578338833 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 715 column0 578338833 (by rfl) cell0_715
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1226544375 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 715 column1 1226544375 (by rfl) cell1_715
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1719735936 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 715 column2 1719735936 (by rfl) cell2_715
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((2046596019 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 715 column3 2046596019 (by rfl) cell3_715
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1635531819 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 715 column4 1635531819 (by rfl) cell4_715
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((454303639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 715 column5 454303639 (by rfl) cell5_715
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1556588950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 715 column6 1556588950 (by rfl) cell6_715
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1520337232 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 715 column7 1520337232 (by rfl) cell7_715
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple732_1 : Fin 16 → F := fun i => (([578338833,1226544375,1719735936,2046596019,1635531819,454303639,1556588950,1520337232,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint732_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 732)) = tuple732_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((578338833 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 732 column0 578338833 (by rfl) cell0_732
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1226544375 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 732 column1 1226544375 (by rfl) cell1_732
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1719735936 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 732 column2 1719735936 (by rfl) cell2_732
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((2046596019 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 732 column3 2046596019 (by rfl) cell3_732
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1635531819 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 732 column4 1635531819 (by rfl) cell4_732
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((454303639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 732 column5 454303639 (by rfl) cell5_732
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1556588950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 732 column6 1556588950 (by rfl) cell6_732
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1520337232 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 732 column7 1520337232 (by rfl) cell7_732
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple752_10 : Fin 16 → F := fun i => (([260546973,1375125357,1584234519,1097072342,1685367984,1070989054,2113798037,958210542,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint752_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 752)) = tuple752_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((0 : Nat) : F) = ((260546973 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 752 column8 260546973 (by rfl) cell8_752
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((0 : Nat) : F) = ((1375125357 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 752 column9 1375125357 (by rfl) cell9_752
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((0 : Nat) : F) = ((1584234519 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 752 column10 1584234519 (by rfl) cell10_752
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((0 : Nat) : F) = ((1097072342 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 752 column11 1097072342 (by rfl) cell11_752
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((0 : Nat) : F) = ((1685367984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 752 column12 1685367984 (by rfl) cell12_752
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((0 : Nat) : F) = ((1070989054 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 752 column13 1070989054 (by rfl) cell13_752
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((0 : Nat) : F) = ((2113798037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 752 column14 2113798037 (by rfl) cell14_752
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 752) + ((1051521018 : Nat) : F) = ((958210542 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 752 column15 2054173171 (by rfl) cell15_752)).trans
      (checked_offset 2054173171 1051521018 958210542 1 PTOP.Satisfier.OffsetCertificate.offset43)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple779_1 : Fin 16 → F := fun i => (([2007593611,263026897,269045574,218491882,465723479,2019127874,1644297524,121114825,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint779_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 779)) = tuple779_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((2007593611 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 779 column0 2007593611 (by rfl) cell0_779
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((263026897 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 779 column1 263026897 (by rfl) cell1_779
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((269045574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 779 column2 269045574 (by rfl) cell2_779
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((218491882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 779 column3 218491882 (by rfl) cell3_779
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((465723479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 779 column4 465723479 (by rfl) cell4_779
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((2019127874 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 779 column5 2019127874 (by rfl) cell5_779
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((1644297524 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 779 column6 1644297524 (by rfl) cell6_779
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((121114825 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 779 column7 121114825 (by rfl) cell7_779
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple796_1 : Fin 16 → F := fun i => (([2007593611,263026897,269045574,218491882,465723479,2019127874,1644297524,121114825,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint796_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 796)) = tuple796_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((2007593611 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 796 column0 2007593611 (by rfl) cell0_796
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((263026897 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 796 column1 263026897 (by rfl) cell1_796
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((269045574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 796 column2 269045574 (by rfl) cell2_796
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((218491882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 796 column3 218491882 (by rfl) cell3_796
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((465723479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 796 column4 465723479 (by rfl) cell4_796
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((2019127874 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 796 column5 2019127874 (by rfl) cell5_796
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((1644297524 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 796 column6 1644297524 (by rfl) cell6_796
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((121114825 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 796 column7 121114825 (by rfl) cell7_796
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple816_10 : Fin 16 → F := fun i => (([1321679286,782621548,1415820264,74436574,776350425,323154748,429051705,1299980413,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint816_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 816)) = tuple816_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((0 : Nat) : F) = ((1321679286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 816 column8 1321679286 (by rfl) cell8_816
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((0 : Nat) : F) = ((782621548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 816 column9 782621548 (by rfl) cell9_816
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((0 : Nat) : F) = ((1415820264 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 816 column10 1415820264 (by rfl) cell10_816
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((0 : Nat) : F) = ((74436574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 816 column11 74436574 (by rfl) cell11_816
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((0 : Nat) : F) = ((776350425 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 816 column12 776350425 (by rfl) cell12_816
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((0 : Nat) : F) = ((323154748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 816 column13 323154748 (by rfl) cell13_816
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((0 : Nat) : F) = ((429051705 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 816 column14 429051705 (by rfl) cell14_816
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 816) + ((1051521018 : Nat) : F) = ((1299980413 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 816 column15 248459395 (by rfl) cell15_816)).trans
      (checked_offset 248459395 1051521018 1299980413 0 PTOP.Satisfier.OffsetCertificate.offset5)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple843_1 : Fin 16 → F := fun i => (([1186265903,415151008,1902434632,1450931092,922955725,1977809658,160284130,1987330095,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint843_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 843)) = tuple843_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1186265903 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 843 column0 1186265903 (by rfl) cell0_843
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((415151008 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 843 column1 415151008 (by rfl) cell1_843
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1902434632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 843 column2 1902434632 (by rfl) cell2_843
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1450931092 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 843 column3 1450931092 (by rfl) cell3_843
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((922955725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 843 column4 922955725 (by rfl) cell4_843
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1977809658 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 843 column5 1977809658 (by rfl) cell5_843
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((160284130 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 843 column6 160284130 (by rfl) cell6_843
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1987330095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 843 column7 1987330095 (by rfl) cell7_843
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple864_10 : Fin 16 → F := fun i => (([9991919,1366070145,2057247444,1742688934,729806222,499041299,1681224112,1485431753,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint864_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 864)) = tuple864_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((9991919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 864 column8 9991919 (by rfl) cell8_864
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((1366070145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 864 column9 1366070145 (by rfl) cell9_864
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((2057247444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 864 column10 2057247444 (by rfl) cell10_864
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((1742688934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 864 column11 1742688934 (by rfl) cell11_864
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((729806222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 864 column12 729806222 (by rfl) cell12_864
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((499041299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 864 column13 499041299 (by rfl) cell13_864
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((1681224112 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 864 column14 1681224112 (by rfl) cell14_864
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((1051521018 : Nat) : F) = ((1485431753 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 864 column15 433910735 (by rfl) cell15_864)).trans
      (checked_offset 433910735 1051521018 1485431753 0 PTOP.Satisfier.OffsetCertificate.offset8)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple891_1 : Fin 16 → F := fun i => (([407525056,1458948676,1930040251,1044760048,961029422,441494278,1982425121,1368876468,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint891_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 891)) = tuple891_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((407525056 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 891 column0 407525056 (by rfl) cell0_891
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1458948676 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 891 column1 1458948676 (by rfl) cell1_891
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1930040251 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 891 column2 1930040251 (by rfl) cell2_891
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1044760048 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 891 column3 1044760048 (by rfl) cell3_891
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((961029422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 891 column4 961029422 (by rfl) cell4_891
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((441494278 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 891 column5 441494278 (by rfl) cell5_891
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1982425121 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 891 column6 1982425121 (by rfl) cell6_891
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1368876468 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 891 column7 1368876468 (by rfl) cell7_891
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple913_6 : Fin 16 → F := fun i => (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint913_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 913)) = tuple913_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 913 column0 0 (by rfl) cell0_913
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple917_12 : Fin 16 → F := fun i => (([1055864870,1015153496,899228473,2043224478,1075657363,1804637297,712143154,1156362644,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint917_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 917)) = tuple917_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1055864870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 917 column1 1055864870 (by rfl) cell1_917
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1015153496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 917 column2 1015153496 (by rfl) cell2_917
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((899228473 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 917 column3 899228473 (by rfl) cell3_917
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((2043224478 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 917 column4 2043224478 (by rfl) cell4_917
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1075657363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 917 column5 1075657363 (by rfl) cell5_917
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1804637297 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 917 column6 1804637297 (by rfl) cell6_917
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((712143154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 917 column7 712143154 (by rfl) cell7_917
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1156362644 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 917 column8 1156362644 (by rfl) cell8_917
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple922_1 : Fin 16 → F := fun i => (([1292573235,1255372443,1043307233,1891352131,920017154,1033317521,170537605,505604950,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint922_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 922)) = tuple922_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1292573235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 922 column0 1292573235 (by rfl) cell0_922
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1255372443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 922 column1 1255372443 (by rfl) cell1_922
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1043307233 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 922 column2 1043307233 (by rfl) cell2_922
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1891352131 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 922 column3 1891352131 (by rfl) cell3_922
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((920017154 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 922 column4 920017154 (by rfl) cell4_922
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1033317521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 922 column5 1033317521 (by rfl) cell5_922
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((170537605 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 922 column6 170537605 (by rfl) cell6_922
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((505604950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 922 column7 505604950 (by rfl) cell7_922
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple926_13 : Fin 16 → F := fun i => (([2041,2058,2075,2092,2109,2126,2143,2160,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint926_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 926)) = tuple926_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2041 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 926 column8 2041 (by rfl) cell8_926
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2058 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 926 column9 2058 (by rfl) cell9_926
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2075 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 926 column10 2075 (by rfl) cell10_926
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2092 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 926 column11 2092 (by rfl) cell11_926
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2109 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 926 column12 2109 (by rfl) cell12_926
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2126 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 926 column13 2126 (by rfl) cell13_926
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2143 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 926 column14 2143 (by rfl) cell14_926
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2160 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 926 column15 2160 (by rfl) cell15_926
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple933_12 : Fin 16 → F := fun i => (([1180202183,1734852885,1208353062,189889914,943421826,507090805,389529953,896398700,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint933_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 933)) = tuple933_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((1180202183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 933 column1 1180202183 (by rfl) cell1_933
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((1734852885 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 933 column2 1734852885 (by rfl) cell2_933
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((1208353062 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 933 column3 1208353062 (by rfl) cell3_933
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((189889914 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 933 column4 189889914 (by rfl) cell4_933
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((943421826 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 933 column5 943421826 (by rfl) cell5_933
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((507090805 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 933 column6 507090805 (by rfl) cell6_933
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((389529953 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 933 column7 389529953 (by rfl) cell7_933
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((896398700 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 933 column8 896398700 (by rfl) cell8_933
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple938_1 : Fin 16 → F := fun i => (([2101,2118,2135,2152,2169,2186,2203,2220,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint938_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 938)) = tuple938_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 938 column0 2101 (by rfl) cell0_938
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 938 column1 2118 (by rfl) cell1_938
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2135 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 938 column2 2135 (by rfl) cell2_938
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2152 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 938 column3 2152 (by rfl) cell3_938
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 938 column4 2169 (by rfl) cell4_938
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2186 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 938 column5 2186 (by rfl) cell5_938
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2203 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 938 column6 2203 (by rfl) cell6_938
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((2220 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 938 column7 2220 (by rfl) cell7_938
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple942_13 : Fin 16 → F := fun i => (([2121,2138,2155,2172,2189,2206,2223,2240,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint942_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 942)) = tuple942_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2121 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 942 column8 2121 (by rfl) cell8_942
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2138 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 942 column9 2138 (by rfl) cell9_942
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2155 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 942 column10 2155 (by rfl) cell10_942
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 942 column11 2172 (by rfl) cell11_942
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2189 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 942 column12 2189 (by rfl) cell12_942
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 942 column13 2206 (by rfl) cell13_942
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2223 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 942 column14 2223 (by rfl) cell14_942
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2240 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 942 column15 2240 (by rfl) cell15_942
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple949_12 : Fin 16 → F := fun i => (([785640667,939877614,365887579,1554146132,884924304,1762346545,308452542,617980080,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint949_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 949)) = tuple949_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((785640667 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 949 column1 785640667 (by rfl) cell1_949
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((939877614 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 949 column2 939877614 (by rfl) cell2_949
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((365887579 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 949 column3 365887579 (by rfl) cell3_949
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((1554146132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 949 column4 1554146132 (by rfl) cell4_949
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((884924304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 949 column5 884924304 (by rfl) cell5_949
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((1762346545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 949 column6 1762346545 (by rfl) cell6_949
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((308452542 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 949 column7 308452542 (by rfl) cell7_949
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((617980080 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 949 column8 617980080 (by rfl) cell8_949
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple954_1 : Fin 16 → F := fun i => (([2181,2198,2215,2232,2249,2266,2283,2300,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint954_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 954)) = tuple954_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2181 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 954 column0 2181 (by rfl) cell0_954
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2198 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 954 column1 2198 (by rfl) cell1_954
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2215 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 954 column2 2215 (by rfl) cell2_954
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2232 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 954 column3 2232 (by rfl) cell3_954
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 954 column4 2249 (by rfl) cell4_954
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2266 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 954 column5 2266 (by rfl) cell5_954
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 954 column6 2283 (by rfl) cell6_954
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((2300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 954 column7 2300 (by rfl) cell7_954
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple958_13 : Fin 16 → F := fun i => (([2201,2218,2235,2252,2269,2286,2303,2320,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint958_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 958)) = tuple958_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2201 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 958 column8 2201 (by rfl) cell8_958
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 958 column9 2218 (by rfl) cell9_958
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2235 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 958 column10 2235 (by rfl) cell10_958
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 958 column11 2252 (by rfl) cell11_958
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 958 column12 2269 (by rfl) cell12_958
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 958 column13 2286 (by rfl) cell13_958
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 958 column14 2303 (by rfl) cell14_958
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2320 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 958 column15 2320 (by rfl) cell15_958
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple965_12 : Fin 16 → F := fun i => (([784754526,653487580,1331396859,1248357024,70404971,1215624494,880337038,1016952666,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint965_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 965)) = tuple965_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((784754526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 965 column1 784754526 (by rfl) cell1_965
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((653487580 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 965 column2 653487580 (by rfl) cell2_965
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((1331396859 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 965 column3 1331396859 (by rfl) cell3_965
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((1248357024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 965 column4 1248357024 (by rfl) cell4_965
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((70404971 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 965 column5 70404971 (by rfl) cell5_965
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((1215624494 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 965 column6 1215624494 (by rfl) cell6_965
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((880337038 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 965 column7 880337038 (by rfl) cell7_965
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((1016952666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 965 column8 1016952666 (by rfl) cell8_965
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple970_1 : Fin 16 → F := fun i => (([1675309617,1189999060,110604265,1111112896,1601727123,1630516452,660958964,1526316434,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint970_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 970)) = tuple970_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1675309617 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 970 column0 1675309617 (by rfl) cell0_970
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1189999060 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 970 column1 1189999060 (by rfl) cell1_970
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((110604265 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 970 column2 110604265 (by rfl) cell2_970
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1111112896 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 970 column3 1111112896 (by rfl) cell3_970
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1601727123 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 970 column4 1601727123 (by rfl) cell4_970
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1630516452 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 970 column5 1630516452 (by rfl) cell5_970
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((660958964 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 970 column6 660958964 (by rfl) cell6_970
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1526316434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 970 column7 1526316434 (by rfl) cell7_970
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple974_13 : Fin 16 → F := fun i => (([493855764,1737005017,1044011334,780794261,292608247,1805935865,972083531,346637554,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint974_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 974)) = tuple974_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((493855764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 974 column8 493855764 (by rfl) cell8_974
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1737005017 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 974 column9 1737005017 (by rfl) cell9_974
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1044011334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 974 column10 1044011334 (by rfl) cell10_974
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((780794261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 974 column11 780794261 (by rfl) cell11_974
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((292608247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 974 column12 292608247 (by rfl) cell12_974
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1805935865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 974 column13 1805935865 (by rfl) cell13_974
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((972083531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 974 column14 972083531 (by rfl) cell14_974
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((346637554 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 974 column15 346637554 (by rfl) cell15_974
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple981_12 : Fin 16 → F := fun i => (([1275343547,688077093,1851184479,402597576,2135776699,632730450,2036489921,1092402184,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint981_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 981)) = tuple981_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1275343547 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 981 column1 1275343547 (by rfl) cell1_981
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((688077093 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 981 column2 688077093 (by rfl) cell2_981
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1851184479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 981 column3 1851184479 (by rfl) cell3_981
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((402597576 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 981 column4 402597576 (by rfl) cell4_981
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((2135776699 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 981 column5 2135776699 (by rfl) cell5_981
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((632730450 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 981 column6 632730450 (by rfl) cell6_981
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((2036489921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 981 column7 2036489921 (by rfl) cell7_981
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1092402184 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 981 column8 1092402184 (by rfl) cell8_981
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple986_1 : Fin 16 → F := fun i => (([2136837586,679543585,225002526,1101048270,2134488188,1020968422,1342497638,1907691591,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint986_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 986)) = tuple986_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2136837586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 986 column0 2136837586 (by rfl) cell0_986
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((679543585 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 986 column1 679543585 (by rfl) cell1_986
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((225002526 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 986 column2 225002526 (by rfl) cell2_986
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1101048270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 986 column3 1101048270 (by rfl) cell3_986
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2134488188 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 986 column4 2134488188 (by rfl) cell4_986
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1020968422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 986 column5 1020968422 (by rfl) cell5_986
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1342497638 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 986 column6 1342497638 (by rfl) cell6_986
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1907691591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 986 column7 1907691591 (by rfl) cell7_986
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple990_13 : Fin 16 → F := fun i => (([2081739590,582598927,447833412,1551242300,10472096,1276966930,111682118,132339882,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint990_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 990)) = tuple990_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2081739590 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 990 column8 2081739590 (by rfl) cell8_990
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((582598927 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 990 column9 582598927 (by rfl) cell9_990
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((447833412 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 990 column10 447833412 (by rfl) cell10_990
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1551242300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 990 column11 1551242300 (by rfl) cell11_990
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((10472096 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 990 column12 10472096 (by rfl) cell12_990
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1276966930 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 990 column13 1276966930 (by rfl) cell13_990
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((111682118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 990 column14 111682118 (by rfl) cell14_990
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((132339882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 990 column15 132339882 (by rfl) cell15_990
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple997_12 : Fin 16 → F := fun i => (([9991919,1366070145,2057247444,1742688934,729806222,499041299,1681224112,1485431753,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint997_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 997)) = tuple997_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((9991919 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 997 column1 9991919 (by rfl) cell1_997
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1366070145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 997 column2 1366070145 (by rfl) cell2_997
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((2057247444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 997 column3 2057247444 (by rfl) cell3_997
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1742688934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 997 column4 1742688934 (by rfl) cell4_997
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((729806222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 997 column5 729806222 (by rfl) cell5_997
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((499041299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 997 column6 499041299 (by rfl) cell6_997
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1681224112 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 997 column7 1681224112 (by rfl) cell7_997
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1485431753 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 997 column8 1485431753 (by rfl) cell8_997
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1002_1 : Fin 16 → F := fun i => (([1542818520,1882037664,1251951877,1554108809,81746851,159927545,2111428769,132405182,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1002_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1002)) = tuple1002_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1542818520 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1002 column0 1542818520 (by rfl) cell0_1002
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1882037664 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1002 column1 1882037664 (by rfl) cell1_1002
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1251951877 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1002 column2 1251951877 (by rfl) cell2_1002
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1554108809 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1002 column3 1554108809 (by rfl) cell3_1002
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((81746851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1002 column4 81746851 (by rfl) cell4_1002
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((159927545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1002 column5 159927545 (by rfl) cell5_1002
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((2111428769 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1002 column6 2111428769 (by rfl) cell6_1002
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((132405182 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1002 column7 132405182 (by rfl) cell7_1002
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1006_13 : Fin 16 → F := fun i => (([407525056,1458948676,1930040251,1044760048,961029422,441494278,1982425121,1368876468,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1006_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1006)) = tuple1006_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((407525056 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1006 column8 407525056 (by rfl) cell8_1006
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1458948676 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1006 column9 1458948676 (by rfl) cell9_1006
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1930040251 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1006 column10 1930040251 (by rfl) cell10_1006
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1044760048 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 1006 column11 1044760048 (by rfl) cell11_1006
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((961029422 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 1006 column12 961029422 (by rfl) cell12_1006
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((441494278 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 1006 column13 441494278 (by rfl) cell13_1006
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1982425121 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 1006 column14 1982425121 (by rfl) cell14_1006
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1368876468 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 1006 column15 1368876468 (by rfl) cell15_1006
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1014_6 : Fin 16 → F := fun i => (([1000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1014_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1014)) = tuple1014_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1014) + ((0 : Nat) : F) = ((1000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1014 column0 1000 (by rfl) cell0_1014
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1015_8 : Fin 16 → F := fun i => (([400,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1015_8 :
    R0P.copyPatternTuple (R0P.copyPatterns 8)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1015)) = tuple1015_8 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1015) + ((0 : Nat) : F) = ((400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1015 column1 400 (by rfl) cell1_1015
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
