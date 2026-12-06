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

def tuple12_1 : Fin 16 → F := fun i => (([503637405,1572073062,56072427,1557340567,437757511,151718463,608041503,1026292463,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint12_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 12)) = tuple12_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((503637405 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 12 column0 503637405 (by rfl) cell0_12
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((1572073062 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 12 column1 1572073062 (by rfl) cell1_12
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((56072427 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 12 column2 56072427 (by rfl) cell2_12
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((1557340567 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 12 column3 1557340567 (by rfl) cell3_12
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((437757511 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 12 column4 437757511 (by rfl) cell4_12
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((151718463 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 12 column5 151718463 (by rfl) cell5_12
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((608041503 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 12 column6 608041503 (by rfl) cell6_12
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 12) + ((0 : Nat) : F) = ((1026292463 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 12 column7 1026292463 (by rfl) cell7_12
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple43_0 : Fin 16 → F := fun i => (([230586428,41714931,875494284,721182931,723729364,869818747,1372832500,2123952090,1034986162,1606153849,1735181646,1962684701,1469515223,207066049,1302215074,205562547] : List Nat).getD i.val 0 : F)
theorem endpoint43_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 43)) = tuple43_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((230586428 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 43 column0 230586428 (by rfl) cell0_43
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((41714931 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 43 column1 41714931 (by rfl) cell1_43
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((875494284 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 43 column2 875494284 (by rfl) cell2_43
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((721182931 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 43 column3 721182931 (by rfl) cell3_43
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((723729364 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 43 column4 723729364 (by rfl) cell4_43
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((869818747 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 43 column5 869818747 (by rfl) cell5_43
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1372832500 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 43 column6 1372832500 (by rfl) cell6_43
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((2123952090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 43 column7 2123952090 (by rfl) cell7_43
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1034986162 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 43 column8 1034986162 (by rfl) cell8_43
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1606153849 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 43 column9 1606153849 (by rfl) cell9_43
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1735181646 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 43 column10 1735181646 (by rfl) cell10_43
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1962684701 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 43 column11 1962684701 (by rfl) cell11_43
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1469515223 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 43 column12 1469515223 (by rfl) cell12_43
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((207066049 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 43 column13 207066049 (by rfl) cell13_43
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((1302215074 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 43 column14 1302215074 (by rfl) cell14_43
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 43) + ((0 : Nat) : F) = ((205562547 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 43 column15 205562547 (by rfl) cell15_43

def tuple59_1 : Fin 16 → F := fun i => (([2107025898,1273105680,2094769904,2086002999,1132711858,972348851,1527713673,606444593,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint59_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 59)) = tuple59_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((2107025898 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 59 column0 2107025898 (by rfl) cell0_59
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((1273105680 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 59 column1 1273105680 (by rfl) cell1_59
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((2094769904 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 59 column2 2094769904 (by rfl) cell2_59
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((2086002999 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 59 column3 2086002999 (by rfl) cell3_59
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((1132711858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 59 column4 1132711858 (by rfl) cell4_59
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((972348851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 59 column5 972348851 (by rfl) cell5_59
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((1527713673 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 59 column6 1527713673 (by rfl) cell6_59
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 59) + ((0 : Nat) : F) = ((606444593 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 59 column7 606444593 (by rfl) cell7_59
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple76_1 : Fin 16 → F := fun i => (([2107025898,1273105680,2094769904,2086002999,1132711858,972348851,1527713673,606444593,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint76_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 76)) = tuple76_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((2107025898 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 76 column0 2107025898 (by rfl) cell0_76
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((1273105680 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 76 column1 1273105680 (by rfl) cell1_76
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((2094769904 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 76 column2 2094769904 (by rfl) cell2_76
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((2086002999 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 76 column3 2086002999 (by rfl) cell3_76
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((1132711858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 76 column4 1132711858 (by rfl) cell4_76
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((972348851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 76 column5 972348851 (by rfl) cell5_76
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((1527713673 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 76 column6 1527713673 (by rfl) cell6_76
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 76) + ((0 : Nat) : F) = ((606444593 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 76 column7 606444593 (by rfl) cell7_76
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple96_10 : Fin 16 → F := fun i => (([141619947,1448060902,524379093,1944458907,1832113773,579270723,752346270,1038346536,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint96_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 96)) = tuple96_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((141619947 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 96 column8 141619947 (by rfl) cell8_96
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((1448060902 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 96 column9 1448060902 (by rfl) cell9_96
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((524379093 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 96 column10 524379093 (by rfl) cell10_96
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((1944458907 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 96 column11 1944458907 (by rfl) cell11_96
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((1832113773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 96 column12 1832113773 (by rfl) cell12_96
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((579270723 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 96 column13 579270723 (by rfl) cell13_96
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((0 : Nat) : F) = ((752346270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 96 column14 752346270 (by rfl) cell14_96
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 96) + ((1051521018 : Nat) : F) = ((1038346536 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 96 column15 2134309165 (by rfl) cell15_96)).trans
      (checked_offset 2134309165 1051521018 1038346536 1 PTOP.Satisfier.OffsetCertificate.offset27)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple123_1 : Fin 16 → F := fun i => (([1948557856,1294228766,1699382434,1367599669,528317851,66696510,141767171,1707695283,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint123_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 123)) = tuple123_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1948557856 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 123 column0 1948557856 (by rfl) cell0_123
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1294228766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 123 column1 1294228766 (by rfl) cell1_123
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1699382434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 123 column2 1699382434 (by rfl) cell2_123
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1367599669 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 123 column3 1367599669 (by rfl) cell3_123
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((528317851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 123 column4 528317851 (by rfl) cell4_123
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((66696510 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 123 column5 66696510 (by rfl) cell5_123
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((141767171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 123 column6 141767171 (by rfl) cell6_123
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 123) + ((0 : Nat) : F) = ((1707695283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 123 column7 1707695283 (by rfl) cell7_123
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple140_1 : Fin 16 → F := fun i => (([1948557856,1294228766,1699382434,1367599669,528317851,66696510,141767171,1707695283,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint140_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 140)) = tuple140_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1948557856 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 140 column0 1948557856 (by rfl) cell0_140
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1294228766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 140 column1 1294228766 (by rfl) cell1_140
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1699382434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 140 column2 1699382434 (by rfl) cell2_140
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1367599669 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 140 column3 1367599669 (by rfl) cell3_140
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((528317851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 140 column4 528317851 (by rfl) cell4_140
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((66696510 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 140 column5 66696510 (by rfl) cell5_140
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((141767171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 140 column6 141767171 (by rfl) cell6_140
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 140) + ((0 : Nat) : F) = ((1707695283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 140 column7 1707695283 (by rfl) cell7_140
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple160_10 : Fin 16 → F := fun i => (([1442759752,1540325866,188964047,101815282,1883549730,1774537487,1306717763,561084592,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint160_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 160)) = tuple160_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1442759752 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 160 column8 1442759752 (by rfl) cell8_160
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1540325866 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 160 column9 1540325866 (by rfl) cell9_160
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((188964047 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 160 column10 188964047 (by rfl) cell10_160
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((101815282 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 160 column11 101815282 (by rfl) cell11_160
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1883549730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 160 column12 1883549730 (by rfl) cell12_160
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1774537487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 160 column13 1774537487 (by rfl) cell13_160
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((0 : Nat) : F) = ((1306717763 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 160 column14 1306717763 (by rfl) cell14_160
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 160) + ((1051521018 : Nat) : F) = ((561084592 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 160 column15 1657047221 (by rfl) cell15_160)).trans
      (checked_offset 1657047221 1051521018 561084592 1 PTOP.Satisfier.OffsetCertificate.offset19)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple187_1 : Fin 16 → F := fun i => (([1495251117,1088250491,79909733,1081248760,1641162178,365806400,1142276319,1516585873,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint187_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 187)) = tuple187_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1495251117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 187 column0 1495251117 (by rfl) cell0_187
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1088250491 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 187 column1 1088250491 (by rfl) cell1_187
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((79909733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 187 column2 79909733 (by rfl) cell2_187
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1081248760 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 187 column3 1081248760 (by rfl) cell3_187
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1641162178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 187 column4 1641162178 (by rfl) cell4_187
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((365806400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 187 column5 365806400 (by rfl) cell5_187
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1142276319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 187 column6 1142276319 (by rfl) cell6_187
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 187) + ((0 : Nat) : F) = ((1516585873 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 187 column7 1516585873 (by rfl) cell7_187
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple204_1 : Fin 16 → F := fun i => (([1495251117,1088250491,79909733,1081248760,1641162178,365806400,1142276319,1516585873,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint204_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 204)) = tuple204_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1495251117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 204 column0 1495251117 (by rfl) cell0_204
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1088250491 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 204 column1 1088250491 (by rfl) cell1_204
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((79909733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 204 column2 79909733 (by rfl) cell2_204
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1081248760 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 204 column3 1081248760 (by rfl) cell3_204
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1641162178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 204 column4 1641162178 (by rfl) cell4_204
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((365806400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 204 column5 365806400 (by rfl) cell5_204
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1142276319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 204 column6 1142276319 (by rfl) cell6_204
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 204) + ((0 : Nat) : F) = ((1516585873 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 204 column7 1516585873 (by rfl) cell7_204
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple224_10 : Fin 16 → F := fun i => (([1972918328,1234090299,977162835,1704494754,1617603773,1819200880,906453206,1653526885,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint224_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 224)) = tuple224_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1972918328 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 224 column8 1972918328 (by rfl) cell8_224
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1234090299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 224 column9 1234090299 (by rfl) cell9_224
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((977162835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 224 column10 977162835 (by rfl) cell10_224
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1704494754 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 224 column11 1704494754 (by rfl) cell11_224
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1617603773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 224 column12 1617603773 (by rfl) cell12_224
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((1819200880 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 224 column13 1819200880 (by rfl) cell13_224
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((0 : Nat) : F) = ((906453206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 224 column14 906453206 (by rfl) cell14_224
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 224) + ((1051521018 : Nat) : F) = ((1653526885 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 224 column15 602005867 (by rfl) cell15_224)).trans
      (checked_offset 602005867 1051521018 1653526885 0 PTOP.Satisfier.OffsetCertificate.offset6)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple251_1 : Fin 16 → F := fun i => (([605059433,1757498029,473613889,8930865,759060886,485967609,736749428,589346684,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint251_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 251)) = tuple251_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((605059433 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 251 column0 605059433 (by rfl) cell0_251
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((1757498029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 251 column1 1757498029 (by rfl) cell1_251
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((473613889 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 251 column2 473613889 (by rfl) cell2_251
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((8930865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 251 column3 8930865 (by rfl) cell3_251
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((759060886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 251 column4 759060886 (by rfl) cell4_251
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((485967609 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 251 column5 485967609 (by rfl) cell5_251
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((736749428 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 251 column6 736749428 (by rfl) cell6_251
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 251) + ((0 : Nat) : F) = ((589346684 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 251 column7 589346684 (by rfl) cell7_251
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple268_1 : Fin 16 → F := fun i => (([605059433,1757498029,473613889,8930865,759060886,485967609,736749428,589346684,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint268_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 268)) = tuple268_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((605059433 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 268 column0 605059433 (by rfl) cell0_268
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((1757498029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 268 column1 1757498029 (by rfl) cell1_268
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((473613889 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 268 column2 473613889 (by rfl) cell2_268
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((8930865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 268 column3 8930865 (by rfl) cell3_268
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((759060886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 268 column4 759060886 (by rfl) cell4_268
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((485967609 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 268 column5 485967609 (by rfl) cell5_268
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((736749428 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 268 column6 736749428 (by rfl) cell6_268
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 268) + ((0 : Nat) : F) = ((589346684 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 268 column7 589346684 (by rfl) cell7_268
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple288_10 : Fin 16 → F := fun i => (([260546973,1375125357,1584234519,1097072342,1685367984,1070989054,2113798037,958210542,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint288_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 288)) = tuple288_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((260546973 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 288 column8 260546973 (by rfl) cell8_288
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((1375125357 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 288 column9 1375125357 (by rfl) cell9_288
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((1584234519 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 288 column10 1584234519 (by rfl) cell10_288
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((1097072342 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 288 column11 1097072342 (by rfl) cell11_288
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((1685367984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 288 column12 1685367984 (by rfl) cell12_288
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((1070989054 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 288 column13 1070989054 (by rfl) cell13_288
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((0 : Nat) : F) = ((2113798037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 288 column14 2113798037 (by rfl) cell14_288
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 288) + ((1051521018 : Nat) : F) = ((958210542 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 288 column15 2054173171 (by rfl) cell15_288)).trans
      (checked_offset 2054173171 1051521018 958210542 1 PTOP.Satisfier.OffsetCertificate.offset25)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple315_1 : Fin 16 → F := fun i => (([1632599050,814009507,386719984,1702395985,778869042,1923495975,701633443,1468231817,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint315_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 315)) = tuple315_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((1632599050 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 315 column0 1632599050 (by rfl) cell0_315
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((814009507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 315 column1 814009507 (by rfl) cell1_315
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((386719984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 315 column2 386719984 (by rfl) cell2_315
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((1702395985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 315 column3 1702395985 (by rfl) cell3_315
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((778869042 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 315 column4 778869042 (by rfl) cell4_315
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((1923495975 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 315 column5 1923495975 (by rfl) cell5_315
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((701633443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 315 column6 701633443 (by rfl) cell6_315
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 315) + ((0 : Nat) : F) = ((1468231817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 315 column7 1468231817 (by rfl) cell7_315
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple332_1 : Fin 16 → F := fun i => (([1632599050,814009507,386719984,1702395985,778869042,1923495975,701633443,1468231817,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint332_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 332)) = tuple332_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((1632599050 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 332 column0 1632599050 (by rfl) cell0_332
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((814009507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 332 column1 814009507 (by rfl) cell1_332
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((386719984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 332 column2 386719984 (by rfl) cell2_332
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((1702395985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 332 column3 1702395985 (by rfl) cell3_332
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((778869042 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 332 column4 778869042 (by rfl) cell4_332
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((1923495975 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 332 column5 1923495975 (by rfl) cell5_332
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((701633443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 332 column6 701633443 (by rfl) cell6_332
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 332) + ((0 : Nat) : F) = ((1468231817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 332 column7 1468231817 (by rfl) cell7_332
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple352_10 : Fin 16 → F := fun i => (([1321679286,782621548,1415820264,74436574,776350425,323154748,429051705,1299980413,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint352_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 352)) = tuple352_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((1321679286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 352 column8 1321679286 (by rfl) cell8_352
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((782621548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 352 column9 782621548 (by rfl) cell9_352
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((1415820264 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 352 column10 1415820264 (by rfl) cell10_352
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((74436574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 352 column11 74436574 (by rfl) cell11_352
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((776350425 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 352 column12 776350425 (by rfl) cell12_352
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((323154748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 352 column13 323154748 (by rfl) cell13_352
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((0 : Nat) : F) = ((429051705 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 352 column14 429051705 (by rfl) cell14_352
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 352) + ((1051521018 : Nat) : F) = ((1299980413 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 352 column15 248459395 (by rfl) cell15_352)).trans
      (checked_offset 248459395 1051521018 1299980413 0 PTOP.Satisfier.OffsetCertificate.offset3)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple379_1 : Fin 16 → F := fun i => (([1530263730,1404482037,1357464360,652553144,970321978,1354118482,2001292083,1167115474,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint379_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 379)) = tuple379_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1530263730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 379 column0 1530263730 (by rfl) cell0_379
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1404482037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 379 column1 1404482037 (by rfl) cell1_379
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1357464360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 379 column2 1357464360 (by rfl) cell2_379
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((652553144 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 379 column3 652553144 (by rfl) cell3_379
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((970321978 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 379 column4 970321978 (by rfl) cell4_379
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1354118482 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 379 column5 1354118482 (by rfl) cell5_379
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((2001292083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 379 column6 2001292083 (by rfl) cell6_379
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 379) + ((0 : Nat) : F) = ((1167115474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 379 column7 1167115474 (by rfl) cell7_379
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple396_1 : Fin 16 → F := fun i => (([1530263730,1404482037,1357464360,652553144,970321978,1354118482,2001292083,1167115474,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint396_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 396)) = tuple396_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1530263730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 396 column0 1530263730 (by rfl) cell0_396
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1404482037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 396 column1 1404482037 (by rfl) cell1_396
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1357464360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 396 column2 1357464360 (by rfl) cell2_396
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((652553144 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 396 column3 652553144 (by rfl) cell3_396
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((970321978 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 396 column4 970321978 (by rfl) cell4_396
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1354118482 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 396 column5 1354118482 (by rfl) cell5_396
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((2001292083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 396 column6 2001292083 (by rfl) cell6_396
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 396) + ((0 : Nat) : F) = ((1167115474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 396 column7 1167115474 (by rfl) cell7_396
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple428_3 : Fin 16 → F := fun i => (([1626135856,1934614120,274933886,1540271791,1069101913,319773384,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint428_3 :
    R0P.copyPatternTuple (R0P.copyPatterns 3)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 428)) = tuple428_3 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((1626135856 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 428 column0 1626135856 (by rfl) cell0_428
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((1934614120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 428 column1 1934614120 (by rfl) cell1_428
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((274933886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 428 column2 274933886 (by rfl) cell2_428
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((1540271791 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 428 column3 1540271791 (by rfl) cell3_428
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((1069101913 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 428 column4 1069101913 (by rfl) cell4_428
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((319773384 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 428 column5 319773384 (by rfl) cell5_428
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple459_0 : Fin 16 → F := fun i => (([1066360750,1414188101,253124997,397374190,505887360,346085075,886119782,2075022236,284117495,667907933,1058142793,1968448934,1102047601,1151027459,845849192,422852460] : List Nat).getD i.val 0 : F)
theorem endpoint459_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 459)) = tuple459_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1066360750 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 459 column0 1066360750 (by rfl) cell0_459
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1414188101 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 459 column1 1414188101 (by rfl) cell1_459
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((253124997 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 459 column2 253124997 (by rfl) cell2_459
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((397374190 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 459 column3 397374190 (by rfl) cell3_459
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((505887360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 459 column4 505887360 (by rfl) cell4_459
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((346085075 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 459 column5 346085075 (by rfl) cell5_459
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((886119782 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 459 column6 886119782 (by rfl) cell6_459
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((2075022236 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 459 column7 2075022236 (by rfl) cell7_459
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((284117495 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 459 column8 284117495 (by rfl) cell8_459
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((667907933 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 459 column9 667907933 (by rfl) cell9_459
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1058142793 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 459 column10 1058142793 (by rfl) cell10_459
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1968448934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 459 column11 1968448934 (by rfl) cell11_459
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1102047601 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 459 column12 1102047601 (by rfl) cell12_459
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((1151027459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 459 column13 1151027459 (by rfl) cell13_459
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((845849192 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 459 column14 845849192 (by rfl) cell14_459
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 459) + ((0 : Nat) : F) = ((422852460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 459 column15 422852460 (by rfl) cell15_459

def tuple491_0 : Fin 16 → F := fun i => (([1486472303,2046950795,1360587153,28152474,1986468304,2055816169,532679855,450460013,745650330,791509082,1134241047,1588768653,1037801768,1437320940,342289046,603313409] : List Nat).getD i.val 0 : F)
theorem endpoint491_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 491)) = tuple491_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1486472303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 491 column0 1486472303 (by rfl) cell0_491
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((2046950795 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 491 column1 2046950795 (by rfl) cell1_491
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1360587153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 491 column2 1360587153 (by rfl) cell2_491
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((28152474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 491 column3 28152474 (by rfl) cell3_491
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1986468304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 491 column4 1986468304 (by rfl) cell4_491
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((2055816169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 491 column5 2055816169 (by rfl) cell5_491
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((532679855 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 491 column6 532679855 (by rfl) cell6_491
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((450460013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 491 column7 450460013 (by rfl) cell7_491
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((745650330 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 491 column8 745650330 (by rfl) cell8_491
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((791509082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 491 column9 791509082 (by rfl) cell9_491
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1134241047 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 491 column10 1134241047 (by rfl) cell10_491
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1588768653 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 491 column11 1588768653 (by rfl) cell11_491
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1037801768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 491 column12 1037801768 (by rfl) cell12_491
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((1437320940 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 491 column13 1437320940 (by rfl) cell13_491
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((342289046 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 491 column14 342289046 (by rfl) cell14_491
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 491) + ((0 : Nat) : F) = ((603313409 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 491 column15 603313409 (by rfl) cell15_491

def tuple512_0 : Fin 16 → F := fun i => (([1076479335,614671374,1404018236,1189021666,1068915612,1554906702,610971447,1053786615,1336077270,273837624,1277145493,1125755725,1912146724,1803141448,30348520,1419780847] : List Nat).getD i.val 0 : F)
theorem endpoint512_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 512)) = tuple512_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1076479335 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 512 column0 1076479335 (by rfl) cell0_512
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((614671374 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 512 column1 614671374 (by rfl) cell1_512
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1404018236 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 512 column2 1404018236 (by rfl) cell2_512
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1189021666 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 512 column3 1189021666 (by rfl) cell3_512
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1068915612 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 512 column4 1068915612 (by rfl) cell4_512
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1554906702 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 512 column5 1554906702 (by rfl) cell5_512
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((610971447 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 512 column6 610971447 (by rfl) cell6_512
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1053786615 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 512 column7 1053786615 (by rfl) cell7_512
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1336077270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 512 column8 1336077270 (by rfl) cell8_512
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((273837624 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 512 column9 273837624 (by rfl) cell9_512
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1277145493 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 512 column10 1277145493 (by rfl) cell10_512
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1125755725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 512 column11 1125755725 (by rfl) cell11_512
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1912146724 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 512 column12 1912146724 (by rfl) cell12_512
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1803141448 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 512 column13 1803141448 (by rfl) cell13_512
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((30348520 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 512 column14 30348520 (by rfl) cell14_512
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 512) + ((0 : Nat) : F) = ((1419780847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 512 column15 1419780847 (by rfl) cell15_512

def tuple540_1 : Fin 16 → F := fun i => (([150201529,2016943842,1227474155,2112363975,1802273340,1692676002,70036890,1763100598,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint540_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 540)) = tuple540_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((150201529 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 540 column0 150201529 (by rfl) cell0_540
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((2016943842 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 540 column1 2016943842 (by rfl) cell1_540
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((1227474155 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 540 column2 1227474155 (by rfl) cell2_540
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((2112363975 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 540 column3 2112363975 (by rfl) cell3_540
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((1802273340 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 540 column4 1802273340 (by rfl) cell4_540
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((1692676002 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 540 column5 1692676002 (by rfl) cell5_540
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((70036890 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 540 column6 70036890 (by rfl) cell6_540
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 540) + ((0 : Nat) : F) = ((1763100598 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 540 column7 1763100598 (by rfl) cell7_540
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 2134309165 1051521018 1038346536 1 PTOP.Satisfier.OffsetCertificate.offset27)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple587_1 : Fin 16 → F := fun i => (([1135860311,316508514,1862936295,958016247,292792742,121736448,854050206,1643678219,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint587_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 587)) = tuple587_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((1135860311 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 587 column0 1135860311 (by rfl) cell0_587
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((316508514 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 587 column1 316508514 (by rfl) cell1_587
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((1862936295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 587 column2 1862936295 (by rfl) cell2_587
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((958016247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 587 column3 958016247 (by rfl) cell3_587
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((292792742 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 587 column4 292792742 (by rfl) cell4_587
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((121736448 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 587 column5 121736448 (by rfl) cell5_587
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((854050206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 587 column6 854050206 (by rfl) cell6_587
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 587) + ((0 : Nat) : F) = ((1643678219 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 587 column7 1643678219 (by rfl) cell7_587
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple604_1 : Fin 16 → F := fun i => (([636276895,1895176199,290946439,2077215294,246238298,1426431202,1048760007,144520667,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint604_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 604)) = tuple604_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((636276895 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 604 column0 636276895 (by rfl) cell0_604
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((1895176199 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 604 column1 1895176199 (by rfl) cell1_604
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((290946439 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 604 column2 290946439 (by rfl) cell2_604
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((2077215294 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 604 column3 2077215294 (by rfl) cell3_604
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((246238298 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 604 column4 246238298 (by rfl) cell4_604
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((1426431202 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 604 column5 1426431202 (by rfl) cell5_604
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((1048760007 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 604 column6 1048760007 (by rfl) cell6_604
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 604) + ((0 : Nat) : F) = ((144520667 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 604 column7 144520667 (by rfl) cell7_604
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 1657047221 1051521018 561084592 1 PTOP.Satisfier.OffsetCertificate.offset19)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple651_1 : Fin 16 → F := fun i => (([1905778294,1967018622,1106362769,1455843216,1579931804,2026456300,2080991626,1970264610,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint651_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 651)) = tuple651_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1905778294 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 651 column0 1905778294 (by rfl) cell0_651
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1967018622 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 651 column1 1967018622 (by rfl) cell1_651
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1106362769 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 651 column2 1106362769 (by rfl) cell2_651
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1455843216 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 651 column3 1455843216 (by rfl) cell3_651
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1579931804 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 651 column4 1579931804 (by rfl) cell4_651
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((2026456300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 651 column5 2026456300 (by rfl) cell5_651
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((2080991626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 651 column6 2080991626 (by rfl) cell6_651
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 651) + ((0 : Nat) : F) = ((1970264610 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 651 column7 1970264610 (by rfl) cell7_651
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple668_1 : Fin 16 → F := fun i => (([1905778294,1967018622,1106362769,1455843216,1579931804,2026456300,2080991626,1970264610,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint668_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 668)) = tuple668_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1905778294 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 668 column0 1905778294 (by rfl) cell0_668
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1967018622 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 668 column1 1967018622 (by rfl) cell1_668
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1106362769 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 668 column2 1106362769 (by rfl) cell2_668
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1455843216 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 668 column3 1455843216 (by rfl) cell3_668
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1579931804 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 668 column4 1579931804 (by rfl) cell4_668
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((2026456300 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 668 column5 2026456300 (by rfl) cell5_668
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((2080991626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 668 column6 2080991626 (by rfl) cell6_668
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 668) + ((0 : Nat) : F) = ((1970264610 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 668 column7 1970264610 (by rfl) cell7_668
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 602005867 1051521018 1653526885 0 PTOP.Satisfier.OffsetCertificate.offset6)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple715_1 : Fin 16 → F := fun i => (([424538707,1989882432,1147755117,1433808237,1047265546,495642364,1005104779,1136686277,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint715_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 715)) = tuple715_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((424538707 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 715 column0 424538707 (by rfl) cell0_715
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1989882432 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 715 column1 1989882432 (by rfl) cell1_715
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1147755117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 715 column2 1147755117 (by rfl) cell2_715
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1433808237 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 715 column3 1433808237 (by rfl) cell3_715
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1047265546 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 715 column4 1047265546 (by rfl) cell4_715
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((495642364 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 715 column5 495642364 (by rfl) cell5_715
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1005104779 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 715 column6 1005104779 (by rfl) cell6_715
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 715) + ((0 : Nat) : F) = ((1136686277 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 715 column7 1136686277 (by rfl) cell7_715
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple732_1 : Fin 16 → F := fun i => (([424538707,1989882432,1147755117,1433808237,1047265546,495642364,1005104779,1136686277,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint732_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 732)) = tuple732_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((424538707 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 732 column0 424538707 (by rfl) cell0_732
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1989882432 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 732 column1 1989882432 (by rfl) cell1_732
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1147755117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 732 column2 1147755117 (by rfl) cell2_732
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1433808237 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 732 column3 1433808237 (by rfl) cell3_732
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1047265546 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 732 column4 1047265546 (by rfl) cell4_732
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((495642364 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 732 column5 495642364 (by rfl) cell5_732
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1005104779 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 732 column6 1005104779 (by rfl) cell6_732
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 732) + ((0 : Nat) : F) = ((1136686277 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 732 column7 1136686277 (by rfl) cell7_732
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 2054173171 1051521018 958210542 1 PTOP.Satisfier.OffsetCertificate.offset25)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple779_1 : Fin 16 → F := fun i => (([2032767804,864435817,2106618610,362200144,2128786672,31096757,1730013668,348386404,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint779_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 779)) = tuple779_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((2032767804 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 779 column0 2032767804 (by rfl) cell0_779
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((864435817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 779 column1 864435817 (by rfl) cell1_779
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((2106618610 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 779 column2 2106618610 (by rfl) cell2_779
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((362200144 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 779 column3 362200144 (by rfl) cell3_779
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((2128786672 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 779 column4 2128786672 (by rfl) cell4_779
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((31096757 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 779 column5 31096757 (by rfl) cell5_779
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((1730013668 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 779 column6 1730013668 (by rfl) cell6_779
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 779) + ((0 : Nat) : F) = ((348386404 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 779 column7 348386404 (by rfl) cell7_779
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple796_1 : Fin 16 → F := fun i => (([2032767804,864435817,2106618610,362200144,2128786672,31096757,1730013668,348386404,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint796_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 796)) = tuple796_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((2032767804 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 796 column0 2032767804 (by rfl) cell0_796
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((864435817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 796 column1 864435817 (by rfl) cell1_796
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((2106618610 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 796 column2 2106618610 (by rfl) cell2_796
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((362200144 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 796 column3 362200144 (by rfl) cell3_796
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((2128786672 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 796 column4 2128786672 (by rfl) cell4_796
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((31096757 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 796 column5 31096757 (by rfl) cell5_796
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((1730013668 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 796 column6 1730013668 (by rfl) cell6_796
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 796) + ((0 : Nat) : F) = ((348386404 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 796 column7 348386404 (by rfl) cell7_796
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 248459395 1051521018 1299980413 0 PTOP.Satisfier.OffsetCertificate.offset3)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple843_1 : Fin 16 → F := fun i => (([1803855340,1731825362,466273590,128254105,1279837180,623748615,1515083649,1977307468,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint843_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 843)) = tuple843_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1803855340 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 843 column0 1803855340 (by rfl) cell0_843
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1731825362 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 843 column1 1731825362 (by rfl) cell1_843
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((466273590 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 843 column2 466273590 (by rfl) cell2_843
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((128254105 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 843 column3 128254105 (by rfl) cell3_843
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1279837180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 843 column4 1279837180 (by rfl) cell4_843
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((623748615 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 843 column5 623748615 (by rfl) cell5_843
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1515083649 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 843 column6 1515083649 (by rfl) cell6_843
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 843) + ((0 : Nat) : F) = ((1977307468 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 843 column7 1977307468 (by rfl) cell7_843
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple864_10 : Fin 16 → F := fun i => (([1016236836,1430805453,1549710318,188632746,399327951,1826300713,789888728,993460750,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint864_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 864)) = tuple864_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((1016236836 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 864 column8 1016236836 (by rfl) cell8_864
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((1430805453 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 864 column9 1430805453 (by rfl) cell9_864
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((1549710318 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 864 column10 1549710318 (by rfl) cell10_864
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((188632746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 864 column11 188632746 (by rfl) cell11_864
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((399327951 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 864 column12 399327951 (by rfl) cell12_864
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((1826300713 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 864 column13 1826300713 (by rfl) cell13_864
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((0 : Nat) : F) = ((789888728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 864 column14 789888728 (by rfl) cell14_864
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 864) + ((1051521018 : Nat) : F) = ((993460750 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 864 column15 2089423379 (by rfl) cell15_864)).trans
      (checked_offset 2089423379 1051521018 993460750 1 PTOP.Satisfier.OffsetCertificate.offset26)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple891_1 : Fin 16 → F := fun i => (([793058632,336400000,1339364768,1297710693,2134882746,1374262145,2018324474,1223758479,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint891_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 891)) = tuple891_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((793058632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 891 column0 793058632 (by rfl) cell0_891
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((336400000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 891 column1 336400000 (by rfl) cell1_891
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1339364768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 891 column2 1339364768 (by rfl) cell2_891
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1297710693 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 891 column3 1297710693 (by rfl) cell3_891
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((2134882746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 891 column4 2134882746 (by rfl) cell4_891
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1374262145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 891 column5 1374262145 (by rfl) cell5_891
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((2018324474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 891 column6 2018324474 (by rfl) cell6_891
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 891) + ((0 : Nat) : F) = ((1223758479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 891 column7 1223758479 (by rfl) cell7_891
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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

def tuple917_12 : Fin 16 → F := fun i => (([312742190,588883887,1907714748,1732564171,1707830483,1567043554,1008426545,668706262,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint917_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 917)) = tuple917_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((312742190 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 917 column1 312742190 (by rfl) cell1_917
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((588883887 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 917 column2 588883887 (by rfl) cell2_917
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1907714748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 917 column3 1907714748 (by rfl) cell3_917
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1732564171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 917 column4 1732564171 (by rfl) cell4_917
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1707830483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 917 column5 1707830483 (by rfl) cell5_917
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1567043554 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 917 column6 1567043554 (by rfl) cell6_917
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((1008426545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 917 column7 1008426545 (by rfl) cell7_917
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 917) + ((0 : Nat) : F) = ((668706262 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 917 column8 668706262 (by rfl) cell8_917
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple922_1 : Fin 16 → F := fun i => (([893726095,971404246,969768728,307840426,71587222,491628878,418163929,1493243258,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint922_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 922)) = tuple922_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((893726095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 922 column0 893726095 (by rfl) cell0_922
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((971404246 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 922 column1 971404246 (by rfl) cell1_922
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((969768728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 922 column2 969768728 (by rfl) cell2_922
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((307840426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 922 column3 307840426 (by rfl) cell3_922
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((71587222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 922 column4 71587222 (by rfl) cell4_922
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((491628878 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 922 column5 491628878 (by rfl) cell5_922
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((418163929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 922 column6 418163929 (by rfl) cell6_922
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1493243258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 922 column7 1493243258 (by rfl) cell7_922
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple926_13 : Fin 16 → F := fun i => (([1765770168,1737406305,790834575,802308689,698415972,149179118,1321867729,2098002574,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint926_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 926)) = tuple926_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1765770168 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 926 column8 1765770168 (by rfl) cell8_926
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1737406305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 926 column9 1737406305 (by rfl) cell9_926
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((790834575 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 926 column10 790834575 (by rfl) cell10_926
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((802308689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 926 column11 802308689 (by rfl) cell11_926
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((698415972 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 926 column12 698415972 (by rfl) cell12_926
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((149179118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 926 column13 149179118 (by rfl) cell13_926
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1321867729 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 926 column14 1321867729 (by rfl) cell14_926
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((2098002574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 926 column15 2098002574 (by rfl) cell15_926
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple933_12 : Fin 16 → F := fun i => (([509159737,353003348,1648704770,1824349249,1997019218,2123110806,2018293626,829727207,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint933_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 933)) = tuple933_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((509159737 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 933 column1 509159737 (by rfl) cell1_933
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((353003348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 933 column2 353003348 (by rfl) cell2_933
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((1648704770 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 933 column3 1648704770 (by rfl) cell3_933
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((1824349249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 933 column4 1824349249 (by rfl) cell4_933
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((1997019218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 933 column5 1997019218 (by rfl) cell5_933
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((2123110806 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 933 column6 2123110806 (by rfl) cell6_933
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((2018293626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 933 column7 2018293626 (by rfl) cell7_933
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 933) + ((0 : Nat) : F) = ((829727207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 933 column8 829727207 (by rfl) cell8_933
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple938_1 : Fin 16 → F := fun i => (([1489687639,1449926459,1595794063,621265915,1411447460,568499752,1518310932,344319098,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint938_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 938)) = tuple938_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1489687639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 938 column0 1489687639 (by rfl) cell0_938
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1449926459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 938 column1 1449926459 (by rfl) cell1_938
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1595794063 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 938 column2 1595794063 (by rfl) cell2_938
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((621265915 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 938 column3 621265915 (by rfl) cell3_938
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1411447460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 938 column4 1411447460 (by rfl) cell4_938
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((568499752 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 938 column5 568499752 (by rfl) cell5_938
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1518310932 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 938 column6 1518310932 (by rfl) cell6_938
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((344319098 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 938 column7 344319098 (by rfl) cell7_938
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple942_13 : Fin 16 → F := fun i => (([244193611,984304317,1467689208,2063463197,1766003332,1300835127,1578947755,745931587,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint942_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 942)) = tuple942_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((244193611 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 942 column8 244193611 (by rfl) cell8_942
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((984304317 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 942 column9 984304317 (by rfl) cell9_942
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1467689208 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 942 column10 1467689208 (by rfl) cell10_942
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((2063463197 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 942 column11 2063463197 (by rfl) cell11_942
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1766003332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 942 column12 1766003332 (by rfl) cell12_942
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1300835127 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 942 column13 1300835127 (by rfl) cell13_942
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1578947755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 942 column14 1578947755 (by rfl) cell14_942
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((745931587 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 942 column15 745931587 (by rfl) cell15_942
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple949_12 : Fin 16 → F := fun i => (([1170651893,1869721749,805725588,1790244005,120025483,280029817,1402967647,1991355600,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint949_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 949)) = tuple949_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((1170651893 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 949 column1 1170651893 (by rfl) cell1_949
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((1869721749 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 949 column2 1869721749 (by rfl) cell2_949
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((805725588 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 949 column3 805725588 (by rfl) cell3_949
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((1790244005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 949 column4 1790244005 (by rfl) cell4_949
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((120025483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 949 column5 120025483 (by rfl) cell5_949
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((280029817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 949 column6 280029817 (by rfl) cell6_949
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((1402967647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 949 column7 1402967647 (by rfl) cell7_949
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 949) + ((0 : Nat) : F) = ((1991355600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 949 column8 1991355600 (by rfl) cell8_949
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple954_1 : Fin 16 → F := fun i => (([1344237505,551337507,1341819020,1040148279,1322652059,174456026,1823774480,784561348,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint954_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 954)) = tuple954_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1344237505 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 954 column0 1344237505 (by rfl) cell0_954
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((551337507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 954 column1 551337507 (by rfl) cell1_954
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1341819020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 954 column2 1341819020 (by rfl) cell2_954
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1040148279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 954 column3 1040148279 (by rfl) cell3_954
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1322652059 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 954 column4 1322652059 (by rfl) cell4_954
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((174456026 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 954 column5 174456026 (by rfl) cell5_954
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1823774480 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 954 column6 1823774480 (by rfl) cell6_954
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((784561348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 954 column7 784561348 (by rfl) cell7_954
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple958_13 : Fin 16 → F := fun i => (([418360492,472096212,871749117,98906847,2026788776,1504737042,407274798,1800828893,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint958_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 958)) = tuple958_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((418360492 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 958 column8 418360492 (by rfl) cell8_958
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((472096212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 958 column9 472096212 (by rfl) cell9_958
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((871749117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 958 column10 871749117 (by rfl) cell10_958
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((98906847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 958 column11 98906847 (by rfl) cell11_958
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((2026788776 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 958 column12 2026788776 (by rfl) cell12_958
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1504737042 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 958 column13 1504737042 (by rfl) cell13_958
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((407274798 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 958 column14 407274798 (by rfl) cell14_958
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1800828893 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 958 column15 1800828893 (by rfl) cell15_958
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple965_12 : Fin 16 → F := fun i => (([2119287960,1198157487,1485793523,303191794,885606814,490621725,1004442295,707972010,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint965_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 965)) = tuple965_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((2119287960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 965 column1 2119287960 (by rfl) cell1_965
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((1198157487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 965 column2 1198157487 (by rfl) cell2_965
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((1485793523 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 965 column3 1485793523 (by rfl) cell3_965
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((303191794 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 965 column4 303191794 (by rfl) cell4_965
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((885606814 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 965 column5 885606814 (by rfl) cell5_965
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((490621725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 965 column6 490621725 (by rfl) cell6_965
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((1004442295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 965 column7 1004442295 (by rfl) cell7_965
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 965) + ((0 : Nat) : F) = ((707972010 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 965 column8 707972010 (by rfl) cell8_965
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple970_1 : Fin 16 → F := fun i => (([1810817486,432813709,1554065349,1441367132,2036163764,1128746313,377848665,738186267,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint970_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 970)) = tuple970_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1810817486 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 970 column0 1810817486 (by rfl) cell0_970
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((432813709 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 970 column1 432813709 (by rfl) cell1_970
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1554065349 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 970 column2 1554065349 (by rfl) cell2_970
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1441367132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 970 column3 1441367132 (by rfl) cell3_970
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2036163764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 970 column4 2036163764 (by rfl) cell4_970
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1128746313 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 970 column5 1128746313 (by rfl) cell5_970
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((377848665 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 970 column6 377848665 (by rfl) cell6_970
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((738186267 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 970 column7 738186267 (by rfl) cell7_970
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple974_13 : Fin 16 → F := fun i => (([1239966481,992485427,1397515674,466658549,2071909237,712995354,2047452742,1680224983,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint974_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 974)) = tuple974_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1239966481 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 974 column8 1239966481 (by rfl) cell8_974
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((992485427 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 974 column9 992485427 (by rfl) cell9_974
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1397515674 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 974 column10 1397515674 (by rfl) cell10_974
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((466658549 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 974 column11 466658549 (by rfl) cell11_974
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2071909237 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 974 column12 2071909237 (by rfl) cell12_974
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((712995354 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 974 column13 712995354 (by rfl) cell13_974
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2047452742 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 974 column14 2047452742 (by rfl) cell14_974
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1680224983 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 974 column15 1680224983 (by rfl) cell15_974
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple981_12 : Fin 16 → F := fun i => (([1355121207,1257711766,1757444657,50398934,183997355,1529552261,1707599884,969285976,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint981_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 981)) = tuple981_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1355121207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 981 column1 1355121207 (by rfl) cell1_981
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1257711766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 981 column2 1257711766 (by rfl) cell2_981
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1757444657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 981 column3 1757444657 (by rfl) cell3_981
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((50398934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 981 column4 50398934 (by rfl) cell4_981
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((183997355 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 981 column5 183997355 (by rfl) cell5_981
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1529552261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 981 column6 1529552261 (by rfl) cell6_981
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((1707599884 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 981 column7 1707599884 (by rfl) cell7_981
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 981) + ((0 : Nat) : F) = ((969285976 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 981 column8 969285976 (by rfl) cell8_981
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple986_1 : Fin 16 → F := fun i => (([1865484644,406263719,329989759,886801733,453023180,82805912,2091766891,1988991969,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint986_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 986)) = tuple986_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1865484644 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 986 column0 1865484644 (by rfl) cell0_986
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((406263719 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 986 column1 406263719 (by rfl) cell1_986
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((329989759 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 986 column2 329989759 (by rfl) cell2_986
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((886801733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 986 column3 886801733 (by rfl) cell3_986
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((453023180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 986 column4 453023180 (by rfl) cell4_986
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((82805912 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 986 column5 82805912 (by rfl) cell5_986
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((2091766891 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 986 column6 2091766891 (by rfl) cell6_986
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1988991969 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 986 column7 1988991969 (by rfl) cell7_986
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple990_13 : Fin 16 → F := fun i => (([1519171444,1235587172,1671492368,1449613582,547369941,1621086153,266860322,450526803,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint990_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 990)) = tuple990_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1519171444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 990 column8 1519171444 (by rfl) cell8_990
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1235587172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 990 column9 1235587172 (by rfl) cell9_990
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1671492368 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 990 column10 1671492368 (by rfl) cell10_990
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1449613582 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 990 column11 1449613582 (by rfl) cell11_990
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((547369941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 990 column12 547369941 (by rfl) cell12_990
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1621086153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 990 column13 1621086153 (by rfl) cell13_990
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((266860322 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 990 column14 266860322 (by rfl) cell14_990
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((450526803 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 990 column15 450526803 (by rfl) cell15_990
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple997_12 : Fin 16 → F := fun i => (([978224299,634958587,1360872818,1250496332,1477585937,903977067,3697979,1054902921,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint997_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 997)) = tuple997_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((978224299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 997 column1 978224299 (by rfl) cell1_997
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((634958587 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 997 column2 634958587 (by rfl) cell2_997
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1360872818 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 997 column3 1360872818 (by rfl) cell3_997
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1250496332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 997 column4 1250496332 (by rfl) cell4_997
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1477585937 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 997 column5 1477585937 (by rfl) cell5_997
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((903977067 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 997 column6 903977067 (by rfl) cell6_997
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((3697979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 997 column7 3697979 (by rfl) cell7_997
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 997) + ((0 : Nat) : F) = ((1054902921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 997 column8 1054902921 (by rfl) cell8_997
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1002_1 : Fin 16 → F := fun i => (([243181334,1894619127,980979724,1926231910,1014937521,1721902269,1884143556,699080001,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1002_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1002)) = tuple1002_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((243181334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1002 column0 243181334 (by rfl) cell0_1002
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1894619127 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1002 column1 1894619127 (by rfl) cell1_1002
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((980979724 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1002 column2 980979724 (by rfl) cell2_1002
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1926231910 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1002 column3 1926231910 (by rfl) cell3_1002
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1014937521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1002 column4 1014937521 (by rfl) cell4_1002
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1721902269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1002 column5 1721902269 (by rfl) cell5_1002
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1884143556 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1002 column6 1884143556 (by rfl) cell6_1002
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((699080001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1002 column7 699080001 (by rfl) cell7_1002
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1006_13 : Fin 16 → F := fun i => (([1854352920,832816870,700423213,741487172,893344836,836942247,40251976,1163553508,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1006_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1006)) = tuple1006_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1854352920 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1006 column8 1854352920 (by rfl) cell8_1006
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((832816870 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1006 column9 832816870 (by rfl) cell9_1006
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((700423213 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1006 column10 700423213 (by rfl) cell10_1006
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((741487172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 1006 column11 741487172 (by rfl) cell11_1006
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((893344836 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 1006 column12 893344836 (by rfl) cell12_1006
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((836942247 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 1006 column13 836942247 (by rfl) cell13_1006
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((40251976 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 1006 column14 40251976 (by rfl) cell14_1006
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1163553508 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 1006 column15 1163553508 (by rfl) cell15_1006
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1014_6 : Fin 16 → F := fun i => (([100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1014_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1014)) = tuple1014_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1014) + ((0 : Nat) : F) = ((100000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1014 column0 100000 (by rfl) cell0_1014
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1015_8 : Fin 16 → F := fun i => (([49963,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1015_8 :
    R0P.copyPatternTuple (R0P.copyPatterns 8)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1015)) = tuple1015_8 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1015) + ((0 : Nat) : F) = ((49963 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1015 column1 49963 (by rfl) cell1_1015
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
