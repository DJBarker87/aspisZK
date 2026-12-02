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

def tuple11_1 : Fin 16 → F := fun i => (([1967559015,2092266178,1816447638,1496948681,1324459687,502476513,577877898,2003386950,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint11_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 11)) = tuple11_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1967559015 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 11 column0 1967559015 (by rfl) cell0_11
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((2092266178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 11 column1 2092266178 (by rfl) cell1_11
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1816447638 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 11 column2 1816447638 (by rfl) cell2_11
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1496948681 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 11 column3 1496948681 (by rfl) cell3_11
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((1324459687 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 11 column4 1324459687 (by rfl) cell4_11
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((502476513 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 11 column5 502476513 (by rfl) cell5_11
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((577877898 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 11 column6 577877898 (by rfl) cell6_11
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 11) + ((0 : Nat) : F) = ((2003386950 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 11 column7 2003386950 (by rfl) cell7_11
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple32_0 : Fin 16 → F := fun i => (([1486472303,2046950795,1360587153,28152474,1986468304,2055816169,532679855,450460013,745650330,791509082,1134241047,1588768653,1037801768,1437320940,342289046,603313409] : List Nat).getD i.val 0 : F)
theorem endpoint32_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 32)) = tuple32_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1486472303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 32 column0 1486472303 (by rfl) cell0_32
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((2046950795 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 32 column1 2046950795 (by rfl) cell1_32
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1360587153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 32 column2 1360587153 (by rfl) cell2_32
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((28152474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 32 column3 28152474 (by rfl) cell3_32
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1986468304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 32 column4 1986468304 (by rfl) cell4_32
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((2055816169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 32 column5 2055816169 (by rfl) cell5_32
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((532679855 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 32 column6 532679855 (by rfl) cell6_32
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((450460013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 32 column7 450460013 (by rfl) cell7_32
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((745650330 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 32 column8 745650330 (by rfl) cell8_32
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((791509082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 32 column9 791509082 (by rfl) cell9_32
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1134241047 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 32 column10 1134241047 (by rfl) cell10_32
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1588768653 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 32 column11 1588768653 (by rfl) cell11_32
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1037801768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 32 column12 1037801768 (by rfl) cell12_32
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((1437320940 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 32 column13 1437320940 (by rfl) cell13_32
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((342289046 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 32 column14 342289046 (by rfl) cell14_32
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 32) + ((0 : Nat) : F) = ((603313409 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 32 column15 603313409 (by rfl) cell15_32

def tuple48_0 : Fin 16 → F := fun i => (([230586428,41714931,875494284,721182931,723729364,869818747,1372832500,2123952090,1034986162,1606153849,1735181646,1962684701,1469515223,207066049,1302215074,205562547] : List Nat).getD i.val 0 : F)
theorem endpoint48_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 48)) = tuple48_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((230586428 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 48 column0 230586428 (by rfl) cell0_48
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((41714931 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 48 column1 41714931 (by rfl) cell1_48
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((875494284 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 48 column2 875494284 (by rfl) cell2_48
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((721182931 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 48 column3 721182931 (by rfl) cell3_48
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((723729364 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 48 column4 723729364 (by rfl) cell4_48
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((869818747 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 48 column5 869818747 (by rfl) cell5_48
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1372832500 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 48 column6 1372832500 (by rfl) cell6_48
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((2123952090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 48 column7 2123952090 (by rfl) cell7_48
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1034986162 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 48 column8 1034986162 (by rfl) cell8_48
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1606153849 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 48 column9 1606153849 (by rfl) cell9_48
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1735181646 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 48 column10 1735181646 (by rfl) cell10_48
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1962684701 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 48 column11 1962684701 (by rfl) cell11_48
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1469515223 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 48 column12 1469515223 (by rfl) cell12_48
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((207066049 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 48 column13 207066049 (by rfl) cell13_48
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((1302215074 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 48 column14 1302215074 (by rfl) cell14_48
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 48) + ((0 : Nat) : F) = ((205562547 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 48 column15 205562547 (by rfl) cell15_48

def tuple75_1 : Fin 16 → F := fun i => (([312742190,588883887,1907714748,1732564171,1707830483,1567043554,1008426545,668706262,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint75_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 75)) = tuple75_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((312742190 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 75 column0 312742190 (by rfl) cell0_75
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((588883887 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 75 column1 588883887 (by rfl) cell1_75
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1907714748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 75 column2 1907714748 (by rfl) cell2_75
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1732564171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 75 column3 1732564171 (by rfl) cell3_75
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1707830483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 75 column4 1707830483 (by rfl) cell4_75
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1567043554 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 75 column5 1567043554 (by rfl) cell5_75
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((1008426545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 75 column6 1008426545 (by rfl) cell6_75
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 75) + ((0 : Nat) : F) = ((668706262 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 75 column7 668706262 (by rfl) cell7_75
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple92_1 : Fin 16 → F := fun i => (([837920573,115879142,2055019511,1521803977,1661120545,37413886,1848694399,989225250,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint92_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 92)) = tuple92_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((837920573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 92 column0 837920573 (by rfl) cell0_92
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((115879142 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 92 column1 115879142 (by rfl) cell1_92
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((2055019511 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 92 column2 2055019511 (by rfl) cell2_92
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((1521803977 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 92 column3 1521803977 (by rfl) cell3_92
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((1661120545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 92 column4 1661120545 (by rfl) cell4_92
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((37413886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 92 column5 37413886 (by rfl) cell5_92
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((1848694399 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 92 column6 1848694399 (by rfl) cell6_92
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 92) + ((0 : Nat) : F) = ((989225250 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 92 column7 989225250 (by rfl) cell7_92
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple112_10 : Fin 16 → F := fun i => (([1765770168,1737406305,790834575,802308689,698415972,149179118,1321867729,2098002574,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint112_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 112)) = tuple112_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((1765770168 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 112 column8 1765770168 (by rfl) cell8_112
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((1737406305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 112 column9 1737406305 (by rfl) cell9_112
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((790834575 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 112 column10 790834575 (by rfl) cell10_112
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((802308689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 112 column11 802308689 (by rfl) cell11_112
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((698415972 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 112 column12 698415972 (by rfl) cell12_112
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((149179118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 112 column13 149179118 (by rfl) cell13_112
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((0 : Nat) : F) = ((1321867729 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 112 column14 1321867729 (by rfl) cell14_112
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 112) + ((1051521018 : Nat) : F) = ((2098002574 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 112 column15 1046481556 (by rfl) cell15_112)).trans
      (checked_offset 1046481556 1051521018 2098002574 0 PTOP.Satisfier.OffsetCertificate.offset14)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple139_1 : Fin 16 → F := fun i => (([509159737,353003348,1648704770,1824349249,1997019218,2123110806,2018293626,829727207,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint139_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 139)) = tuple139_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((509159737 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 139 column0 509159737 (by rfl) cell0_139
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((353003348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 139 column1 353003348 (by rfl) cell1_139
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((1648704770 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 139 column2 1648704770 (by rfl) cell2_139
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((1824349249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 139 column3 1824349249 (by rfl) cell3_139
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((1997019218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 139 column4 1997019218 (by rfl) cell4_139
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((2123110806 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 139 column5 2123110806 (by rfl) cell5_139
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((2018293626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 139 column6 2018293626 (by rfl) cell6_139
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 139) + ((0 : Nat) : F) = ((829727207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 139 column7 829727207 (by rfl) cell7_139
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple156_1 : Fin 16 → F := fun i => (([509159737,353003348,1648704770,1824349249,1997019218,2123110806,2018293626,829727207,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint156_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 156)) = tuple156_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((509159737 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 156 column0 509159737 (by rfl) cell0_156
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((353003348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 156 column1 353003348 (by rfl) cell1_156
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((1648704770 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 156 column2 1648704770 (by rfl) cell2_156
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((1824349249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 156 column3 1824349249 (by rfl) cell3_156
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((1997019218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 156 column4 1997019218 (by rfl) cell4_156
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((2123110806 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 156 column5 2123110806 (by rfl) cell5_156
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((2018293626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 156 column6 2018293626 (by rfl) cell6_156
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 156) + ((0 : Nat) : F) = ((829727207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 156 column7 829727207 (by rfl) cell7_156
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple176_10 : Fin 16 → F := fun i => (([244193611,984304317,1467689208,2063463197,1766003332,1300835127,1578947755,745931587,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint176_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 176)) = tuple176_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((244193611 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 176 column8 244193611 (by rfl) cell8_176
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((984304317 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 176 column9 984304317 (by rfl) cell9_176
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((1467689208 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 176 column10 1467689208 (by rfl) cell10_176
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((2063463197 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 176 column11 2063463197 (by rfl) cell11_176
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((1766003332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 176 column12 1766003332 (by rfl) cell12_176
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((1300835127 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 176 column13 1300835127 (by rfl) cell13_176
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((0 : Nat) : F) = ((1578947755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 176 column14 1578947755 (by rfl) cell14_176
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 176) + ((1051521018 : Nat) : F) = ((745931587 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 176 column15 1841894216 (by rfl) cell15_176)).trans
      (checked_offset 1841894216 1051521018 745931587 1 PTOP.Satisfier.OffsetCertificate.offset24)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple203_1 : Fin 16 → F := fun i => (([1170651893,1869721749,805725588,1790244005,120025483,280029817,1402967647,1991355600,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint203_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 203)) = tuple203_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((1170651893 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 203 column0 1170651893 (by rfl) cell0_203
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((1869721749 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 203 column1 1869721749 (by rfl) cell1_203
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((805725588 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 203 column2 805725588 (by rfl) cell2_203
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((1790244005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 203 column3 1790244005 (by rfl) cell3_203
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((120025483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 203 column4 120025483 (by rfl) cell4_203
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((280029817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 203 column5 280029817 (by rfl) cell5_203
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((1402967647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 203 column6 1402967647 (by rfl) cell6_203
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 203) + ((0 : Nat) : F) = ((1991355600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 203 column7 1991355600 (by rfl) cell7_203
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple220_1 : Fin 16 → F := fun i => (([1170651893,1869721749,805725588,1790244005,120025483,280029817,1402967647,1991355600,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint220_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 220)) = tuple220_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((1170651893 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 220 column0 1170651893 (by rfl) cell0_220
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((1869721749 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 220 column1 1869721749 (by rfl) cell1_220
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((805725588 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 220 column2 805725588 (by rfl) cell2_220
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((1790244005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 220 column3 1790244005 (by rfl) cell3_220
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((120025483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 220 column4 120025483 (by rfl) cell4_220
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((280029817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 220 column5 280029817 (by rfl) cell5_220
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((1402967647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 220 column6 1402967647 (by rfl) cell6_220
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 220) + ((0 : Nat) : F) = ((1991355600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 220 column7 1991355600 (by rfl) cell7_220
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple240_10 : Fin 16 → F := fun i => (([418360492,472096212,871749117,98906847,2026788776,1504737042,407274798,1800828893,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint240_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 240)) = tuple240_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((418360492 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 240 column8 418360492 (by rfl) cell8_240
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((472096212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 240 column9 472096212 (by rfl) cell9_240
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((871749117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 240 column10 871749117 (by rfl) cell10_240
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((98906847 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 240 column11 98906847 (by rfl) cell11_240
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((2026788776 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 240 column12 2026788776 (by rfl) cell12_240
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((1504737042 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 240 column13 1504737042 (by rfl) cell13_240
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((0 : Nat) : F) = ((407274798 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 240 column14 407274798 (by rfl) cell14_240
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 240) + ((1051521018 : Nat) : F) = ((1800828893 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 240 column15 749307875 (by rfl) cell15_240)).trans
      (checked_offset 749307875 1051521018 1800828893 0 PTOP.Satisfier.OffsetCertificate.offset8)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple267_1 : Fin 16 → F := fun i => (([2119287960,1198157487,1485793523,303191794,885606814,490621725,1004442295,707972010,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint267_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 267)) = tuple267_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((2119287960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 267 column0 2119287960 (by rfl) cell0_267
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((1198157487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 267 column1 1198157487 (by rfl) cell1_267
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((1485793523 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 267 column2 1485793523 (by rfl) cell2_267
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((303191794 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 267 column3 303191794 (by rfl) cell3_267
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((885606814 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 267 column4 885606814 (by rfl) cell4_267
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((490621725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 267 column5 490621725 (by rfl) cell5_267
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((1004442295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 267 column6 1004442295 (by rfl) cell6_267
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 267) + ((0 : Nat) : F) = ((707972010 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 267 column7 707972010 (by rfl) cell7_267
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple284_1 : Fin 16 → F := fun i => (([2119287960,1198157487,1485793523,303191794,885606814,490621725,1004442295,707972010,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint284_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 284)) = tuple284_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((2119287960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 284 column0 2119287960 (by rfl) cell0_284
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((1198157487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 284 column1 1198157487 (by rfl) cell1_284
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((1485793523 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 284 column2 1485793523 (by rfl) cell2_284
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((303191794 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 284 column3 303191794 (by rfl) cell3_284
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((885606814 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 284 column4 885606814 (by rfl) cell4_284
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((490621725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 284 column5 490621725 (by rfl) cell5_284
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((1004442295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 284 column6 1004442295 (by rfl) cell6_284
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 284) + ((0 : Nat) : F) = ((707972010 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 284 column7 707972010 (by rfl) cell7_284
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple304_10 : Fin 16 → F := fun i => (([1239966481,992485427,1397515674,466658549,2071909237,712995354,2047452742,1680224983,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint304_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 304)) = tuple304_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((1239966481 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 304 column8 1239966481 (by rfl) cell8_304
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((992485427 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 304 column9 992485427 (by rfl) cell9_304
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((1397515674 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 304 column10 1397515674 (by rfl) cell10_304
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((466658549 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 304 column11 466658549 (by rfl) cell11_304
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((2071909237 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 304 column12 2071909237 (by rfl) cell12_304
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((712995354 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 304 column13 712995354 (by rfl) cell13_304
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((0 : Nat) : F) = ((2047452742 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 304 column14 2047452742 (by rfl) cell14_304
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 304) + ((1051521018 : Nat) : F) = ((1680224983 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 304 column15 628703965 (by rfl) cell15_304)).trans
      (checked_offset 628703965 1051521018 1680224983 0 PTOP.Satisfier.OffsetCertificate.offset7)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple331_1 : Fin 16 → F := fun i => (([1355121207,1257711766,1757444657,50398934,183997355,1529552261,1707599884,969285976,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint331_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 331)) = tuple331_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1355121207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 331 column0 1355121207 (by rfl) cell0_331
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1257711766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 331 column1 1257711766 (by rfl) cell1_331
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1757444657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 331 column2 1757444657 (by rfl) cell2_331
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((50398934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 331 column3 50398934 (by rfl) cell3_331
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((183997355 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 331 column4 183997355 (by rfl) cell4_331
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1529552261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 331 column5 1529552261 (by rfl) cell5_331
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((1707599884 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 331 column6 1707599884 (by rfl) cell6_331
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 331) + ((0 : Nat) : F) = ((969285976 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 331 column7 969285976 (by rfl) cell7_331
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple348_1 : Fin 16 → F := fun i => (([1355121207,1257711766,1757444657,50398934,183997355,1529552261,1707599884,969285976,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint348_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 348)) = tuple348_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((1355121207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 348 column0 1355121207 (by rfl) cell0_348
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((1257711766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 348 column1 1257711766 (by rfl) cell1_348
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((1757444657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 348 column2 1757444657 (by rfl) cell2_348
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((50398934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 348 column3 50398934 (by rfl) cell3_348
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((183997355 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 348 column4 183997355 (by rfl) cell4_348
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((1529552261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 348 column5 1529552261 (by rfl) cell5_348
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((1707599884 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 348 column6 1707599884 (by rfl) cell6_348
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 348) + ((0 : Nat) : F) = ((969285976 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 348 column7 969285976 (by rfl) cell7_348
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple368_10 : Fin 16 → F := fun i => (([1519171444,1235587172,1671492368,1449613582,547369941,1621086153,266860322,450526803,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint368_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 368)) = tuple368_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((1519171444 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 368 column8 1519171444 (by rfl) cell8_368
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((1235587172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 368 column9 1235587172 (by rfl) cell9_368
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((1671492368 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 368 column10 1671492368 (by rfl) cell10_368
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((1449613582 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 368 column11 1449613582 (by rfl) cell11_368
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((547369941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 368 column12 547369941 (by rfl) cell12_368
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((1621086153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 368 column13 1621086153 (by rfl) cell13_368
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((0 : Nat) : F) = ((266860322 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 368 column14 266860322 (by rfl) cell14_368
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 368) + ((1051521018 : Nat) : F) = ((450526803 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 368 column15 1546489432 (by rfl) cell15_368)).trans
      (checked_offset 1546489432 1051521018 450526803 1 PTOP.Satisfier.OffsetCertificate.offset17)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple395_1 : Fin 16 → F := fun i => (([978224299,634958587,1360872818,1250496332,1477585937,903977067,3697979,1054902921,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint395_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 395)) = tuple395_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((978224299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 395 column0 978224299 (by rfl) cell0_395
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((634958587 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 395 column1 634958587 (by rfl) cell1_395
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1360872818 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 395 column2 1360872818 (by rfl) cell2_395
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1250496332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 395 column3 1250496332 (by rfl) cell3_395
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1477585937 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 395 column4 1477585937 (by rfl) cell4_395
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((903977067 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 395 column5 903977067 (by rfl) cell5_395
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((3697979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 395 column6 3697979 (by rfl) cell6_395
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 395) + ((0 : Nat) : F) = ((1054902921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 395 column7 1054902921 (by rfl) cell7_395
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple416_0 : Fin 16 → F := fun i => (([485564958,927562179,1358251640,592033474,704499221,1322727570,2106315175,1506576883,1045243172,1349818980,327972289,1862295048,463754306,591769178,1157541724,1141928860] : List Nat).getD i.val 0 : F)
theorem endpoint416_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 416)) = tuple416_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((485564958 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 416 column0 485564958 (by rfl) cell0_416
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((927562179 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 416 column1 927562179 (by rfl) cell1_416
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1358251640 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 416 column2 1358251640 (by rfl) cell2_416
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((592033474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 416 column3 592033474 (by rfl) cell3_416
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((704499221 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 416 column4 704499221 (by rfl) cell4_416
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1322727570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 416 column5 1322727570 (by rfl) cell5_416
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((2106315175 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 416 column6 2106315175 (by rfl) cell6_416
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1506576883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 416 column7 1506576883 (by rfl) cell7_416
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1045243172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 416 column8 1045243172 (by rfl) cell8_416
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1349818980 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 416 column9 1349818980 (by rfl) cell9_416
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((327972289 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 416 column10 327972289 (by rfl) cell10_416
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1862295048 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 416 column11 1862295048 (by rfl) cell11_416
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((463754306 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 416 column12 463754306 (by rfl) cell12_416
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((591769178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 416 column13 591769178 (by rfl) cell13_416
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1157541724 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 416 column14 1157541724 (by rfl) cell14_416
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 416) + ((0 : Nat) : F) = ((1141928860 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 416 column15 1141928860 (by rfl) cell15_416

def tuple448_0 : Fin 16 → F := fun i => (([1849977905,93507612,197311378,462445329,1768659689,13900567,782979331,875529414,1527233553,1806867603,965062907,469752408,2105123324,2013447718,1073045586,2142084414] : List Nat).getD i.val 0 : F)
theorem endpoint448_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 448)) = tuple448_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1849977905 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 448 column0 1849977905 (by rfl) cell0_448
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((93507612 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 448 column1 93507612 (by rfl) cell1_448
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((197311378 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 448 column2 197311378 (by rfl) cell2_448
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((462445329 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 448 column3 462445329 (by rfl) cell3_448
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1768659689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 448 column4 1768659689 (by rfl) cell4_448
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((13900567 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 448 column5 13900567 (by rfl) cell5_448
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((782979331 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 448 column6 782979331 (by rfl) cell6_448
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((875529414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 448 column7 875529414 (by rfl) cell7_448
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1527233553 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 448 column8 1527233553 (by rfl) cell8_448
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1806867603 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 448 column9 1806867603 (by rfl) cell9_448
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((965062907 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 448 column10 965062907 (by rfl) cell10_448
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((469752408 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 448 column11 469752408 (by rfl) cell11_448
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((2105123324 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 448 column12 2105123324 (by rfl) cell12_448
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((2013447718 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 448 column13 2013447718 (by rfl) cell13_448
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((1073045586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 448 column14 1073045586 (by rfl) cell14_448
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 448) + ((0 : Nat) : F) = ((2142084414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 448 column15 2142084414 (by rfl) cell15_448

def tuple475_1 : Fin 16 → F := fun i => (([150201529,2016943842,1227474155,2112363975,1802273340,1692676002,70036890,1763100598,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint475_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 475)) = tuple475_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((150201529 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 475 column0 150201529 (by rfl) cell0_475
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((2016943842 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 475 column1 2016943842 (by rfl) cell1_475
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((1227474155 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 475 column2 1227474155 (by rfl) cell2_475
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((2112363975 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 475 column3 2112363975 (by rfl) cell3_475
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((1802273340 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 475 column4 1802273340 (by rfl) cell4_475
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((1692676002 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 475 column5 1692676002 (by rfl) cell5_475
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((70036890 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 475 column6 70036890 (by rfl) cell6_475
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 475) + ((0 : Nat) : F) = ((1763100598 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 475 column7 1763100598 (by rfl) cell7_475
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple508_6 : Fin 16 → F := fun i => (([49963,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint508_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 508)) = tuple508_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 508) + ((0 : Nat) : F) = ((49963 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 508 column0 49963 (by rfl) cell0_508
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple539_1 : Fin 16 → F := fun i => (([1381031549,1315060334,1908600572,731103052,1282572012,897548395,1917146797,740974632,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint539_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 539)) = tuple539_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((1381031549 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 539 column0 1381031549 (by rfl) cell0_539
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((1315060334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 539 column1 1315060334 (by rfl) cell1_539
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((1908600572 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 539 column2 1908600572 (by rfl) cell2_539
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((731103052 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 539 column3 731103052 (by rfl) cell3_539
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((1282572012 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 539 column4 1282572012 (by rfl) cell4_539
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((897548395 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 539 column5 897548395 (by rfl) cell5_539
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((1917146797 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 539 column6 1917146797 (by rfl) cell6_539
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 539) + ((0 : Nat) : F) = ((740974632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 539 column7 740974632 (by rfl) cell7_539
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple556_1 : Fin 16 → F := fun i => (([563239216,1178778958,805785792,551357048,952635279,402098192,104988034,1870439431,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint556_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 556)) = tuple556_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((563239216 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 556 column0 563239216 (by rfl) cell0_556
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((1178778958 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 556 column1 1178778958 (by rfl) cell1_556
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((805785792 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 556 column2 805785792 (by rfl) cell2_556
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((551357048 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 556 column3 551357048 (by rfl) cell3_556
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((952635279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 556 column4 952635279 (by rfl) cell4_556
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((402098192 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 556 column5 402098192 (by rfl) cell5_556
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((104988034 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 556 column6 104988034 (by rfl) cell6_556
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 556) + ((0 : Nat) : F) = ((1870439431 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 556 column7 1870439431 (by rfl) cell7_556
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 346725128 1051521018 1398246146 0 PTOP.Satisfier.OffsetCertificate.offset4)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple603_1 : Fin 16 → F := fun i => (([1665341183,1323717279,2045105420,673418016,1305162831,1906296790,863278034,1034585486,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint603_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 603)) = tuple603_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((1665341183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 603 column0 1665341183 (by rfl) cell0_603
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((1323717279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 603 column1 1323717279 (by rfl) cell1_603
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((2045105420 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 603 column2 2045105420 (by rfl) cell2_603
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((673418016 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 603 column3 673418016 (by rfl) cell3_603
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((1305162831 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 603 column4 1305162831 (by rfl) cell4_603
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((1906296790 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 603 column5 1906296790 (by rfl) cell5_603
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((863278034 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 603 column6 863278034 (by rfl) cell6_603
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 603) + ((0 : Nat) : F) = ((1034585486 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 603 column7 1034585486 (by rfl) cell7_603
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple620_1 : Fin 16 → F := fun i => (([1665341183,1323717279,2045105420,673418016,1305162831,1906296790,863278034,1034585486,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint620_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 620)) = tuple620_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((1665341183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 620 column0 1665341183 (by rfl) cell0_620
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((1323717279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 620 column1 1323717279 (by rfl) cell1_620
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((2045105420 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 620 column2 2045105420 (by rfl) cell2_620
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((673418016 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 620 column3 673418016 (by rfl) cell3_620
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((1305162831 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 620 column4 1305162831 (by rfl) cell4_620
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((1906296790 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 620 column5 1906296790 (by rfl) cell5_620
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((863278034 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 620 column6 863278034 (by rfl) cell6_620
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 620) + ((0 : Nat) : F) = ((1034585486 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 620 column7 1034585486 (by rfl) cell7_620
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 1841894216 1051521018 745931587 1 PTOP.Satisfier.OffsetCertificate.offset24)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple667_1 : Fin 16 → F := fun i => (([562877020,2112051532,1203899513,298365970,969694151,787316397,2075278576,412351085,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint667_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 667)) = tuple667_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((562877020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 667 column0 562877020 (by rfl) cell0_667
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((2112051532 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 667 column1 2112051532 (by rfl) cell1_667
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((1203899513 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 667 column2 1203899513 (by rfl) cell2_667
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((298365970 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 667 column3 298365970 (by rfl) cell3_667
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((969694151 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 667 column4 969694151 (by rfl) cell4_667
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((787316397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 667 column5 787316397 (by rfl) cell5_667
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((2075278576 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 667 column6 2075278576 (by rfl) cell6_667
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 667) + ((0 : Nat) : F) = ((412351085 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 667 column7 412351085 (by rfl) cell7_667
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple684_1 : Fin 16 → F := fun i => (([562877020,2112051532,1203899513,298365970,969694151,787316397,2075278576,412351085,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint684_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 684)) = tuple684_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((562877020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 684 column0 562877020 (by rfl) cell0_684
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((2112051532 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 684 column1 2112051532 (by rfl) cell1_684
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((1203899513 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 684 column2 1203899513 (by rfl) cell2_684
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((298365970 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 684 column3 298365970 (by rfl) cell3_684
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((969694151 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 684 column4 969694151 (by rfl) cell4_684
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((787316397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 684 column5 787316397 (by rfl) cell5_684
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((2075278576 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 684 column6 2075278576 (by rfl) cell6_684
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 684) + ((0 : Nat) : F) = ((412351085 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 684 column7 412351085 (by rfl) cell7_684
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 749307875 1051521018 1800828893 0 PTOP.Satisfier.OffsetCertificate.offset8)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple731_1 : Fin 16 → F := fun i => (([400183536,1603134395,2140001801,1191802586,2067890301,1440841453,972231783,409651000,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint731_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 731)) = tuple731_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((400183536 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 731 column0 400183536 (by rfl) cell0_731
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1603134395 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 731 column1 1603134395 (by rfl) cell1_731
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((2140001801 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 731 column2 2140001801 (by rfl) cell2_731
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1191802586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 731 column3 1191802586 (by rfl) cell3_731
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((2067890301 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 731 column4 2067890301 (by rfl) cell4_731
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((1440841453 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 731 column5 1440841453 (by rfl) cell5_731
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((972231783 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 731 column6 972231783 (by rfl) cell6_731
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 731) + ((0 : Nat) : F) = ((409651000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 731 column7 409651000 (by rfl) cell7_731
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple748_1 : Fin 16 → F := fun i => (([400183536,1603134395,2140001801,1191802586,2067890301,1440841453,972231783,409651000,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint748_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 748)) = tuple748_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((400183536 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 748 column0 400183536 (by rfl) cell0_748
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1603134395 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 748 column1 1603134395 (by rfl) cell1_748
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((2140001801 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 748 column2 2140001801 (by rfl) cell2_748
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1191802586 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 748 column3 1191802586 (by rfl) cell3_748
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((2067890301 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 748 column4 2067890301 (by rfl) cell4_748
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((1440841453 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 748 column5 1440841453 (by rfl) cell5_748
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((972231783 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 748 column6 972231783 (by rfl) cell6_748
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 748) + ((0 : Nat) : F) = ((409651000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 748 column7 409651000 (by rfl) cell7_748
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 628703965 1051521018 1680224983 0 PTOP.Satisfier.OffsetCertificate.offset7)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple795_1 : Fin 16 → F := fun i => (([152479424,1554924591,1018266202,982421579,1745409538,1381297110,997160090,627124119,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint795_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 795)) = tuple795_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((152479424 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 795 column0 152479424 (by rfl) cell0_795
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((1554924591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 795 column1 1554924591 (by rfl) cell1_795
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((1018266202 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 795 column2 1018266202 (by rfl) cell2_795
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((982421579 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 795 column3 982421579 (by rfl) cell3_795
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((1745409538 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 795 column4 1745409538 (by rfl) cell4_795
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((1381297110 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 795 column5 1381297110 (by rfl) cell5_795
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((997160090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 795 column6 997160090 (by rfl) cell6_795
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 795) + ((0 : Nat) : F) = ((627124119 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 795 column7 627124119 (by rfl) cell7_795
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple812_1 : Fin 16 → F := fun i => (([152479424,1554924591,1018266202,982421579,1745409538,1381297110,997160090,627124119,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint812_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 812)) = tuple812_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((152479424 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 812 column0 152479424 (by rfl) cell0_812
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((1554924591 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 812 column1 1554924591 (by rfl) cell1_812
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((1018266202 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 812 column2 1018266202 (by rfl) cell2_812
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((982421579 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 812 column3 982421579 (by rfl) cell3_812
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((1745409538 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 812 column4 1745409538 (by rfl) cell4_812
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((1381297110 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 812 column5 1381297110 (by rfl) cell5_812
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((997160090 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 812 column6 997160090 (by rfl) cell6_812
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 812) + ((0 : Nat) : F) = ((627124119 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 812 column7 627124119 (by rfl) cell7_812
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 1546489432 1051521018 450526803 1 PTOP.Satisfier.OffsetCertificate.offset17)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple860_1 : Fin 16 → F := fun i => (([1803855340,1731825362,466273590,128254105,1279837180,623748615,1515083649,1977307468,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint860_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 860)) = tuple860_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1803855340 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 860 column0 1803855340 (by rfl) cell0_860
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1731825362 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 860 column1 1731825362 (by rfl) cell1_860
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((466273590 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 860 column2 466273590 (by rfl) cell2_860
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((128254105 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 860 column3 128254105 (by rfl) cell3_860
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1279837180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 860 column4 1279837180 (by rfl) cell4_860
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((623748615 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 860 column5 623748615 (by rfl) cell5_860
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1515083649 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 860 column6 1515083649 (by rfl) cell6_860
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 860) + ((0 : Nat) : F) = ((1977307468 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 860 column7 1977307468 (by rfl) cell7_860
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple880_10 : Fin 16 → F := fun i => (([1729023651,1706429577,1124032288,386680741,1361931657,410941682,1212618993,118974108,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint880_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 880)) = tuple880_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((1729023651 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 880 column8 1729023651 (by rfl) cell8_880
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((1706429577 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 880 column9 1706429577 (by rfl) cell9_880
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((1124032288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 880 column10 1124032288 (by rfl) cell10_880
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((386680741 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 880 column11 386680741 (by rfl) cell11_880
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((1361931657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 880 column12 1361931657 (by rfl) cell12_880
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((410941682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 880 column13 410941682 (by rfl) cell13_880
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((0 : Nat) : F) = ((1212618993 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 880 column14 1212618993 (by rfl) cell14_880
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 880) + ((1051521018 : Nat) : F) = ((118974108 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 880 column15 1214936737 (by rfl) cell15_880)).trans
      (checked_offset 1214936737 1051521018 118974108 1 PTOP.Satisfier.OffsetCertificate.offset16)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple908_1 : Fin 16 → F := fun i => (([793058632,336400000,1339364768,1297710693,2134882746,1374262145,2018324474,1223758479,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint908_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 908)) = tuple908_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((793058632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 908 column0 793058632 (by rfl) cell0_908
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((336400000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 908 column1 336400000 (by rfl) cell1_908
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((1339364768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 908 column2 1339364768 (by rfl) cell2_908
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((1297710693 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 908 column3 1297710693 (by rfl) cell3_908
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((2134882746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 908 column4 2134882746 (by rfl) cell4_908
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((1374262145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 908 column5 1374262145 (by rfl) cell5_908
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((2018324474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 908 column6 2018324474 (by rfl) cell6_908
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 908) + ((0 : Nat) : F) = ((1223758479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 908 column7 1223758479 (by rfl) cell7_908
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple914_13 : Fin 16 → F := fun i => (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint914_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 914)) = tuple914_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 914 column8 0 (by rfl) cell8_914
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 914 column9 0 (by rfl) cell9_914
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 914 column10 0 (by rfl) cell10_914
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 914 column11 0 (by rfl) cell11_914
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 914 column12 0 (by rfl) cell12_914
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 914 column13 0 (by rfl) cell13_914
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 914 column14 0 (by rfl) cell14_914
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 914) + ((0 : Nat) : F) = ((0 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 914 column15 0 (by rfl) cell15_914
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple921_12 : Fin 16 → F := fun i => (([893726095,971404246,969768728,307840426,71587222,491628878,418163929,1493243258,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint921_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 921)) = tuple921_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((893726095 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 921 column1 893726095 (by rfl) cell1_921
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((971404246 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 921 column2 971404246 (by rfl) cell2_921
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((969768728 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 921 column3 969768728 (by rfl) cell3_921
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((307840426 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 921 column4 307840426 (by rfl) cell4_921
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((71587222 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 921 column5 71587222 (by rfl) cell5_921
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((491628878 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 921 column6 491628878 (by rfl) cell6_921
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((418163929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 921 column7 418163929 (by rfl) cell7_921
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 921) + ((0 : Nat) : F) = ((1493243258 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 921 column8 1493243258 (by rfl) cell8_921
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple926_1 : Fin 16 → F := fun i => (([516596606,1509637704,1474427869,1950164664,1010754755,1114738437,1683406467,1676721938,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint926_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 926)) = tuple926_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((516596606 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 926 column0 516596606 (by rfl) cell0_926
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1509637704 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 926 column1 1509637704 (by rfl) cell1_926
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1474427869 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 926 column2 1474427869 (by rfl) cell2_926
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1950164664 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 926 column3 1950164664 (by rfl) cell3_926
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1010754755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 926 column4 1010754755 (by rfl) cell4_926
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1114738437 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 926 column5 1114738437 (by rfl) cell5_926
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1683406467 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 926 column6 1683406467 (by rfl) cell6_926
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 926) + ((0 : Nat) : F) = ((1676721938 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 926 column7 1676721938 (by rfl) cell7_926
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple930_13 : Fin 16 → F := fun i => (([1057897051,1132946363,794377079,1971564389,1255722275,926653737,2031728153,2024887573,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint930_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 930)) = tuple930_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1057897051 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 930 column8 1057897051 (by rfl) cell8_930
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1132946363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 930 column9 1132946363 (by rfl) cell9_930
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((794377079 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 930 column10 794377079 (by rfl) cell10_930
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1971564389 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 930 column11 1971564389 (by rfl) cell11_930
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((1255722275 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 930 column12 1255722275 (by rfl) cell12_930
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((926653737 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 930 column13 926653737 (by rfl) cell13_930
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2031728153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 930 column14 2031728153 (by rfl) cell14_930
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 930) + ((0 : Nat) : F) = ((2024887573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 930 column15 2024887573 (by rfl) cell15_930
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple937_12 : Fin 16 → F := fun i => (([1489687639,1449926459,1595794063,621265915,1411447460,568499752,1518310932,344319098,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint937_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 937)) = tuple937_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1489687639 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 937 column1 1489687639 (by rfl) cell1_937
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1449926459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 937 column2 1449926459 (by rfl) cell2_937
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1595794063 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 937 column3 1595794063 (by rfl) cell3_937
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((621265915 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 937 column4 621265915 (by rfl) cell4_937
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1411447460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 937 column5 1411447460 (by rfl) cell5_937
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((568499752 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 937 column6 568499752 (by rfl) cell6_937
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((1518310932 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 937 column7 1518310932 (by rfl) cell7_937
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 937) + ((0 : Nat) : F) = ((344319098 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 937 column8 344319098 (by rfl) cell8_937
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple942_1 : Fin 16 → F := fun i => (([592491531,1921464589,415577383,95777553,455452348,1925943269,1538705082,507372338,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint942_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 942)) = tuple942_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((592491531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 942 column0 592491531 (by rfl) cell0_942
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1921464589 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 942 column1 1921464589 (by rfl) cell1_942
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((415577383 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 942 column2 415577383 (by rfl) cell2_942
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((95777553 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 942 column3 95777553 (by rfl) cell3_942
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((455452348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 942 column4 455452348 (by rfl) cell4_942
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1925943269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 942 column5 1925943269 (by rfl) cell5_942
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((1538705082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 942 column6 1538705082 (by rfl) cell6_942
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 942) + ((0 : Nat) : F) = ((507372338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 942 column7 507372338 (by rfl) cell7_942
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple946_13 : Fin 16 → F := fun i => (([673192756,38070812,1453532835,1340577407,368420458,1834405704,270061815,711700631,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint946_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 946)) = tuple946_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((673192756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 946 column8 673192756 (by rfl) cell8_946
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((38070812 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 946 column9 38070812 (by rfl) cell9_946
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1453532835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 946 column10 1453532835 (by rfl) cell10_946
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1340577407 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 946 column11 1340577407 (by rfl) cell11_946
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((368420458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 946 column12 368420458 (by rfl) cell12_946
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((1834405704 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 946 column13 1834405704 (by rfl) cell13_946
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((270061815 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 946 column14 270061815 (by rfl) cell14_946
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 946) + ((0 : Nat) : F) = ((711700631 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 946 column15 711700631 (by rfl) cell15_946
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple953_12 : Fin 16 → F := fun i => (([1344237505,551337507,1341819020,1040148279,1322652059,174456026,1823774480,784561348,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint953_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 953)) = tuple953_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1344237505 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 953 column1 1344237505 (by rfl) cell1_953
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((551337507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 953 column2 551337507 (by rfl) cell2_953
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1341819020 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 953 column3 1341819020 (by rfl) cell3_953
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1040148279 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 953 column4 1040148279 (by rfl) cell4_953
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1322652059 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 953 column5 1322652059 (by rfl) cell5_953
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((174456026 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 953 column6 174456026 (by rfl) cell6_953
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((1823774480 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 953 column7 1823774480 (by rfl) cell7_953
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 953) + ((0 : Nat) : F) = ((784561348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 953 column8 784561348 (by rfl) cell8_953
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple958_1 : Fin 16 → F := fun i => (([384250099,601891249,258656721,132823024,935675180,327166287,1331266249,344691755,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint958_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 958)) = tuple958_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((384250099 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 958 column0 384250099 (by rfl) cell0_958
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((601891249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 958 column1 601891249 (by rfl) cell1_958
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((258656721 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 958 column2 258656721 (by rfl) cell2_958
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((132823024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 958 column3 132823024 (by rfl) cell3_958
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((935675180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 958 column4 935675180 (by rfl) cell4_958
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((327166287 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 958 column5 327166287 (by rfl) cell5_958
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((1331266249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 958 column6 1331266249 (by rfl) cell6_958
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 958) + ((0 : Nat) : F) = ((344691755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 958 column7 344691755 (by rfl) cell7_958
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple962_13 : Fin 16 → F := fun i => (([986339640,660349625,1012157959,454024326,987656904,622864739,1150440730,1280042062,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint962_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 962)) = tuple962_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((986339640 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 962 column8 986339640 (by rfl) cell8_962
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((660349625 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 962 column9 660349625 (by rfl) cell9_962
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1012157959 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 962 column10 1012157959 (by rfl) cell10_962
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((454024326 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 962 column11 454024326 (by rfl) cell11_962
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((987656904 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 962 column12 987656904 (by rfl) cell12_962
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((622864739 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 962 column13 622864739 (by rfl) cell13_962
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1150440730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 962 column14 1150440730 (by rfl) cell14_962
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 962) + ((0 : Nat) : F) = ((1280042062 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 962 column15 1280042062 (by rfl) cell15_962
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple969_12 : Fin 16 → F := fun i => (([1810817486,432813709,1554065349,1441367132,2036163764,1128746313,377848665,738186267,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint969_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 969)) = tuple969_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1810817486 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 969 column1 1810817486 (by rfl) cell1_969
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((432813709 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 969 column2 432813709 (by rfl) cell2_969
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1554065349 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 969 column3 1554065349 (by rfl) cell3_969
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1441367132 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 969 column4 1441367132 (by rfl) cell4_969
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((2036163764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 969 column5 2036163764 (by rfl) cell5_969
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((1128746313 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 969 column6 1128746313 (by rfl) cell6_969
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((377848665 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 969 column7 377848665 (by rfl) cell7_969
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 969) + ((0 : Nat) : F) = ((738186267 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 969 column8 738186267 (by rfl) cell8_969
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple974_1 : Fin 16 → F := fun i => (([2091794252,1834292291,479065882,1922024013,1674323865,1106377958,1492249410,1024981764,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint974_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 974)) = tuple974_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((2091794252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 974 column0 2091794252 (by rfl) cell0_974
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1834292291 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 974 column1 1834292291 (by rfl) cell1_974
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((479065882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 974 column2 479065882 (by rfl) cell2_974
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1922024013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 974 column3 1922024013 (by rfl) cell3_974
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1674323865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 974 column4 1674323865 (by rfl) cell4_974
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1106377958 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 974 column5 1106377958 (by rfl) cell5_974
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1492249410 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 974 column6 1492249410 (by rfl) cell6_974
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 974) + ((0 : Nat) : F) = ((1024981764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 974 column7 1024981764 (by rfl) cell7_974
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple978_13 : Fin 16 → F := fun i => (([1796237568,1862343136,1954463912,1190686266,364700025,46960257,671215600,1214723477,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint978_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 978)) = tuple978_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1796237568 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 978 column8 1796237568 (by rfl) cell8_978
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1862343136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 978 column9 1862343136 (by rfl) cell9_978
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1954463912 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 978 column10 1954463912 (by rfl) cell10_978
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1190686266 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 978 column11 1190686266 (by rfl) cell11_978
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((364700025 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 978 column12 364700025 (by rfl) cell12_978
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((46960257 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 978 column13 46960257 (by rfl) cell13_978
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((671215600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 978 column14 671215600 (by rfl) cell14_978
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 978) + ((0 : Nat) : F) = ((1214723477 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 978 column15 1214723477 (by rfl) cell15_978
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple985_12 : Fin 16 → F := fun i => (([1865484644,406263719,329989759,886801733,453023180,82805912,2091766891,1988991969,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint985_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 985)) = tuple985_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((1865484644 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 985 column1 1865484644 (by rfl) cell1_985
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((406263719 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 985 column2 406263719 (by rfl) cell2_985
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((329989759 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 985 column3 329989759 (by rfl) cell3_985
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((886801733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 985 column4 886801733 (by rfl) cell4_985
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((453023180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 985 column5 453023180 (by rfl) cell5_985
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((82805912 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 985 column6 82805912 (by rfl) cell6_985
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((2091766891 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 985 column7 2091766891 (by rfl) cell7_985
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 985) + ((0 : Nat) : F) = ((1988991969 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 985 column8 1988991969 (by rfl) cell8_985
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple990_1 : Fin 16 → F := fun i => (([362652883,2086199858,582538073,796688083,2048509397,1975126960,292034207,1095615407,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint990_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 990)) = tuple990_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((362652883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 990 column0 362652883 (by rfl) cell0_990
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2086199858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 990 column1 2086199858 (by rfl) cell1_990
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((582538073 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 990 column2 582538073 (by rfl) cell2_990
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((796688083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 990 column3 796688083 (by rfl) cell3_990
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((2048509397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 990 column4 2048509397 (by rfl) cell4_990
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1975126960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 990 column5 1975126960 (by rfl) cell5_990
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((292034207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 990 column6 292034207 (by rfl) cell6_990
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 990) + ((0 : Nat) : F) = ((1095615407 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 990 column7 1095615407 (by rfl) cell7_990
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple994_13 : Fin 16 → F := fun i => (([19381883,1308966873,251977766,474343397,2069732268,1863820229,152153379,665567443,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint994_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 994)) = tuple994_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((19381883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 994 column8 19381883 (by rfl) cell8_994
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1308966873 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 994 column9 1308966873 (by rfl) cell9_994
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((251977766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 994 column10 251977766 (by rfl) cell10_994
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((474343397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 994 column11 474343397 (by rfl) cell11_994
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((2069732268 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 994 column12 2069732268 (by rfl) cell12_994
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((1863820229 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 994 column13 1863820229 (by rfl) cell13_994
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((152153379 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 994 column14 152153379 (by rfl) cell14_994
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 994) + ((0 : Nat) : F) = ((665567443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 994 column15 665567443 (by rfl) cell15_994
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1001_12 : Fin 16 → F := fun i => (([1729023651,1706429577,1124032288,386680741,1361931657,410941682,1212618993,118974108,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1001_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1001)) = tuple1001_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1729023651 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1001 column1 1729023651 (by rfl) cell1_1001
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1706429577 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1001 column2 1706429577 (by rfl) cell2_1001
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1124032288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1001 column3 1124032288 (by rfl) cell3_1001
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((386680741 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1001 column4 386680741 (by rfl) cell4_1001
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1361931657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1001 column5 1361931657 (by rfl) cell5_1001
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((410941682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1001 column6 410941682 (by rfl) cell6_1001
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((1212618993 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1001 column7 1212618993 (by rfl) cell7_1001
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1001) + ((0 : Nat) : F) = ((118974108 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1001 column8 118974108 (by rfl) cell8_1001
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1006_1 : Fin 16 → F := fun i => (([793058632,336400000,1339364768,1297710693,2134882746,1374262145,2018324474,1223758479,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1006_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1006)) = tuple1006_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((793058632 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1006 column0 793058632 (by rfl) cell0_1006
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((336400000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1006 column1 336400000 (by rfl) cell1_1006
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1339364768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1006 column2 1339364768 (by rfl) cell2_1006
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1297710693 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1006 column3 1297710693 (by rfl) cell3_1006
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((2134882746 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1006 column4 2134882746 (by rfl) cell4_1006
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1374262145 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1006 column5 1374262145 (by rfl) cell5_1006
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((2018324474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1006 column6 2018324474 (by rfl) cell6_1006
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1006) + ((0 : Nat) : F) = ((1223758479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1006 column7 1223758479 (by rfl) cell7_1006
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1012_7 : Fin 16 → F := fun i => (([49963,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1012_7 :
    R0P.copyPatternTuple (R0P.copyPatterns 7)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1012)) = tuple1012_7 := by
  funext i
  fin_cases i
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1012) + ((0 : Nat) : F) = ((49963 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1012 column10 49963 (by rfl) cell10_1012
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1015_6 : Fin 16 → F := fun i => (([50000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1015_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1015)) = tuple1015_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 1015) + ((0 : Nat) : F) = ((50000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 1015 column0 50000 (by rfl) cell0_1015
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1018_11 : Fin 16 → F := fun i => (([1081574909,1625685136,1643468662,267410686,324801956,227863808,1064633986,1831932785,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1018_11 :
    R0P.copyPatternTuple (R0P.copyPatterns 11)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1018)) = tuple1018_11 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((1081574909 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 1018 column2 1081574909 (by rfl) cell2_1018
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((1625685136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 1018 column3 1625685136 (by rfl) cell3_1018
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((1643468662 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 1018 column4 1643468662 (by rfl) cell4_1018
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((267410686 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 1018 column5 267410686 (by rfl) cell5_1018
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((324801956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 1018 column6 324801956 (by rfl) cell6_1018
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((227863808 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 1018 column7 227863808 (by rfl) cell7_1018
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((1064633986 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1018 column8 1064633986 (by rfl) cell8_1018
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1018) + ((0 : Nat) : F) = ((1831932785 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1018 column9 1831932785 (by rfl) cell9_1018
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
