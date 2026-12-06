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

def tuple27_0 : Fin 16 → F := fun i => (([1486472303,2046950795,1360587153,28152474,1986468304,2055816169,532679855,450460013,745650330,791509082,1134241047,1588768653,1037801768,1437320940,342289046,603313409] : List Nat).getD i.val 0 : F)
theorem endpoint27_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 27)) = tuple27_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1486472303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 27 column0 1486472303 (by rfl) cell0_27
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((2046950795 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 27 column1 2046950795 (by rfl) cell1_27
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1360587153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 27 column2 1360587153 (by rfl) cell2_27
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((28152474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 27 column3 28152474 (by rfl) cell3_27
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1986468304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 27 column4 1986468304 (by rfl) cell4_27
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((2055816169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 27 column5 2055816169 (by rfl) cell5_27
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((532679855 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 27 column6 532679855 (by rfl) cell6_27
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((450460013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 27 column7 450460013 (by rfl) cell7_27
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((745650330 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 27 column8 745650330 (by rfl) cell8_27
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((791509082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 27 column9 791509082 (by rfl) cell9_27
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1134241047 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 27 column10 1134241047 (by rfl) cell10_27
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1588768653 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 27 column11 1588768653 (by rfl) cell11_27
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1037801768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 27 column12 1037801768 (by rfl) cell12_27
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((1437320940 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 27 column13 1437320940 (by rfl) cell13_27
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((342289046 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 27 column14 342289046 (by rfl) cell14_27
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 27) + ((0 : Nat) : F) = ((603313409 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 27 column15 603313409 (by rfl) cell15_27

def tuple44_2 : Fin 16 → F := fun i => (([1626135856,1934614120,274933886,1540271791,1069101913,319773384,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint44_2 :
    R0P.copyPatternTuple (R0P.copyPatterns 2)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 44)) = tuple44_2 := by
  funext i
  fin_cases i
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((1626135856 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 44 column2 1626135856 (by rfl) cell2_44
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((1934614120 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 44 column3 1934614120 (by rfl) cell3_44
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((274933886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 44 column4 274933886 (by rfl) cell4_44
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((1540271791 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 44 column5 1540271791 (by rfl) cell5_44
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((1069101913 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 44 column6 1069101913 (by rfl) cell6_44
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 44) + ((0 : Nat) : F) = ((319773384 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 44 column7 319773384 (by rfl) cell7_44
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple60_4 : Fin 16 → F := fun i => (([605776078,1858546061,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint60_4 :
    R0P.copyPatternTuple (R0P.copyPatterns 4)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 60)) = tuple60_4 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 60) + ((0 : Nat) : F) = ((605776078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 60 column0 605776078 (by rfl) cell0_60
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 60) + ((0 : Nat) : F) = ((1858546061 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 60 column1 1858546061 (by rfl) cell1_60
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple80_10 : Fin 16 → F := fun i => (([312742190,588883887,1907714748,1732564171,1707830483,1567043554,1008426545,668706262,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint80_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 80)) = tuple80_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((312742190 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 80 column8 312742190 (by rfl) cell8_80
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((588883887 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 80 column9 588883887 (by rfl) cell9_80
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1907714748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 80 column10 1907714748 (by rfl) cell10_80
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1732564171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 80 column11 1732564171 (by rfl) cell11_80
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1707830483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 80 column12 1707830483 (by rfl) cell12_80
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1567043554 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 80 column13 1567043554 (by rfl) cell13_80
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((0 : Nat) : F) = ((1008426545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 80 column14 1008426545 (by rfl) cell14_80
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 80) + ((1051521018 : Nat) : F) = ((668706262 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 80 column15 1764668891 (by rfl) cell15_80)).trans
      (checked_offset 1764668891 1051521018 668706262 1 PTOP.Satisfier.OffsetCertificate.offset21)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple107_1 : Fin 16 → F := fun i => (([1765770168,1737406305,790834575,802308689,698415972,149179118,1321867729,2098002574,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint107_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 107)) = tuple107_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((1765770168 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 107 column0 1765770168 (by rfl) cell0_107
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((1737406305 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 107 column1 1737406305 (by rfl) cell1_107
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((790834575 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 107 column2 790834575 (by rfl) cell2_107
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((802308689 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 107 column3 802308689 (by rfl) cell3_107
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((698415972 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 107 column4 698415972 (by rfl) cell4_107
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((149179118 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 107 column5 149179118 (by rfl) cell5_107
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((1321867729 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 107 column6 1321867729 (by rfl) cell6_107
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 107) + ((0 : Nat) : F) = ((2098002574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 107 column7 2098002574 (by rfl) cell7_107
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple124_1 : Fin 16 → F := fun i => (([516596606,1509637704,1474427869,1950164664,1010754755,1114738437,1683406467,1676721938,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint124_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 124)) = tuple124_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((516596606 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 124 column0 516596606 (by rfl) cell0_124
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1509637704 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 124 column1 1509637704 (by rfl) cell1_124
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1474427869 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 124 column2 1474427869 (by rfl) cell2_124
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1950164664 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 124 column3 1950164664 (by rfl) cell3_124
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1010754755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 124 column4 1010754755 (by rfl) cell4_124
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1114738437 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 124 column5 1114738437 (by rfl) cell5_124
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1683406467 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 124 column6 1683406467 (by rfl) cell6_124
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 124) + ((0 : Nat) : F) = ((1676721938 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 124 column7 1676721938 (by rfl) cell7_124
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple144_10 : Fin 16 → F := fun i => (([1410054462,673771449,940847521,274330358,1719505495,1690439941,203201419,1855504616,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint144_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 144)) = tuple144_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((1410054462 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 144 column8 1410054462 (by rfl) cell8_144
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((673771449 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 144 column9 673771449 (by rfl) cell9_144
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((940847521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 144 column10 940847521 (by rfl) cell10_144
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((274330358 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 144 column11 274330358 (by rfl) cell11_144
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((1719505495 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 144 column12 1719505495 (by rfl) cell12_144
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((1690439941 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 144 column13 1690439941 (by rfl) cell13_144
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((0 : Nat) : F) = ((203201419 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 144 column14 203201419 (by rfl) cell14_144
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 144) + ((1051521018 : Nat) : F) = ((1855504616 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 144 column15 803983598 (by rfl) cell15_144)).trans
      (checked_offset 803983598 1051521018 1855504616 0 PTOP.Satisfier.OffsetCertificate.offset10)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple171_1 : Fin 16 → F := fun i => (([592491531,1921464589,415577383,95777553,455452348,1925943269,1538705082,507372338,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint171_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 171)) = tuple171_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((592491531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 171 column0 592491531 (by rfl) cell0_171
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1921464589 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 171 column1 1921464589 (by rfl) cell1_171
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((415577383 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 171 column2 415577383 (by rfl) cell2_171
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((95777553 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 171 column3 95777553 (by rfl) cell3_171
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((455452348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 171 column4 455452348 (by rfl) cell4_171
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1925943269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 171 column5 1925943269 (by rfl) cell5_171
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((1538705082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 171 column6 1538705082 (by rfl) cell6_171
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 171) + ((0 : Nat) : F) = ((507372338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 171 column7 507372338 (by rfl) cell7_171
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple188_1 : Fin 16 → F := fun i => (([592491531,1921464589,415577383,95777553,455452348,1925943269,1538705082,507372338,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint188_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 188)) = tuple188_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((592491531 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 188 column0 592491531 (by rfl) cell0_188
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1921464589 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 188 column1 1921464589 (by rfl) cell1_188
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((415577383 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 188 column2 415577383 (by rfl) cell2_188
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((95777553 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 188 column3 95777553 (by rfl) cell3_188
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((455452348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 188 column4 455452348 (by rfl) cell4_188
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1925943269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 188 column5 1925943269 (by rfl) cell5_188
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((1538705082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 188 column6 1538705082 (by rfl) cell6_188
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 188) + ((0 : Nat) : F) = ((507372338 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 188 column7 507372338 (by rfl) cell7_188
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple208_10 : Fin 16 → F := fun i => (([27092219,1272373356,998194489,1458413288,887470405,1204987730,864453460,553704718,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint208_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 208)) = tuple208_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((27092219 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 208 column8 27092219 (by rfl) cell8_208
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((1272373356 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 208 column9 1272373356 (by rfl) cell9_208
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((998194489 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 208 column10 998194489 (by rfl) cell10_208
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((1458413288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 208 column11 1458413288 (by rfl) cell11_208
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((887470405 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 208 column12 887470405 (by rfl) cell12_208
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((1204987730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 208 column13 1204987730 (by rfl) cell13_208
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((0 : Nat) : F) = ((864453460 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 208 column14 864453460 (by rfl) cell14_208
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 208) + ((1051521018 : Nat) : F) = ((553704718 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 208 column15 1649667347 (by rfl) cell15_208)).trans
      (checked_offset 1649667347 1051521018 553704718 1 PTOP.Satisfier.OffsetCertificate.offset18)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple235_1 : Fin 16 → F := fun i => (([384250099,601891249,258656721,132823024,935675180,327166287,1331266249,344691755,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint235_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 235)) = tuple235_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((384250099 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 235 column0 384250099 (by rfl) cell0_235
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((601891249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 235 column1 601891249 (by rfl) cell1_235
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((258656721 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 235 column2 258656721 (by rfl) cell2_235
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((132823024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 235 column3 132823024 (by rfl) cell3_235
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((935675180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 235 column4 935675180 (by rfl) cell4_235
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((327166287 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 235 column5 327166287 (by rfl) cell5_235
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((1331266249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 235 column6 1331266249 (by rfl) cell6_235
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 235) + ((0 : Nat) : F) = ((344691755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 235 column7 344691755 (by rfl) cell7_235
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple252_1 : Fin 16 → F := fun i => (([384250099,601891249,258656721,132823024,935675180,327166287,1331266249,344691755,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint252_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 252)) = tuple252_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((384250099 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 252 column0 384250099 (by rfl) cell0_252
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((601891249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 252 column1 601891249 (by rfl) cell1_252
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((258656721 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 252 column2 258656721 (by rfl) cell2_252
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((132823024 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 252 column3 132823024 (by rfl) cell3_252
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((935675180 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 252 column4 935675180 (by rfl) cell4_252
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((327166287 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 252 column5 327166287 (by rfl) cell5_252
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((1331266249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 252 column6 1331266249 (by rfl) cell6_252
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 252) + ((0 : Nat) : F) = ((344691755 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 252 column7 344691755 (by rfl) cell7_252
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple272_10 : Fin 16 → F := fun i => (([2118470693,1706590589,2128512933,167263577,409542414,1323179656,1880070613,2053396184,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint272_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 272)) = tuple272_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2118470693 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 272 column8 2118470693 (by rfl) cell8_272
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((1706590589 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 272 column9 1706590589 (by rfl) cell9_272
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((2128512933 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 272 column10 2128512933 (by rfl) cell10_272
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((167263577 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 272 column11 167263577 (by rfl) cell11_272
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((409542414 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 272 column12 409542414 (by rfl) cell12_272
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((1323179656 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 272 column13 1323179656 (by rfl) cell13_272
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((0 : Nat) : F) = ((1880070613 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 272 column14 1880070613 (by rfl) cell14_272
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 272) + ((1051521018 : Nat) : F) = ((2053396184 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 272 column15 1001875166 (by rfl) cell15_272)).trans
      (checked_offset 1001875166 1051521018 2053396184 0 PTOP.Satisfier.OffsetCertificate.offset12)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple299_1 : Fin 16 → F := fun i => (([2091794252,1834292291,479065882,1922024013,1674323865,1106377958,1492249410,1024981764,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint299_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 299)) = tuple299_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((2091794252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 299 column0 2091794252 (by rfl) cell0_299
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1834292291 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 299 column1 1834292291 (by rfl) cell1_299
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((479065882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 299 column2 479065882 (by rfl) cell2_299
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1922024013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 299 column3 1922024013 (by rfl) cell3_299
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1674323865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 299 column4 1674323865 (by rfl) cell4_299
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1106377958 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 299 column5 1106377958 (by rfl) cell5_299
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1492249410 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 299 column6 1492249410 (by rfl) cell6_299
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 299) + ((0 : Nat) : F) = ((1024981764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 299 column7 1024981764 (by rfl) cell7_299
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple316_1 : Fin 16 → F := fun i => (([2091794252,1834292291,479065882,1922024013,1674323865,1106377958,1492249410,1024981764,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint316_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 316)) = tuple316_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((2091794252 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 316 column0 2091794252 (by rfl) cell0_316
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((1834292291 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 316 column1 1834292291 (by rfl) cell1_316
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((479065882 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 316 column2 479065882 (by rfl) cell2_316
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((1922024013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 316 column3 1922024013 (by rfl) cell3_316
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((1674323865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 316 column4 1674323865 (by rfl) cell4_316
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((1106377958 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 316 column5 1106377958 (by rfl) cell5_316
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((1492249410 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 316 column6 1492249410 (by rfl) cell6_316
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 316) + ((0 : Nat) : F) = ((1024981764 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 316 column7 1024981764 (by rfl) cell7_316
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple336_10 : Fin 16 → F := fun i => (([1127845264,662862400,84021756,995080286,1419670571,1966281459,837284626,2083375353,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint336_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 336)) = tuple336_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((1127845264 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 336 column8 1127845264 (by rfl) cell8_336
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((662862400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 336 column9 662862400 (by rfl) cell9_336
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((84021756 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 336 column10 84021756 (by rfl) cell10_336
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((995080286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 336 column11 995080286 (by rfl) cell11_336
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((1419670571 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 336 column12 1419670571 (by rfl) cell12_336
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((1966281459 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 336 column13 1966281459 (by rfl) cell13_336
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((0 : Nat) : F) = ((837284626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 336 column14 837284626 (by rfl) cell14_336
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 336) + ((1051521018 : Nat) : F) = ((2083375353 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 336 column15 1031854335 (by rfl) cell15_336)).trans
      (checked_offset 1031854335 1051521018 2083375353 0 PTOP.Satisfier.OffsetCertificate.offset13)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple363_1 : Fin 16 → F := fun i => (([362652883,2086199858,582538073,796688083,2048509397,1975126960,292034207,1095615407,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint363_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 363)) = tuple363_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((362652883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 363 column0 362652883 (by rfl) cell0_363
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((2086199858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 363 column1 2086199858 (by rfl) cell1_363
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((582538073 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 363 column2 582538073 (by rfl) cell2_363
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((796688083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 363 column3 796688083 (by rfl) cell3_363
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((2048509397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 363 column4 2048509397 (by rfl) cell4_363
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((1975126960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 363 column5 1975126960 (by rfl) cell5_363
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((292034207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 363 column6 292034207 (by rfl) cell6_363
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 363) + ((0 : Nat) : F) = ((1095615407 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 363 column7 1095615407 (by rfl) cell7_363
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple380_1 : Fin 16 → F := fun i => (([362652883,2086199858,582538073,796688083,2048509397,1975126960,292034207,1095615407,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint380_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 380)) = tuple380_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((362652883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 380 column0 362652883 (by rfl) cell0_380
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2086199858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 380 column1 2086199858 (by rfl) cell1_380
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((582538073 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 380 column2 582538073 (by rfl) cell2_380
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((796688083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 380 column3 796688083 (by rfl) cell3_380
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((2048509397 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 380 column4 2048509397 (by rfl) cell4_380
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((1975126960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 380 column5 1975126960 (by rfl) cell5_380
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((292034207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 380 column6 292034207 (by rfl) cell6_380
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 380) + ((0 : Nat) : F) = ((1095615407 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 380 column7 1095615407 (by rfl) cell7_380
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple411_0 : Fin 16 → F := fun i => (([485564958,927562179,1358251640,592033474,704499221,1322727570,2106315175,1506576883,1045243172,1349818980,327972289,1862295048,463754306,591769178,1157541724,1141928860] : List Nat).getD i.val 0 : F)
theorem endpoint411_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 411)) = tuple411_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((485564958 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 411 column0 485564958 (by rfl) cell0_411
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((927562179 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 411 column1 927562179 (by rfl) cell1_411
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1358251640 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 411 column2 1358251640 (by rfl) cell2_411
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((592033474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 411 column3 592033474 (by rfl) cell3_411
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((704499221 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 411 column4 704499221 (by rfl) cell4_411
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1322727570 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 411 column5 1322727570 (by rfl) cell5_411
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((2106315175 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 411 column6 2106315175 (by rfl) cell6_411
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1506576883 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 411 column7 1506576883 (by rfl) cell7_411
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1045243172 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 411 column8 1045243172 (by rfl) cell8_411
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1349818980 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 411 column9 1349818980 (by rfl) cell9_411
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((327972289 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 411 column10 327972289 (by rfl) cell10_411
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1862295048 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 411 column11 1862295048 (by rfl) cell11_411
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((463754306 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 411 column12 463754306 (by rfl) cell12_411
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((591769178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 411 column13 591769178 (by rfl) cell13_411
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1157541724 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 411 column14 1157541724 (by rfl) cell14_411
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 411) + ((0 : Nat) : F) = ((1141928860 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 411 column15 1141928860 (by rfl) cell15_411

def tuple428_5 : Fin 16 → F := fun i => (([605776078,1858546061,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint428_5 :
    R0P.copyPatternTuple (R0P.copyPatterns 5)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 428)) = tuple428_5 := by
  funext i
  fin_cases i
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((605776078 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 428 column6 605776078 (by rfl) cell6_428
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 428) + ((0 : Nat) : F) = ((1858546061 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 428 column7 1858546061 (by rfl) cell7_428
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple460_6 : Fin 16 → F := fun i => (([50000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint460_6 :
    R0P.copyPatternTuple (R0P.copyPatterns 6)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 460)) = tuple460_6 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 460) + ((0 : Nat) : F) = ((50000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 460 column0 50000 (by rfl) cell0_460
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple496_0 : Fin 16 → F := fun i => (([1486472303,2046950795,1360587153,28152474,1986468304,2055816169,532679855,450460013,745650330,791509082,1134241047,1588768653,1037801768,1437320940,342289046,603313409] : List Nat).getD i.val 0 : F)
theorem endpoint496_0 :
    R0P.copyPatternTuple (R0P.copyPatterns 0)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 496)) = tuple496_0 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1486472303 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 496 column0 1486472303 (by rfl) cell0_496
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((2046950795 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 496 column1 2046950795 (by rfl) cell1_496
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1360587153 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 496 column2 1360587153 (by rfl) cell2_496
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((28152474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 496 column3 28152474 (by rfl) cell3_496
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1986468304 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 496 column4 1986468304 (by rfl) cell4_496
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((2055816169 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 496 column5 2055816169 (by rfl) cell5_496
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((532679855 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 496 column6 532679855 (by rfl) cell6_496
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((450460013 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 496 column7 450460013 (by rfl) cell7_496
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((745650330 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 496 column8 745650330 (by rfl) cell8_496
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((791509082 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 496 column9 791509082 (by rfl) cell9_496
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1134241047 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 496 column10 1134241047 (by rfl) cell10_496
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1588768653 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 496 column11 1588768653 (by rfl) cell11_496
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1037801768 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 496 column12 1037801768 (by rfl) cell12_496
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((1437320940 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 496 column13 1437320940 (by rfl) cell13_496
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((342289046 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 496 column14 342289046 (by rfl) cell14_496
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 496) + ((0 : Nat) : F) = ((603313409 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 496 column15 603313409 (by rfl) cell15_496

def tuple523_1 : Fin 16 → F := fun i => (([1081574909,1625685136,1643468662,267410686,324801956,227863808,1064633986,1831932785,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint523_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 523)) = tuple523_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((1081574909 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 523 column0 1081574909 (by rfl) cell0_523
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((1625685136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 523 column1 1625685136 (by rfl) cell1_523
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((1643468662 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 523 column2 1643468662 (by rfl) cell2_523
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((267410686 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 523 column3 267410686 (by rfl) cell3_523
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((324801956 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 523 column4 324801956 (by rfl) cell4_523
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((227863808 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 523 column5 227863808 (by rfl) cell5_523
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((1064633986 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 523 column6 1064633986 (by rfl) cell6_523
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 523) + ((0 : Nat) : F) = ((1831932785 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 523 column7 1831932785 (by rfl) cell7_523
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple544_10 : Fin 16 → F := fun i => (([1381031549,1315060334,1908600572,731103052,1282572012,897548395,1917146797,740974632,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint544_10 :
    R0P.copyPatternTuple (R0P.copyPatterns 10)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 544)) = tuple544_10 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((1381031549 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 544 column8 1381031549 (by rfl) cell8_544
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((1315060334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 544 column9 1315060334 (by rfl) cell9_544
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((1908600572 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 544 column10 1908600572 (by rfl) cell10_544
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((731103052 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 544 column11 731103052 (by rfl) cell11_544
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((1282572012 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 544 column12 1282572012 (by rfl) cell12_544
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((897548395 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 544 column13 897548395 (by rfl) cell13_544
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((0 : Nat) : F) = ((1917146797 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 544 column14 1917146797 (by rfl) cell14_544
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 544) + ((1051521018 : Nat) : F) = ((740974632 : Nat) : F)
    exact (congrArg (fun x : F => x + ((1051521018 : Nat) : F)) (pre_read 15 544 column15 1836937261 (by rfl) cell15_544)).trans
      (checked_offset 1836937261 1051521018 740974632 1 PTOP.Satisfier.OffsetCertificate.offset23)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple571_1 : Fin 16 → F := fun i => (([114655183,640005607,2090496490,616755336,1375444496,1890164959,2045018929,311236045,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint571_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 571)) = tuple571_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((114655183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 571 column0 114655183 (by rfl) cell0_571
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((640005607 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 571 column1 640005607 (by rfl) cell1_571
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((2090496490 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 571 column2 2090496490 (by rfl) cell2_571
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((616755336 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 571 column3 616755336 (by rfl) cell3_571
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((1375444496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 571 column4 1375444496 (by rfl) cell4_571
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((1890164959 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 571 column5 1890164959 (by rfl) cell5_571
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((2045018929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 571 column6 2045018929 (by rfl) cell6_571
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 571) + ((0 : Nat) : F) = ((311236045 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 571 column7 311236045 (by rfl) cell7_571
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple588_1 : Fin 16 → F := fun i => (([114655183,640005607,2090496490,616755336,1375444496,1890164959,2045018929,311236045,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint588_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 588)) = tuple588_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((114655183 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 588 column0 114655183 (by rfl) cell0_588
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((640005607 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 588 column1 640005607 (by rfl) cell1_588
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((2090496490 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 588 column2 2090496490 (by rfl) cell2_588
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((616755336 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 588 column3 616755336 (by rfl) cell3_588
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((1375444496 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 588 column4 1375444496 (by rfl) cell4_588
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((1890164959 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 588 column5 1890164959 (by rfl) cell5_588
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((2045018929 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 588 column6 2045018929 (by rfl) cell6_588
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 588) + ((0 : Nat) : F) = ((311236045 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 588 column7 311236045 (by rfl) cell7_588
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 803983598 1051521018 1855504616 0 PTOP.Satisfier.OffsetCertificate.offset10)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple635_1 : Fin 16 → F := fun i => (([404938514,609415502,358037796,516712829,219387908,1544231916,1787189178,2029599716,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint635_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 635)) = tuple635_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((404938514 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 635 column0 404938514 (by rfl) cell0_635
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((609415502 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 635 column1 609415502 (by rfl) cell1_635
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((358037796 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 635 column2 358037796 (by rfl) cell2_635
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((516712829 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 635 column3 516712829 (by rfl) cell3_635
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((219387908 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 635 column4 219387908 (by rfl) cell4_635
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((1544231916 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 635 column5 1544231916 (by rfl) cell5_635
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((1787189178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 635 column6 1787189178 (by rfl) cell6_635
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 635) + ((0 : Nat) : F) = ((2029599716 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 635 column7 2029599716 (by rfl) cell7_635
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple652_1 : Fin 16 → F := fun i => (([404938514,609415502,358037796,516712829,219387908,1544231916,1787189178,2029599716,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint652_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 652)) = tuple652_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((404938514 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 652 column0 404938514 (by rfl) cell0_652
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((609415502 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 652 column1 609415502 (by rfl) cell1_652
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((358037796 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 652 column2 358037796 (by rfl) cell2_652
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((516712829 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 652 column3 516712829 (by rfl) cell3_652
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((219387908 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 652 column4 219387908 (by rfl) cell4_652
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((1544231916 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 652 column5 1544231916 (by rfl) cell5_652
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((1787189178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 652 column6 1787189178 (by rfl) cell6_652
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 652) + ((0 : Nat) : F) = ((2029599716 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 652 column7 2029599716 (by rfl) cell7_652
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 1649667347 1051521018 553704718 1 PTOP.Satisfier.OffsetCertificate.offset18)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple699_1 : Fin 16 → F := fun i => (([1925507353,1223897510,2047699321,364961265,2124025979,612291225,972216037,1610274479,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint699_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 699)) = tuple699_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((1925507353 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 699 column0 1925507353 (by rfl) cell0_699
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((1223897510 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 699 column1 1223897510 (by rfl) cell1_699
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((2047699321 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 699 column2 2047699321 (by rfl) cell2_699
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((364961265 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 699 column3 364961265 (by rfl) cell3_699
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((2124025979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 699 column4 2124025979 (by rfl) cell4_699
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((612291225 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 699 column5 612291225 (by rfl) cell5_699
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((972216037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 699 column6 972216037 (by rfl) cell6_699
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 699) + ((0 : Nat) : F) = ((1610274479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 699 column7 1610274479 (by rfl) cell7_699
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple716_1 : Fin 16 → F := fun i => (([1925507353,1223897510,2047699321,364961265,2124025979,612291225,972216037,1610274479,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint716_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 716)) = tuple716_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((1925507353 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 716 column0 1925507353 (by rfl) cell0_716
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((1223897510 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 716 column1 1223897510 (by rfl) cell1_716
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((2047699321 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 716 column2 2047699321 (by rfl) cell2_716
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((364961265 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 716 column3 364961265 (by rfl) cell3_716
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((2124025979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 716 column4 2124025979 (by rfl) cell4_716
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((612291225 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 716 column5 612291225 (by rfl) cell5_716
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((972216037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 716 column6 972216037 (by rfl) cell6_716
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 716) + ((0 : Nat) : F) = ((1610274479 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 716 column7 1610274479 (by rfl) cell7_716
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 1001875166 1051521018 2053396184 0 PTOP.Satisfier.OffsetCertificate.offset12)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple763_1 : Fin 16 → F := fun i => (([980592923,1137964512,1464669363,220616430,1884339039,1823594104,796198151,1031741136,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint763_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 763)) = tuple763_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((980592923 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 763 column0 980592923 (by rfl) cell0_763
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1137964512 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 763 column1 1137964512 (by rfl) cell1_763
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1464669363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 763 column2 1464669363 (by rfl) cell2_763
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((220616430 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 763 column3 220616430 (by rfl) cell3_763
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1884339039 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 763 column4 1884339039 (by rfl) cell4_763
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1823594104 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 763 column5 1823594104 (by rfl) cell5_763
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((796198151 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 763 column6 796198151 (by rfl) cell6_763
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 763) + ((0 : Nat) : F) = ((1031741136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 763 column7 1031741136 (by rfl) cell7_763
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple780_1 : Fin 16 → F := fun i => (([980592923,1137964512,1464669363,220616430,1884339039,1823594104,796198151,1031741136,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint780_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 780)) = tuple780_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((980592923 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 780 column0 980592923 (by rfl) cell0_780
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1137964512 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 780 column1 1137964512 (by rfl) cell1_780
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1464669363 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 780 column2 1464669363 (by rfl) cell2_780
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((220616430 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 780 column3 220616430 (by rfl) cell3_780
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1884339039 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 780 column4 1884339039 (by rfl) cell4_780
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1823594104 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 780 column5 1823594104 (by rfl) cell5_780
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((796198151 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 780 column6 796198151 (by rfl) cell6_780
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 780) + ((0 : Nat) : F) = ((1031741136 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 780 column7 1031741136 (by rfl) cell7_780
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
      (checked_offset 1031854335 1051521018 2083375353 0 PTOP.Satisfier.OffsetCertificate.offset13)
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple827_1 : Fin 16 → F := fun i => (([579103458,1663730562,1818544212,1323585945,1098620199,1498956286,1208730893,1696888690,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint827_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 827)) = tuple827_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((579103458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 827 column0 579103458 (by rfl) cell0_827
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1663730562 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 827 column1 1663730562 (by rfl) cell1_827
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1818544212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 827 column2 1818544212 (by rfl) cell2_827
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1323585945 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 827 column3 1323585945 (by rfl) cell3_827
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1098620199 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 827 column4 1098620199 (by rfl) cell4_827
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1498956286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 827 column5 1498956286 (by rfl) cell5_827
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1208730893 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 827 column6 1208730893 (by rfl) cell6_827
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 827) + ((0 : Nat) : F) = ((1696888690 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 827 column7 1696888690 (by rfl) cell7_827
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple844_1 : Fin 16 → F := fun i => (([579103458,1663730562,1818544212,1323585945,1098620199,1498956286,1208730893,1696888690,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint844_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 844)) = tuple844_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((579103458 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 844 column0 579103458 (by rfl) cell0_844
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1663730562 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 844 column1 1663730562 (by rfl) cell1_844
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1818544212 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 844 column2 1818544212 (by rfl) cell2_844
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1323585945 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 844 column3 1323585945 (by rfl) cell3_844
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1098620199 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 844 column4 1098620199 (by rfl) cell4_844
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1498956286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 844 column5 1498956286 (by rfl) cell5_844
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1208730893 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 844 column6 1208730893 (by rfl) cell6_844
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 844) + ((0 : Nat) : F) = ((1696888690 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 844 column7 1696888690 (by rfl) cell7_844
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple875_1 : Fin 16 → F := fun i => (([1729023651,1706429577,1124032288,386680741,1361931657,410941682,1212618993,118974108,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint875_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 875)) = tuple875_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1729023651 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 875 column0 1729023651 (by rfl) cell0_875
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1706429577 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 875 column1 1706429577 (by rfl) cell1_875
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1124032288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 875 column2 1124032288 (by rfl) cell2_875
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((386680741 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 875 column3 386680741 (by rfl) cell3_875
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1361931657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 875 column4 1361931657 (by rfl) cell4_875
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((410941682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 875 column5 410941682 (by rfl) cell5_875
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((1212618993 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 875 column6 1212618993 (by rfl) cell6_875
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 875) + ((0 : Nat) : F) = ((118974108 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 875 column7 118974108 (by rfl) cell7_875
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple892_1 : Fin 16 → F := fun i => (([243181334,1894619127,980979724,1926231910,1014937521,1721902269,1884143556,699080001,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint892_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 892)) = tuple892_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((243181334 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 892 column0 243181334 (by rfl) cell0_892
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1894619127 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 892 column1 1894619127 (by rfl) cell1_892
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((980979724 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 892 column2 980979724 (by rfl) cell2_892
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1926231910 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 892 column3 1926231910 (by rfl) cell3_892
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1014937521 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 892 column4 1014937521 (by rfl) cell4_892
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1721902269 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 892 column5 1721902269 (by rfl) cell5_892
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((1884143556 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 892 column6 1884143556 (by rfl) cell6_892
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 892) + ((0 : Nat) : F) = ((699080001 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 892 column7 699080001 (by rfl) cell7_892
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple913_12 : Fin 16 → F := fun i => (([2107025898,1273105680,2094769904,2086002999,1132711858,972348851,1527713673,606444593,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint913_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 913)) = tuple913_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((2107025898 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 913 column1 2107025898 (by rfl) cell1_913
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((1273105680 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 913 column2 1273105680 (by rfl) cell2_913
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((2094769904 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 913 column3 2094769904 (by rfl) cell3_913
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((2086002999 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 913 column4 2086002999 (by rfl) cell4_913
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((1132711858 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 913 column5 1132711858 (by rfl) cell5_913
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((972348851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 913 column6 972348851 (by rfl) cell6_913
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((1527713673 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 913 column7 1527713673 (by rfl) cell7_913
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 913) + ((0 : Nat) : F) = ((606444593 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 913 column8 606444593 (by rfl) cell8_913
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple918_1 : Fin 16 → F := fun i => (([837920573,115879142,2055019511,1521803977,1661120545,37413886,1848694399,989225250,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint918_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 918)) = tuple918_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((837920573 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 918 column0 837920573 (by rfl) cell0_918
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((115879142 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 918 column1 115879142 (by rfl) cell1_918
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((2055019511 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 918 column2 2055019511 (by rfl) cell2_918
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1521803977 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 918 column3 1521803977 (by rfl) cell3_918
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1661120545 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 918 column4 1661120545 (by rfl) cell4_918
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((37413886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 918 column5 37413886 (by rfl) cell5_918
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((1848694399 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 918 column6 1848694399 (by rfl) cell6_918
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 918) + ((0 : Nat) : F) = ((989225250 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 918 column7 989225250 (by rfl) cell7_918
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple922_13 : Fin 16 → F := fun i => (([141619947,1448060902,524379093,1944458907,1832113773,579270723,752346270,1038346536,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint922_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 922)) = tuple922_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((141619947 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 922 column8 141619947 (by rfl) cell8_922
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1448060902 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 922 column9 1448060902 (by rfl) cell9_922
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((524379093 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 922 column10 524379093 (by rfl) cell10_922
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1944458907 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 922 column11 1944458907 (by rfl) cell11_922
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1832113773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 922 column12 1832113773 (by rfl) cell12_922
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((579270723 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 922 column13 579270723 (by rfl) cell13_922
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((752346270 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 922 column14 752346270 (by rfl) cell14_922
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 922) + ((0 : Nat) : F) = ((1038346536 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 922 column15 1038346536 (by rfl) cell15_922
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple929_12 : Fin 16 → F := fun i => (([1948557856,1294228766,1699382434,1367599669,528317851,66696510,141767171,1707695283,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint929_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 929)) = tuple929_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1948557856 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 929 column1 1948557856 (by rfl) cell1_929
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1294228766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 929 column2 1294228766 (by rfl) cell2_929
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1699382434 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 929 column3 1699382434 (by rfl) cell3_929
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1367599669 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 929 column4 1367599669 (by rfl) cell4_929
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((528317851 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 929 column5 528317851 (by rfl) cell5_929
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((66696510 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 929 column6 66696510 (by rfl) cell6_929
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((141767171 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 929 column7 141767171 (by rfl) cell7_929
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 929) + ((0 : Nat) : F) = ((1707695283 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 929 column8 1707695283 (by rfl) cell8_929
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple934_1 : Fin 16 → F := fun i => (([509159737,353003348,1648704770,1824349249,1997019218,2123110806,2018293626,829727207,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint934_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 934)) = tuple934_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((509159737 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 934 column0 509159737 (by rfl) cell0_934
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((353003348 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 934 column1 353003348 (by rfl) cell1_934
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1648704770 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 934 column2 1648704770 (by rfl) cell2_934
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1824349249 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 934 column3 1824349249 (by rfl) cell3_934
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((1997019218 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 934 column4 1997019218 (by rfl) cell4_934
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2123110806 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 934 column5 2123110806 (by rfl) cell5_934
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((2018293626 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 934 column6 2018293626 (by rfl) cell6_934
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 934) + ((0 : Nat) : F) = ((829727207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 934 column7 829727207 (by rfl) cell7_934
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple938_13 : Fin 16 → F := fun i => (([1442759752,1540325866,188964047,101815282,1883549730,1774537487,1306717763,561084592,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint938_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 938)) = tuple938_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1442759752 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 938 column8 1442759752 (by rfl) cell8_938
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1540325866 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 938 column9 1540325866 (by rfl) cell9_938
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((188964047 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 938 column10 188964047 (by rfl) cell10_938
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((101815282 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 938 column11 101815282 (by rfl) cell11_938
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1883549730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 938 column12 1883549730 (by rfl) cell12_938
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1774537487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 938 column13 1774537487 (by rfl) cell13_938
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((1306717763 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 938 column14 1306717763 (by rfl) cell14_938
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 938) + ((0 : Nat) : F) = ((561084592 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 938 column15 561084592 (by rfl) cell15_938
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple945_12 : Fin 16 → F := fun i => (([1495251117,1088250491,79909733,1081248760,1641162178,365806400,1142276319,1516585873,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint945_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 945)) = tuple945_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1495251117 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 945 column1 1495251117 (by rfl) cell1_945
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1088250491 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 945 column2 1088250491 (by rfl) cell2_945
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((79909733 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 945 column3 79909733 (by rfl) cell3_945
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1081248760 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 945 column4 1081248760 (by rfl) cell4_945
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1641162178 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 945 column5 1641162178 (by rfl) cell5_945
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((365806400 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 945 column6 365806400 (by rfl) cell6_945
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1142276319 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 945 column7 1142276319 (by rfl) cell7_945
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 945) + ((0 : Nat) : F) = ((1516585873 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 945 column8 1516585873 (by rfl) cell8_945
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple950_1 : Fin 16 → F := fun i => (([1170651893,1869721749,805725588,1790244005,120025483,280029817,1402967647,1991355600,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint950_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 950)) = tuple950_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1170651893 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 950 column0 1170651893 (by rfl) cell0_950
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1869721749 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 950 column1 1869721749 (by rfl) cell1_950
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((805725588 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 950 column2 805725588 (by rfl) cell2_950
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1790244005 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 950 column3 1790244005 (by rfl) cell3_950
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((120025483 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 950 column4 120025483 (by rfl) cell4_950
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((280029817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 950 column5 280029817 (by rfl) cell5_950
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1402967647 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 950 column6 1402967647 (by rfl) cell6_950
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 950) + ((0 : Nat) : F) = ((1991355600 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 950 column7 1991355600 (by rfl) cell7_950
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple954_13 : Fin 16 → F := fun i => (([1972918328,1234090299,977162835,1704494754,1617603773,1819200880,906453206,1653526885,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint954_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 954)) = tuple954_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1972918328 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 954 column8 1972918328 (by rfl) cell8_954
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1234090299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 954 column9 1234090299 (by rfl) cell9_954
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((977162835 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 954 column10 977162835 (by rfl) cell10_954
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1704494754 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 954 column11 1704494754 (by rfl) cell11_954
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1617603773 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 954 column12 1617603773 (by rfl) cell12_954
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1819200880 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 954 column13 1819200880 (by rfl) cell13_954
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((906453206 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 954 column14 906453206 (by rfl) cell14_954
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 954) + ((0 : Nat) : F) = ((1653526885 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 954 column15 1653526885 (by rfl) cell15_954
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple961_12 : Fin 16 → F := fun i => (([605059433,1757498029,473613889,8930865,759060886,485967609,736749428,589346684,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint961_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 961)) = tuple961_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((605059433 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 961 column1 605059433 (by rfl) cell1_961
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((1757498029 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 961 column2 1757498029 (by rfl) cell2_961
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((473613889 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 961 column3 473613889 (by rfl) cell3_961
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((8930865 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 961 column4 8930865 (by rfl) cell4_961
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((759060886 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 961 column5 759060886 (by rfl) cell5_961
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((485967609 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 961 column6 485967609 (by rfl) cell6_961
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((736749428 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 961 column7 736749428 (by rfl) cell7_961
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 961) + ((0 : Nat) : F) = ((589346684 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 961 column8 589346684 (by rfl) cell8_961
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple966_1 : Fin 16 → F := fun i => (([2119287960,1198157487,1485793523,303191794,885606814,490621725,1004442295,707972010,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint966_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 966)) = tuple966_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((2119287960 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 966 column0 2119287960 (by rfl) cell0_966
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1198157487 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 966 column1 1198157487 (by rfl) cell1_966
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1485793523 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 966 column2 1485793523 (by rfl) cell2_966
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((303191794 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 966 column3 303191794 (by rfl) cell3_966
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((885606814 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 966 column4 885606814 (by rfl) cell4_966
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((490621725 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 966 column5 490621725 (by rfl) cell5_966
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((1004442295 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 966 column6 1004442295 (by rfl) cell6_966
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 966) + ((0 : Nat) : F) = ((707972010 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 966 column7 707972010 (by rfl) cell7_966
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple970_13 : Fin 16 → F := fun i => (([260546973,1375125357,1584234519,1097072342,1685367984,1070989054,2113798037,958210542,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint970_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 970)) = tuple970_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((260546973 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 970 column8 260546973 (by rfl) cell8_970
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1375125357 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 970 column9 1375125357 (by rfl) cell9_970
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1584234519 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 970 column10 1584234519 (by rfl) cell10_970
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1097072342 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 970 column11 1097072342 (by rfl) cell11_970
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1685367984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 970 column12 1685367984 (by rfl) cell12_970
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((1070989054 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 970 column13 1070989054 (by rfl) cell13_970
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((2113798037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 970 column14 2113798037 (by rfl) cell14_970
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 970) + ((0 : Nat) : F) = ((958210542 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 970 column15 958210542 (by rfl) cell15_970
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple977_12 : Fin 16 → F := fun i => (([1632599050,814009507,386719984,1702395985,778869042,1923495975,701633443,1468231817,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint977_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 977)) = tuple977_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((1632599050 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 977 column1 1632599050 (by rfl) cell1_977
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((814009507 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 977 column2 814009507 (by rfl) cell2_977
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((386719984 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 977 column3 386719984 (by rfl) cell3_977
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((1702395985 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 977 column4 1702395985 (by rfl) cell4_977
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((778869042 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 977 column5 778869042 (by rfl) cell5_977
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((1923495975 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 977 column6 1923495975 (by rfl) cell6_977
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((701633443 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 977 column7 701633443 (by rfl) cell7_977
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 977) + ((0 : Nat) : F) = ((1468231817 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 977 column8 1468231817 (by rfl) cell8_977
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple982_1 : Fin 16 → F := fun i => (([1355121207,1257711766,1757444657,50398934,183997355,1529552261,1707599884,969285976,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint982_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 982)) = tuple982_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1355121207 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 982 column0 1355121207 (by rfl) cell0_982
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1257711766 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 982 column1 1257711766 (by rfl) cell1_982
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1757444657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 982 column2 1757444657 (by rfl) cell2_982
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((50398934 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 982 column3 50398934 (by rfl) cell3_982
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((183997355 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 982 column4 183997355 (by rfl) cell4_982
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1529552261 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 982 column5 1529552261 (by rfl) cell5_982
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((1707599884 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 982 column6 1707599884 (by rfl) cell6_982
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 982) + ((0 : Nat) : F) = ((969285976 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 982 column7 969285976 (by rfl) cell7_982
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple986_13 : Fin 16 → F := fun i => (([1321679286,782621548,1415820264,74436574,776350425,323154748,429051705,1299980413,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint986_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 986)) = tuple986_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1321679286 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 986 column8 1321679286 (by rfl) cell8_986
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((782621548 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 986 column9 782621548 (by rfl) cell9_986
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1415820264 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 986 column10 1415820264 (by rfl) cell10_986
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((74436574 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 986 column11 74436574 (by rfl) cell11_986
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((776350425 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 986 column12 776350425 (by rfl) cell12_986
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((323154748 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 986 column13 323154748 (by rfl) cell13_986
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((429051705 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 986 column14 429051705 (by rfl) cell14_986
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 986) + ((0 : Nat) : F) = ((1299980413 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 986 column15 1299980413 (by rfl) cell15_986
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple993_12 : Fin 16 → F := fun i => (([1530263730,1404482037,1357464360,652553144,970321978,1354118482,2001292083,1167115474,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint993_12 :
    R0P.copyPatternTuple (R0P.copyPatterns 12)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 993)) = tuple993_12 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1530263730 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 993 column1 1530263730 (by rfl) cell1_993
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1404482037 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 993 column2 1404482037 (by rfl) cell2_993
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1357464360 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 993 column3 1357464360 (by rfl) cell3_993
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((652553144 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 993 column4 652553144 (by rfl) cell4_993
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((970321978 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 993 column5 970321978 (by rfl) cell5_993
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1354118482 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 993 column6 1354118482 (by rfl) cell6_993
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((2001292083 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 993 column7 2001292083 (by rfl) cell7_993
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 993) + ((0 : Nat) : F) = ((1167115474 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 993 column8 1167115474 (by rfl) cell8_993
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple998_1 : Fin 16 → F := fun i => (([978224299,634958587,1360872818,1250496332,1477585937,903977067,3697979,1054902921,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint998_1 :
    R0P.copyPatternTuple (R0P.copyPatterns 1)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 998)) = tuple998_1 := by
  funext i
  fin_cases i
  · change pre ⟨0,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((978224299 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 0 998 column0 978224299 (by rfl) cell0_998
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((634958587 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 998 column1 634958587 (by rfl) cell1_998
  · change pre ⟨2,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1360872818 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 2 998 column2 1360872818 (by rfl) cell2_998
  · change pre ⟨3,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1250496332 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 3 998 column3 1250496332 (by rfl) cell3_998
  · change pre ⟨4,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1477585937 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 4 998 column4 1477585937 (by rfl) cell4_998
  · change pre ⟨5,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((903977067 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 5 998 column5 903977067 (by rfl) cell5_998
  · change pre ⟨6,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((3697979 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 6 998 column6 3697979 (by rfl) cell6_998
  · change pre ⟨7,by omega⟩ (PTOP.TraceModelP.physicalRow 998) + ((0 : Nat) : F) = ((1054902921 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 7 998 column7 1054902921 (by rfl) cell7_998
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1002_13 : Fin 16 → F := fun i => (([1729023651,1706429577,1124032288,386680741,1361931657,410941682,1212618993,118974108,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1002_13 :
    R0P.copyPatternTuple (R0P.copyPatterns 13)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1002)) = tuple1002_13 := by
  funext i
  fin_cases i
  · change pre ⟨8,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1729023651 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 8 1002 column8 1729023651 (by rfl) cell8_1002
  · change pre ⟨9,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1706429577 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 9 1002 column9 1706429577 (by rfl) cell9_1002
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1124032288 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1002 column10 1124032288 (by rfl) cell10_1002
  · change pre ⟨11,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((386680741 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 11 1002 column11 386680741 (by rfl) cell11_1002
  · change pre ⟨12,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1361931657 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 12 1002 column12 1361931657 (by rfl) cell12_1002
  · change pre ⟨13,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((410941682 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 13 1002 column13 410941682 (by rfl) cell13_1002
  · change pre ⟨14,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((1212618993 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 14 1002 column14 1212618993 (by rfl) cell14_1002
  · change pre ⟨15,by omega⟩ (PTOP.TraceModelP.physicalRow 1002) + ((0 : Nat) : F) = ((118974108 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 15 1002 column15 118974108 (by rfl) cell15_1002
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1008_7 : Fin 16 → F := fun i => (([100000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1008_7 :
    R0P.copyPatternTuple (R0P.copyPatterns 7)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1008)) = tuple1008_7 := by
  funext i
  fin_cases i
  · change pre ⟨10,by omega⟩ (PTOP.TraceModelP.physicalRow 1008) + ((0 : Nat) : F) = ((100000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 10 1008 column10 100000 (by rfl) cell10_1008
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm

def tuple1014_8 : Fin 16 → F := fun i => (([50000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD i.val 0 : F)
theorem endpoint1014_8 :
    R0P.copyPatternTuple (R0P.copyPatterns 8)
      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow 1014)) = tuple1014_8 := by
  funext i
  fin_cases i
  · change pre ⟨1,by omega⟩ (PTOP.TraceModelP.physicalRow 1014) + ((0 : Nat) : F) = ((50000 : Nat) : F)
    rw [Nat.cast_zero, add_zero]
    exact pre_read 1 1014 column1 50000 (by rfl) cell1_1014
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
    exact (Nat.cast_zero).symm
  · change (0 : F) = ((0 : Nat) : F)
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
