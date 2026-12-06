import AspisSemBCopyCoordinates
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBTagOffset : Fin 31 → Nat := ![0,2,3,10,11,18,25,79,84,90,96,102,108,129,130,136,189,195,196,197,203,204,205,212,213,261,267,268,269,270,272]
def semBTagCoordinate (i : Fin 272) : Fin 30 :=
  if h : i.val<136 then
    (![0,0,1,2,2,2,2,2,2,2,3,4,4,4,4,4,4,4,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,8,8,8,8,8,8,9,9,9,9,9,9,10,10,10,10,10,10,11,11,11,11,11,11,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,13,14,14,14,14,14,14] : Fin 136 → Fin 30) ⟨i.val,h⟩
  else
    (![15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,16,16,16,16,16,16,17,18,19,19,19,19,19,19,20,21,22,22,22,22,22,22,22,23,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,25,25,25,25,25,25,26,27,28,29,29] : Fin 136 → Fin 30) ⟨i.val-136,by have := i.isLt; omega⟩
def semBTagLink (i : Fin 272) : Fin 136 :=
  if h : i.val<136 then
    (![14,18,19,15,65,77,89,101,113,125,16,17,68,80,92,104,116,128,23,71,83,95,107,119,131,0,1,2,3,4,5,6,7,20,21,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,67,70,73,76,79,82,85,88,91,94,97,100,103,106,109,112,115,118,121,124,127,130,133,8,9,10,12,13,74,86,98,110,122,134,66,78,90,102,114,126,69,81,93,105,117,129,72,84,96,108,120,132,22,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,11,75,87,99,111,123,135] : Fin 136 → Fin 136) ⟨i.val,h⟩
  else
    (![0,1,2,3,4,5,6,11,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,66,69,72,75,78,81,84,87,90,93,96,99,102,105,108,111,114,117,120,123,126,129,132,135,64,76,88,100,112,124,12,13,67,79,91,103,115,127,14,16,18,70,82,94,106,118,130,20,7,8,9,21,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,65,68,71,74,77,80,83,86,89,92,95,98,101,104,107,110,113,116,119,122,125,128,131,134,73,85,97,109,121,133,15,17,19,10,22] : Fin 136 → Fin 136) ⟨i.val-136,by have := i.isLt; omega⟩
def semBTagSide (i : Fin 272) : Bool :=
  if h : i.val<136 then
    (![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] : Fin 136 → Bool) ⟨i.val,h⟩
  else
    (![true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true] : Fin 136 → Bool) ⟨i.val-136,by have := i.isLt; omega⟩
def semBTagHigh (i : Fin 272) : Fin 64 :=
  if h : i.val<136 then
    (![63,4,57,63,57,58,59,60,61,62,63,63,57,58,59,60,61,62,63,57,58,59,60,61,62,1,2,25,27,28,30,31,0,32,29,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,54,55,0,2,3,28,31,57,58,59,60,61,62,57,58,59,60,61,62,57,58,59,60,61,62,57,58,59,60,61,62,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,2,57,58,59,60,61,62] : Fin 136 → Fin 64) ⟨i.val,h⟩
  else
    (![2,3,26,28,29,31,32,63,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,54,55,56,57,58,59,60,61,62,63,63,57,58,59,60,61,62,63,63,63,57,58,59,60,61,62,63,1,25,26,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,54,55,56,57,58,59,60,61,62,63,63,63,26,33] : Fin 136 → Fin 64) ⟨i.val-136,by have := i.isLt; omega⟩
def semBTagPosition (i : Fin 136) (side : Bool) : Fin 272 :=
  if side then ![136,137,138,139,140,141,142,213,214,215,270,143,195,196,203,267,204,268,205,269,212,216,271,144,217,145,218,146,219,147,220,148,221,149,222,150,223,151,224,152,225,153,226,154,227,155,228,156,229,157,230,158,231,159,232,160,233,161,234,162,235,163,236,164,189,237,165,197,238,166,206,239,167,261,240,168,190,241,169,198,242,170,207,243,171,262,244,172,191,245,173,199,246,174,208,247,175,263,248,176,192,249,177,200,250,178,209,251,179,264,252,180,193,253,181,201,254,182,210,255,183,265,256,184,194,257,185,202,258,186,211,259,187,266,260,188] i else ![25,26,27,28,29,30,31,32,79,80,81,129,82,83,0,3,10,11,1,2,33,34,108,18,35,109,36,110,37,111,38,112,39,113,40,114,41,115,42,116,43,117,44,118,45,119,46,120,47,121,48,122,49,123,50,124,51,125,52,126,53,127,54,128,55,4,90,56,12,96,57,19,102,58,84,130,59,5,91,60,13,97,61,20,103,62,85,131,63,6,92,64,14,98,65,21,104,66,86,132,67,7,93,68,15,99,69,22,105,70,87,133,71,8,94,72,16,100,73,23,106,74,88,134,75,9,95,76,17,101,77,24,107,78,89,135] i

end AspisRefine.Semantic
