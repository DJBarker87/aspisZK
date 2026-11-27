import GuardSufficiencyCoefficientSource
import GuardSufficiencyTailCoordinates

/-! Exact three-round-coordinate view of the specified 21-tail map.
All field values and coefficient carriers stay symbolic. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPQCoefficientMap
open PTOP.GuardSufficiencyPQBlock PTOP.GuardSufficiencyTailCoordinates
variable {E : Type*} [Field E]

theorem coefficient_tail_split {n nq : Nat} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E) (q : Vec E (4*(4*n))) :
    splitTail ((coefficientMap (n:=n) a0 a1 w raw cx lx q).2) =
      ((fun i => ∑ j, q j * raw i j),PTOP.ProtocolRecords.round w q,
        PTOP.ProtocolRecords.round (dual a0 w) (fold a0 q)) := by
  apply Prod.ext
  · funext i
    simp only [splitTail,coefficientMap,LinearMap.coe_mk,AddHom.coe_mk,coefficientPQ,dif_pos i.isLt]
  · apply Prod.ext
    · funext i
      have h7 : ¬7+i.val<7 := by omega
      have h14 : 7+i.val<14 := by omega
      have hs : 7+i.val-7=i.val := by omega
      simp only [splitTail,coefficientMap,LinearMap.coe_mk,AddHom.coe_mk,coefficientPQ,dif_neg h7,dif_pos h14,hs]
    · funext i
      have h7 : ¬14+i.val<7 := by omega
      have h14 : ¬14+i.val<14 := by omega
      have hs : 14+i.val-14=i.val := by omega
      simp only [splitTail,coefficientMap,LinearMap.coe_mk,AddHom.coe_mk,coefficientPQ,dif_neg h7,dif_neg h14,hs]

theorem smallest_coefficient_tail_split (a0 a1 : ZMod 3) (w q : Vec (ZMod 3) 16)
    (raw : Fin 7 → Vec (ZMod 3) 16) :
    splitTail ((coefficientMap (n:=1) a0 a1 w raw (fun i : Fin 0 => Fin.elim0 i)
      (fun i : Fin 0 => Fin.elim0 i) q).2) =
      ((fun i => ∑ j, q j * raw i j),PTOP.ProtocolRecords.round (n:=4) w q,
        PTOP.ProtocolRecords.round (n:=1) (dual (n:=4) a0 w) (fold (n:=4) a0 q)) :=
  coefficient_tail_split (n:=1) a0 a1 w raw _ _ q

#print axioms coefficient_tail_split
#print axioms smallest_coefficient_tail_split
end PTOP.GuardModel
