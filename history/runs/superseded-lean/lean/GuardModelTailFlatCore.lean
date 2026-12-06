import GuardModelTailCore
import GuardSufficiencyPQCoefficientMap

/-! Flat coefficient-index projection of the existing specified column.
The complete two-fold block has sixteen coefficients, kept symbolic. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyNativePQColumn
open PTOP.GuardSufficiencyPQCoefficientMap
variable {E : Type*} [Field E]

theorem flatColumn_tail {n nq : Nat} (a0 a1 : E) (w : Vec E (4*(4*n)))
    (raw : Fin 7 → Vec E (4*(4*n))) (cx lx : Fin nq → E)
    (j : Fin (4*(4*n))) (k : Fin 21) :
    (flatColumn (n:=n) a0 a1 w raw cx lx j).2 k =
      if h : k.val < 7 then raw ⟨k.val,h⟩ j
      else if h : k.val < 14 then
        columnRound w ⟨j.val/4,by omega⟩ ⟨j.val%4,by omega⟩ ⟨k.val-7,by omega⟩
      else a0^(j.val%4) * columnRound (dual a0 w)
        ⟨j.val/16,by omega⟩ ⟨j.val/4%4,by omega⟩ ⟨k.val-14,by omega⟩ := by
  have hi : wire (⟨j.val/16,by omega⟩ : Fin n) ⟨j.val/4%4,by omega⟩ =
      (⟨j.val/4,by omega⟩ : Fin (4*n)) := by
    apply Fin.ext
    dsimp [wire]
    omega
  unfold flatColumn nativeColumn
  dsimp only [Prod.snd]
  rw [flat_wire (n:=n) j,hi]

theorem smallest_flat_tail (a0 a1 : ZMod 3) (w : Vec (ZMod 3) 16)
    (raw : Fin 7 → Vec (ZMod 3) 16) (j : Fin 16) (k : Fin 21) :
    (flatColumn (n:=1) a0 a1 w raw (fun i : Fin 0 => Fin.elim0 i)
      (fun i : Fin 0 => Fin.elim0 i) j).2 k =
      if h : k.val < 7 then raw ⟨k.val,h⟩ j
      else if h : k.val < 14 then
        columnRound (n:=4) w ⟨j.val/4,by omega⟩ ⟨j.val%4,by omega⟩ ⟨k.val-7,by omega⟩
      else a0^(j.val%4) * columnRound (n:=1) (dual (n:=4) a0 w)
        ⟨j.val/16,by omega⟩ ⟨j.val/4%4,by omega⟩ ⟨k.val-14,by omega⟩ :=
  flatColumn_tail (n:=1) a0 a1 w raw _ _ j k

#print axioms flatColumn_tail
#print axioms smallest_flat_tail
end PTOP.GuardModel
