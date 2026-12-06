import GuardModelFamilyPackingCore

/-! The free-channel source directions pack to exactly the sparse coefficient
pairs used by familyTailFixed, before interpolation residual subtraction. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyFoldSource PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyColumnSparse
variable {E : Type*} [Field E]

theorem inner_neg {n : Nat} (v : Four (Fin n → E)) :
    innerCoefficients (-v) = -innerCoefficients v := by
  simpa only [neg_one_smul] using inner_smul (-1:E) v

theorem inner_zero {n : Nat} : innerCoefficients (0 : Four (Fin n → E)) = 0 := by
  simpa only [zero_smul] using inner_smul (0:E) (0 : Four (Fin n → E))

theorem family0_packing (a0 a1 : E) (ch : Fin 3) (d : Fin 256) :
    packing (familyDirection0 a0 a1 ch (innerUnpack (n:=64) (Pi.single d 1))) =
      Pi.single (wire d ⟨ch.val+1,by omega⟩) 1 -
        a0^(ch.val+1) • Pi.single (wire d 0) 1 := by
  classical
  have hw (e : Fin 256) (a : Fin 4) :
      packing (familyDirection0 a0 a1 ch (innerUnpack (n:=64) (Pi.single d 1))) (wire e a) =
      (Pi.single (wire d ⟨ch.val+1,by omega⟩) 1 -
        a0^(ch.val+1) • Pi.single (wire d 0) 1 : Vec E 1024) (wire e a) := by
    rw [family0_explicit]
    change GuardSufficiencyFoldSource.coefficients (n:=64) _ (wire e a) = _
    rw [original_channel (n:=64)]
    fin_cases a <;> fin_cases ch <;>
      simp [channel,inner_zero,inner_neg,inner_smul,inner_unpack,Pi.single_apply,(wire_eq_iff (n:=256)),(wire_eq_iff (n:=64)),
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  funext j
  let e : Fin 256 := ⟨j.val/4,by omega⟩
  let a : Fin 4 := ⟨j.val%4,by omega⟩
  have hj : wire e a = j := by apply Fin.ext; dsimp [wire,e,a]; omega
  rw [←hj]
  exact hw e a

theorem family1_packing (a0 a1 : E) (ch : Fin 3) (d : Fin 64) :
    packing (familyDirection1 a0 a1 ch (Pi.single d 1)) =
      Pi.single (wire (wire d ⟨ch.val+1,by omega⟩) 0) 1 -
        a1^(ch.val+1) • Pi.single (wire (wire d 0) 0) 1 := by
  classical
  have hw (e : Fin 64) (b a : Fin 4) :
      packing (familyDirection1 a0 a1 ch (Pi.single d 1)) (wire (wire e b) a) =
      (Pi.single (wire (wire d ⟨ch.val+1,by omega⟩) 0) 1 -
        a1^(ch.val+1) • Pi.single (wire (wire d 0) 0) 1 : Vec E 1024) (wire (wire e b) a) := by
    rw [family1_explicit]
    change GuardSufficiencyFoldSource.coefficients (n:=64) _ (wire (wire e b) a) = _
    rw [coefficients_wire (n:=64)]
    fin_cases a <;> fin_cases b <;> fin_cases ch <;>
      simp [channel,Pi.single_apply,(wire_eq_iff (n:=256)),(wire_eq_iff (n:=64)),Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  funext j
  let e : Fin 64 := ⟨j.val/16,by omega⟩
  let b : Fin 4 := ⟨j.val/4%4,by omega⟩
  let a : Fin 4 := ⟨j.val%4,by omega⟩
  have hj : wire (wire e b) a = j := by apply Fin.ext; dsimp [wire,e,b,a]; omega
  rw [←hj]
  exact hw e b a

#print axioms family0_packing
#print axioms family1_packing
end PTOP.GuardModel
