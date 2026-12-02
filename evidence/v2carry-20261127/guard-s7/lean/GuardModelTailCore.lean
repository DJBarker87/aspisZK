import GuardSufficiencyNativePQColumn

/-! Symbolic four-channel layout identities. Each coefficient carrier stays
abstract; no 1024-column sum or concrete field elimination is normalized. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyNativePQColumn
attribute [local instance] Classical.propDecidable Classical.decEq
variable {E : Type*} [Field E]

theorem perm_order (t : Fin 4) :
    (![0,3,2,1] : Fin 4 → Nat) t = perm t := by
  fin_cases t <;> rfl

theorem dual_entry {n : Nat} (a : E) (w : Vec E (4*n)) (d : Fin n) :
    dual a w d = ∑ t : Fin 4, w (wire d t) * a^(perm t) / 4 := by
  unfold dual
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [div_eq_mul_inv]
  ring

theorem columnRound_entry {n : Nat} (w : Vec E (4*n))
    (d : Fin n) (a : Fin 4) (k : Fin 7) :
    columnRound w d a k =
      ∑ t : Fin 4, if k.val = a.val + perm t then w (wire d t) / 4 else 0 := by
  unfold columnRound
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : a.val + perm t = k.val
  · simp only [if_pos h,if_pos h.symm,div_eq_mul_inv]
    ring
  · simp [h,Ne.symm h]

theorem flat_wire {n : Nat} (j : Fin (4*(4*n))) :
    wire (wire (⟨j.val/16,by omega⟩ : Fin n) ⟨j.val/4%4,by omega⟩)
      ⟨j.val%4,by omega⟩ = j := by
  apply Fin.ext
  dsimp [wire]
  omega

theorem smallest_dual_entry (a : ZMod 3) (w : Vec (ZMod 3) 4) :
    dual (n:=1) a w 0 = ∑ t : Fin 4, w (wire (0 : Fin 1) t) * a^(perm t) / 4 :=
  dual_entry (n:=1) a w 0

#print axioms dual_entry
#print axioms columnRound_entry
#print axioms flat_wire
#print axioms smallest_dual_entry
end PTOP.GuardModel
