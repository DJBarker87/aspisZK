import ModelJoin39a
import I3MLEBoolean
noncomputable section
open scoped BigOperators
namespace I3
open PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def rowBits42 (r : Fin 1024) : Fin 10 → Bool := fun i => decide (r.val/2^(9-i.val)%2 ≠ 0)

theorem rowBits42_injective : Function.Injective rowBits42 := by
  intro a b h
  apply Fin.ext
  apply row_bits_unique a.val b.val a.isLt b.isLt
  intro i
  have hi := congrFun h i
  by_cases ha : a.val/2^(9-i.val)%2=0 <;> by_cases hb : b.val/2^(9-i.val)%2=0 <;>
    simp [rowBits42, ha, hb] at hi <;> omega

def rowEquiv42 : Fin 1024 ≃ (Fin 10 → Bool) :=
  Equiv.ofBijective rowBits42 ((Fintype.bijective_iff_injective_and_card _).2 ⟨rowBits42_injective,by simp⟩)

#print axioms rowBits42_injective
#print axioms rowEquiv42
end I3
