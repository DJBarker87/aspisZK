import I3MaskControl
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result
set_option backward.isDefEq.respectTransparency false

def successfulValue {T : Type} [Inhabited T] (r : Result T) : T := by
  classical
  exact if h : ∃ value, r=ok value then Classical.choose h else default

theorem successfulValue_eq {T : Type} [Inhabited T] (r : Result T) (value : T) (h : r=ok value) :
    successfulValue r=value := by
  have hex : ∃ value, r=ok value := ⟨value,h⟩
  rw [successfulValue,dif_pos hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans h)

#print axioms successfulValue_eq
end I3
