import AspisX1.Funs
import AspisOneTxSummedLayout

namespace AspisRefine.Parser
open Aeneas Aeneas.Std

/-- Preserve the natural value of an emitted byte in the model byte carrier. -/
def modelByte (b : U8) : Fin 256 :=
  ⟨b.val, by have hb := U8.le_max b; change b.val ≤ 255 at hb; omega⟩

def modelBytes (s : Slice U8) : AspisV8R19.DuplexFrames.Bytes :=
  s.val.map modelByte

theorem modelByte_injective : Function.Injective modelByte := by
  intro x y h
  apply UScalar.val_eq_imp
  exact congrArg Fin.val h

@[simp] theorem modelBytes_length (s : Slice U8) :
    (modelBytes s).length = s.length := by simp [modelBytes]

/-- Mapping bytes preserves and reflects equality of any two byte lists. -/
theorem map_modelByte_eq (a b : List U8) :
    a.map modelByte = b.map modelByte ↔ a = b := by
  constructor
  · intro h
    induction a generalizing b with
    | nil => cases b <;> simp_all
    | cons x xs ih =>
      cases b with
      | nil => simp_all
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact congrArg₂ List.cons (modelByte_injective h.1) (ih _ h.2)
  · exact congrArg _

#print axioms modelByte_injective
#print axioms modelBytes_length
#print axioms map_modelByte_eq
end AspisRefine.Parser
