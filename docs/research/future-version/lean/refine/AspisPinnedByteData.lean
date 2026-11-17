import R1PublicInitFrame
import AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def octets (ns : List Nat) : Bytes := ns.map (fun n => ⟨n % 256, Nat.mod_lt _ (by omega)⟩)
def byteState (bs : Bytes) : State := fun i => bs[i.val]?.getD 0
theorem octets_length (ns : List Nat) : (octets ns).length = ns.length := List.length_map _
theorem byteState_bytes (bs : Bytes) (h : bs.length = 32) : bytes (byteState bs) = bs := by
  apply List.ext_getElem
  · simpa only [bytes, List.length_ofFn] using h.symm
  · intro i hi hj
    simp only [bytes, List.getElem_ofFn, byteState]
    exact List.getElem?_eq_getElem hj ▸ rfl
#print axioms byteState_bytes
end AspisRefine.Pinned
