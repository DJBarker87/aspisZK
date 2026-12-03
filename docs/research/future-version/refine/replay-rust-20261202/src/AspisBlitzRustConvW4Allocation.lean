import AspisFirstCoefficients
import AspisFinalRange

set_option autoImplicit false
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine

/-- Explicit ABI payload types used by reservations in the verifier. This is
not an allocator guarantee. Sizes exclude allocator headers and alignment loss. -/
inductive ReservationElement where
  | byte | u64 | qm31 | qm31x4 | qm31x6 | qm31x29

def ReservationElement.carrier : ReservationElement → Type
  | .byte => U8
  | .u64 => U64
  | .qm31 => aspis_core.field.QM31
  | .qm31x4 => Array aspis_core.field.QM31 4#usize
  | .qm31x6 => Array aspis_core.field.QM31 6#usize
  | .qm31x29 => Array aspis_core.field.QM31 29#usize

def ReservationElement.bytes : ReservationElement → Nat
  | .byte => 1
  | .u64 => 8
  | .qm31 => 16
  | .qm31x4 => 64
  | .qm31x6 => 96
  | .qm31x29 => 464

/-- PROPOSED system-description row, to be adopted or refused by its owner.
The inherited row only preserves contents. This row additionally requires
termination and success for these typed requests up to N payload bytes.
Preservation is obtained separately from the inherited contract. -/
def TryReserveExactSucceedsUpTo (N : Nat) : Prop :=
  ∀ (e : ReservationElement) (v : alloc.vec.Vec e.carrier) (n : Usize),
    n.val * e.bytes ≤ N → ∃ out,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n = .ok (.Ok (),out)

theorem filled_success (N : Nat) (success : TryReserveExactSucceedsUpTo N)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (e : ReservationElement) (inst : core.marker.Copy e.carrier)
    (n : Usize) (value : e.carrier)
    (clone : inst.cloneInst.clone value = .ok value) (bound : n.val * e.bytes ≤ N) :
    ∃ out, aspis_core.r0.heap.filled inst n value = .ok (.Ok out) ∧
      out.val.length = n.val := by
  obtain ⟨v,hv⟩ := success e (alloc.vec.Vec.new _) n bound
  have ev := reserve alloc.alloc.Global (alloc.vec.Vec.new _) n (.Ok ()) v hv
  subst v
  obtain ⟨out,ho,lo⟩ := Final.result_of_spec _ _
    (alloc.vec.Vec.resize_spec inst.cloneInst (alloc.vec.Vec.new e.carrier) n value clone)
  refine ⟨out,?_,?_⟩
  · unfold aspis_core.r0.heap.filled
    simp! only [hv,bind_tc_eq,bind_ok,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,ho]
  · rw [lo,List.resize_length]

#check filled_success
#print axioms filled_success
end AspisBlitzRustConvW4
