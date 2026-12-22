import ClientActive
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.sha256_fast
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

def sameRoots (x y : Roots × Output) :=
  x.1.slice.val.length = y.1.slice.val.length ∧ x.2 = y.2

theorem subtreeReset (i : Usize) (leaves : Roots) (units : Usize) (x y : Roots × Output)
    (r : sameRoots x y) :
    Sim sameRoots (innerRun i leaves 0#usize units x) (innerRun i leaves 0#usize units y) := by
  apply simulation (innerIter ..) _ _ _ _ (Nat.zero_le _) _ _ r
  rintro j ⟨a,o⟩ ⟨b,o'⟩ ⟨len,e⟩
  change o = o' at e
  subst o'
  have size : a.slice.len = b.slice.len := UScalar.val_eq_imp _ _ len
  simp only [innerStep,lift,bind_ok,uncurry,alloc.vec.Vec.deref_mut,core.slice.Slice.copy_from_slice,size]
  exact fun z hz => ⟨z,hz,rfl,rfl⟩

def resetBlock (x y : Block) :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧
  x.2.2.2.1 = y.2.2.2.1 ∧ x.2.2.2.2.1.slice.val.length = y.2.2.2.2.1.slice.val.length ∧
  sameRoots x.2.2.2.2.2 y.2.2.2.2.2

#print axioms subtreeReset
end V2.ClientProof.Interval
