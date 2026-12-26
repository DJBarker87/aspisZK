import DomainJobs
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

theorem offset (i : Usize) :
    Usize.wrapping_mul (Interval.baseIndex i) 4#usize = Usize.wrapping_mul i 1024#usize := by
  have sh : 8 % UScalarTy.Usize.numBits = 8 := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have b : (Interval.baseIndex i).val = i.val * 256 % 2^UScalarTy.Usize.numBits := by
    have eight : (UScalar.cast .U32 SUBTREE_BITS).val = 8 := by simp [SUBTREE_BITS]
    change (i.bv <<< ((UScalar.cast .U32 SUBTREE_BITS).val % UScalarTy.Usize.numBits)).toNat = _
    rw [eight]
    rw [BitVec.toNat_shiftLeft,sh,Nat.shiftLeft_eq]
    rfl
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_mul_val_eq,Usize.wrapping_mul_val_eq,b,UScalar.size]
  change ((i.val * 256 % 2^UScalarTy.Usize.numBits) * 4) % 2^UScalarTy.Usize.numBits =
    (i.val * 1024) % 2^UScalarTy.Usize.numBits
  rw [Nat.mod_mul_mod,Nat.mul_assoc]

#print axioms offset
end V2.ClientProof.Domain
