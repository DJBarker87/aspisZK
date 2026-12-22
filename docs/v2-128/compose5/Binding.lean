import compose5.Return
import compose5.Trial
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

open V2.Refine.Iff.Fixture V2.Funds2.RuntimeRows24 V2.Funds10
open AspisV2.aspis_r1_cost_probe

def domain := Array.make 32#usize [85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8,85#u8]
def req : PairForestTerminalRequest24 :=
  ⟨profile,release,program,3#u8,1#u64,fixturePub.payment⟩

theorem commonBinding (e : JointExternalAgreement24) (p r k d : B32)
    (i : U8) (c l : U64) (pay : Array U8 316#usize) :
    AspisV2Pool.pair_forest_w24.binding_24 p r k d i c l pay.to_slice =
      binding_24 p r k d i c l pay := by
  unfold AspisV2Pool.pair_forest_w24.binding_24 binding_24 sol_hash
  simp only [lift,bind_ok,e.hashv_eq,e.hash_to_bytes_eq]

def digestRow := AspisV2Pool.pair_forest_w24.binding_24 profile release program domain
    3#u8 1#u64 1#u64 payBytes.to_slice = .ok binding

theorem encoded (e : JointExternalAgreement24) (sha : digestRow) :
    encode_result_w24 req 1#u64 payBytes candidate.to_slice = .ok (.Ok responseVec) :=
  encode req domain rfl ((commonBinding e _ _ _ _ _ _ _ _).symm.trans sha)

theorem checkpoints : verifier.checkpoint_size .S2 = .ok 1768#usize := by
  have f : transport.Variant.folds .S2 = .ok 2#usize := by
    unfold transport.Variant.folds transport.Variant.Insts.CoreCmpPartialEqVariant.eq
    simp only [bind_ok]
    have ne : transport.Variant.S2.read_discriminant ≠ transport.Variant.S1.read_discriminant := by
      change 1#isize ≠ 0#isize
      intro h
      have bad := congrArg IScalar.val h
      simp at bad
    simp only [ne,decide_false,Bool.false_eq_true,↓reduceIte]
  have fixed : verifier.CHECKPOINT_FIXED = .ok 744#usize := by
    simp only [verifier.CHECKPOINT_FIXED, bind_ok,
      V2.Refine.usize_mul_result 32#usize 3#usize 96#usize rfl,
      V2.Refine.usize_add_result 16#usize 96#usize 112#usize rfl,
      V2.Refine.usize_add_result 112#usize 64#usize 176#usize rfl,
      V2.Refine.usize_mul_result 32#usize 4#usize 128#usize rfl,
      V2.Refine.usize_add_result 176#usize 128#usize 304#usize rfl,
      V2.Refine.usize_add_result 304#usize 16#usize 320#usize rfl,
      V2.Refine.usize_add_result 320#usize 88#usize 408#usize rfl,
      V2.Refine.usize_add_result 408#usize 160#usize 568#usize rfl,
      V2.Refine.usize_add_result 568#usize 64#usize 632#usize rfl,
      V2.Refine.usize_mul_result 32#usize 2#usize 64#usize rfl,
      V2.Refine.usize_add_result 632#usize 64#usize 696#usize rfl,
      V2.Refine.usize_add_result 696#usize 16#usize 712#usize rfl,
      V2.Refine.usize_add_result 712#usize 32#usize 744#usize rfl]
  have mul (x y z : Usize) (h : x.val * y.val = z.val) : Usize.wrapping_mul x y = z := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_mul_val_eq,h,Nat.mod_eq_of_lt (UScalar.hSize _)]
  have cast : UScalar.cast .U32 4#usize = 4#u32 := by
    apply UScalar.val_eq_imp
    simp
  have shr : Usize.wrapping_shr 1024#usize 4#u32 = 64#usize := by
    apply UScalar.val_eq_imp
    change ((1024#usize).bv >>> (4 % UScalarTy.Usize.numBits : Nat)).toNat = 64
    rw [BitVec.toNat_ushiftRight, UScalar.bv_toNat, UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> simp [*])]
    rfl
  simp only [verifier.checkpoint_size,transport.Variant.final_len,f,fixed,bind_ok,lift,
    mul 2#usize 2#usize 4#usize rfl,cast,shr,mul 16#usize 64#usize 1024#usize rfl]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)

#print axioms checkpoints
#print axioms encoded
end V2.Compose.Step3.Capture
