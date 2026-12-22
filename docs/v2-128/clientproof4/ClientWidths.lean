import ClientProgress
import ClientConstructor
import ClientPacked
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem fibres : aspis_core.r0.FIBRE_COUNT = Result.ok 2097152#usize := by
  unfold aspis_core.r0.FIBRE_COUNT
  have hlt : (21#i32).toNat < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hlt_pow : 2097152 < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [UScalarTy.numBits, h]; decide
    | inr h => rw [UScalarTy.numBits, h]; decide
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarIScalarResult UScalar.shiftLeft_IScalar UScalar.shiftLeft
  simp only [show (21#i32).val ≥ 0 by decide, ↓reduceIte, hlt, Result.ok.injEq]
  apply UScalar.val_eq_imp
  change ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = (2097152#usize).val
  have hsh : ((1#usize).bv.shiftLeft (21#i32).toNat).toNat = ((1#usize).bv.toNat <<< (21#i32).toNat) % 2 ^ UScalarTy.Usize.numBits :=
    BitVec.toNat_shiftLeft
  rw [hsh, Nat.shiftLeft_eq]
  have h1 : (1#usize).bv.toNat = 1 := rfl
  have h21 : (2097152#usize).val = 2097152 := rfl
  have h21i : (21#i32).toNat = 21 := by decide
  rw [h1, h21i, one_mul, h21, Nat.mod_eq_of_lt hlt_pow]
theorem top_leaves_eq : f5w24_prover.TOP_LEAVES = Result.ok 8192#usize := by
  unfold f5w24_prover.TOP_LEAVES f5w24_prover.SUBTREE_BITS
  rw [lift, bind_ok, fibres, bind_ok]
  have hcast : UScalar.cast .U32 8#usize = 8#u32 := by
    apply UScalar.val_eq_imp
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change 8 < 2 ^ 32; decide)]; rfl
  rw [hcast]
  change UScalar.shiftRight_UScalar 2097152#usize 8#u32 = Result.ok 8192#usize
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  have hlt : (8#u32).val < UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  simp only [hlt, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((2097152#usize).bv >>> (8 : ℕ)).toNat = 8192
  rw [BitVec.toNat_ushiftRight]
  change 2097152 >>> 8 = 8192; decide
theorem subtreeSize : SUBTREE_LEAVES = .ok 256#usize := by
    unfold SUBTREE_LEAVES SUBTREE_BITS
    simp only [lift,bind_ok]
    have hcast : (UScalar.cast .U32 8#usize).val = 8 := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by decide)]; rfl
    change UScalar.shiftLeft 1#usize (UScalar.cast .U32 8#usize) = .ok 256#usize
    unfold UScalar.shiftLeft
    have lt : (UScalar.cast .U32 8#usize).val < UScalarTy.Usize.numBits := by
      rw [hcast]; cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
    simp only [lt,↓reduceIte,Result.ok.injEq]
    apply UScalar.val_eq_imp
    change ((1#usize).bv <<< (UScalar.cast .U32 8#usize).val).toNat = 256
    rw [hcast,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    change 256 < 2 ^ System.Platform.numBits
    cases System.Platform.numBits_eq <;> simp_all

theorem blocks : NUM_BLOCKS_24 = .ok 2048#usize := by
  obtain ⟨z,hz,v⟩ := UScalar.div_spec 2097152#usize (y := 1024#usize) (by decide)
  simp only [NUM_BLOCKS_24,fibres,bind_ok,STREAM_BLOCK,hz]
  exact congrArg Result.ok (UScalar.val_eq_imp _ _ v)

theorem groups : 1024#usize / 256#usize = Result.ok 4#usize := by
  obtain ⟨z,hz,v⟩ := UScalar.div_spec 1024#usize (y := 256#usize) (by decide)
  exact hz.trans (congrArg Result.ok (UScalar.val_eq_imp _ _ v))

theorem madeRoots (n : Usize) (v : Roots)
    (h : alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
      (Array.repeat 32#usize 0#u8) n = .ok v) : v.slice.val.length = n.val := by
  unfold alloc.vec.from_elem at h
  obtain ⟨l,_,h⟩ := returned h
  cases Result.ok_injective h
  simp only [alloc.vec.Vec.from,Slice.from_val]
  exact l.property.trans (List.length_replicate ..)

theorem widths (w : WorkerScratch24) (h : WorkerScratch24.new = .ok (.Ok w)) :
    w.block_leaves.slice.val.length = 1024 ∧ w.sub_buf.slice.val.length = 256 := by
  unfold WorkerScratch24.new at h
  obtain ⟨s,_,h⟩ := returned h
  cases s with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨d,_,h⟩ := returned h
    cases d with
    | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok d =>
      simp only [bind_ok,lift] at h
      rw [subtreeSize] at h
      simp only [bind_ok] at h
      iterate 12
        obtain ⟨_,_,h⟩ := returned h
      obtain ⟨a,ha,h⟩ := returned h
      obtain ⟨b,hb,h⟩ := returned h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
      unfold STREAM_BLOCK at ha
      exact ⟨madeRoots _ _ ha,madeRoots _ _ hb⟩

#print axioms widths
end V2.ClientProof.Interval
