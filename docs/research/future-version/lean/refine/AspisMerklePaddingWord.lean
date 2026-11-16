import AspisMerklePaddingChunks

/-! A symbolic eight-byte word is zero exactly when all its bytes are zero. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

abbrev WordBytes := Array U8 8#usize

theorem word64_zero (a : WordBytes) :
    core.num.U64.from_le_bytes a = 0#u64 ↔ a.val = List.replicate 8 0#u8 := by
  constructor
  · intro zero
    have hz : (BitVec.fromLEBytes (a.val.map U8.bv)).toNat = 0 := by
      simpa only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast, show (0#u64).bv.toNat = 0 by rfl] using congrArg UScalar.val zero
    have hzVec : BitVec.fromLEBytes (a.val.map U8.bv) = 0 := by
      apply BitVec.eq_of_toNat_eq
      simpa using hz
    apply List.ext_getElem
    · simp [a.property]
    · intro i hi hj
      have ib : i < 8 := by simpa using hi
      simp only [List.getElem_replicate]
      have byteZero : a.val[i].bv = (0#u8).bv := by
        apply BitVec.eq_of_getLsbD_eq_iff.mpr
        intro j jb
        have div : (8*i+j)/8 = i := by omega
        have mod : (8*i+j)%8 = j := by omega
        have bit := congrArg (fun v => v[8*i+j]!) hzVec
        simpa [BitVec.fromLEBytes_getElem!, div, mod, getElem!_pos,
          List.length_map, hi, List.getElem?_eq_getElem hi, _root_.Byte.testBit, BitVec.getLsbD] using bit
      apply UScalar.eq_of_val_eq
      simpa using congrArg BitVec.toNat byteZero
  · intro zero
    have arrayZero : a = Array.repeat 8#usize 0#u8 := by
      apply (Array.eq_iff _ _).mpr
      simpa [Array.repeat] using zero
    rw [arrayZero]
    decide

def nonzeroChunk (source : Slice U8) : Bool :=
  decide (source.val ≠ List.replicate 8 0#u8)

theorem verdict_closure (source : Slice U8) :
    aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool.call_mut
      () source =
      if source.val.length = 8 then .ok (nonzeroChunk source, ()) else .fail .panic := by
  unfold aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool.call_mut
  by_cases width : source.val.length = 8
  · simp only [if_pos width]
    let a : WordBytes := Array.from source.val (by simpa using width)
    have decode : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 source =
        .ok (.Ok a) := by simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, width, a]
    rw [decode]
    simp only [core.result.Result.unwrap, bind_ok, lift]
    have hz := word64_zero a
    have hz' : core.num.U64.from_le_bytes a = 0#u64 ↔ source.val = List.replicate 8 0#u8 := by
      simpa only [a, Array.from_val] using hz
    change Result.ok ((core.num.U64.from_le_bytes a != 0#u64), ()) = Result.ok (nonzeroChunk source, ())
    simp only [bne, Bool.beq_eq_decide_eq, hz', nonzeroChunk, decide_not]
  · simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, width,
      core.result.Result.unwrap, nonzeroChunk]

#print axioms word64_zero
#print axioms verdict_closure
end AspisRefine.Merkle
end
