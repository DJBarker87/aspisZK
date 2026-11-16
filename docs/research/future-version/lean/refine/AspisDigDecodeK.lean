import AspisDigValidatedValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

 theorem low_sequence_window (b : Bytes) (n off count : Nat)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n b = some xs) (h : off+count ≤ n) :
    SelectedFieldSequenceCodec.decodeLow count (slice b (32*off) (32*count)) =
      some (fun j => xs ⟨off+j.val,by have := j.isLt; omega⟩) := by
  obtain ⟨hl,hc⟩ := (SelectedFieldSequenceCodec.decodeLow_eq_some_iff _ xs).mp hx
  apply (SelectedFieldSequenceCodec.decodeLow_eq_some_iff _ _).mpr
  refine ⟨?_,?_⟩
  · simpa only [Nat.mul_comm] using AspisOneTx.slice_length b (32*off) (32*count) (by omega)
  · intro j
    change SemanticCoefficientCodec.decodeLow
      (slice (slice b (32*off) (32*count)) (32*j.val) 32) = _
    rw [Parser.slice_slice _ _ _ _ _ (by have := j.isLt; omega)]
    simpa only [slice,Nat.mul_add] using hc ⟨off+j.val,by have := j.isLt; omega⟩

 theorem checked_mul_small (x y : Usize) (h : x.val*y.val ≤ 65535) :
    Usize.checked_mul x y = some (Usize.ofNat (x.val*y.val) (by scalar_tac)) := by
  have hs := Usize.checked_mul_bv_spec x y
  cases he : Usize.checked_mul x y with
  | none => rw [he] at hs; scalar_tac
  | some z =>
    rw [he] at hs
    congr 1
    apply UScalar.val_eq_imp
    simpa using hs.2.1

 theorem checked_add_small (x y : Usize) (h : x.val+y.val ≤ 65535) :
    Usize.checked_add x y = some (Usize.ofNat (x.val+y.val) (by scalar_tac)) := by
  have hs := Usize.checked_add_bv_spec x y
  cases he : Usize.checked_add x y with
  | none => rw [he] at hs; scalar_tac
  | some z =>
    rw [he] at hs
    congr 1
    apply UScalar.val_eq_imp
    simpa using hs.2.1

 theorem decode_k_low (self : r1_wire.ValidatedRecord) (n : Nat) (hn : n ≤ 116)
    (hlen : self.framed.val.length = 5+32*n)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n
      (codecModelBytes (nativeSlice self.framed 5 (32*n))) = some xs)
    (off : Usize) (hoff : off.val+29 ≤ n)
    (out : Array aspis_core.field.QM31 29#usize)
    (h : r1_wire.ValidatedRecord.decode_k 29#usize self off = .ok (.Ok out)) :
    ∀ j : Fin 29, CanonQM31 (Relation.arrayAt out j) ∧
      algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt out j)) = (xs ⟨off.val+j.val,by have := j.isLt; omega⟩).val := by
  let body := nativeSlice self.framed 5 (32*n)
  let selected := nativeSlice body (32*off.val) 928
  have hs : SelectedFieldSequenceCodec.decodeLow 29 (codecModelBytes selected) =
      some (fun j => xs ⟨off.val+j.val,by have := j.isLt; omega⟩) := by
    rw [nativeSlice_bytes]
    exact low_sequence_window _ n off.val 29 xs hx hoff
  obtain ⟨decoded,hd,ed⟩ := validated_values_low 29#usize (by scalar_tac) selected _ hs
  unfold r1_wire.ValidatedRecord.decode_k at h
  split at h
  · have e := Result.ok_injective h; cases e
  · rw [checked_mul_small off 32#usize (by scalar_tac),checked_mul_small 29#usize 32#usize (by scalar_tac)] at h
    simp only [lift,bind_ok] at h
    rw [checked_add_small _ _ (by scalar_tac)] at h
    simp only [lift,bind_ok] at h
    have hb : r1_wire.ValidatedRecord.payload self = .ok body := by
      simp only [r1_wire.ValidatedRecord.payload,core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,UScalar.le_equiv]
      simp only [show (5#usize).val = 5 from rfl,show 5 ≤ self.framed.val.length by omega,ite_true]
      congr 1
      apply Slice.ext
      simp [body,nativeSlice,hlen]
    rw [hb,bind_ok] at h
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) body
        {start := Usize.ofNat (off.val*(32#usize).val) (by scalar_tac),
         «end» := Usize.ofNat ((Usize.ofNat (off.val*(32#usize).val) (by scalar_tac)).val+(Usize.ofNat ((29#usize).val*(32#usize).val) (by scalar_tac)).val) (by scalar_tac)} =
          .ok (some selected) := by
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,
        UScalar.ofNat, UScalar.ofNatCore_val_eq,show (32#usize).val = 32 from rfl,show (29#usize).val = 29 from rfl,
        Slice.length,UScalar.le_equiv]
      have bl : body.val.length = 32*n := by simp [body,nativeSlice,hlen]
      simp only [show off.val*32 ≤ off.val*32+29*32 by omega,
        show off.val*32+29*32 ≤ body.val.length by omega,true_and,ite_true]
      congr 2
      apply Slice.ext
      simp [selected,nativeSlice,List.slice,Nat.mul_comm]
    rw [hget,bind_ok] at h
    change (do let z ← r1_wire.validated_values 29#usize selected; Result.ok (core.result.Result.Ok z : core.result.Result _ r1_wire.Error)) = Result.ok (core.result.Result.Ok out) at h
    rw [hd,bind_ok] at h
    have e : decoded = out := core.result.Result.Ok.inj (Result.ok_injective h)
    subst out
    exact ed

#print axioms low_sequence_window
#print axioms checked_mul_small
#print axioms checked_add_small
#print axioms decode_k_low
end AspisRefine.Messages
end
