import AspisDigDecodeK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 theorem decode_k_low28 (self : r1_wire.ValidatedRecord) (n : Nat) (hn : n ≤ 116)
    (hlen : self.framed.val.length = 5+32*n)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n
      (codecModelBytes (nativeSlice self.framed 5 (32*n))) = some xs)
    (off : Usize) (hoff : off.val+28 ≤ n)
    (out : Array aspis_core.field.QM31 28#usize)
    (h : r1_wire.ValidatedRecord.decode_k 28#usize self off = .ok (.Ok out)) :
    ∀ j : Fin 28, CanonQM31 (Relation.arrayAt out j) ∧
      algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt out j)) = (xs ⟨off.val+j.val,by have := j.isLt; omega⟩).val := by
  let body := nativeSlice self.framed 5 (32*n)
  let selected := nativeSlice body (32*off.val) 896
  have hs : SelectedFieldSequenceCodec.decodeLow 28 (codecModelBytes selected) =
      some (fun j => xs ⟨off.val+j.val,by have := j.isLt; omega⟩) := by
    rw [nativeSlice_bytes]
    exact low_sequence_window _ n off.val 28 xs hx hoff
  obtain ⟨decoded,hd,ed⟩ := validated_values_low 28#usize (by scalar_tac) selected _ hs
  unfold r1_wire.ValidatedRecord.decode_k at h
  split at h
  · have e := Result.ok_injective h; cases e
  · rw [checked_mul_small off 32#usize (by scalar_tac),checked_mul_small 28#usize 32#usize (by scalar_tac)] at h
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
         «end» := Usize.ofNat ((Usize.ofNat (off.val*(32#usize).val) (by scalar_tac)).val+(Usize.ofNat ((28#usize).val*(32#usize).val) (by scalar_tac)).val) (by scalar_tac)} =
          .ok (some selected) := by
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,
        UScalar.ofNat, UScalar.ofNatCore_val_eq,show (32#usize).val = 32 from rfl,show (28#usize).val = 28 from rfl,
        Slice.length,UScalar.le_equiv]
      have bl : body.val.length = 32*n := by simp [body,nativeSlice,hlen]
      simp only [show off.val*32 ≤ off.val*32+28*32 by omega,
        show off.val*32+28*32 ≤ body.val.length by omega,true_and,ite_true]
      congr 2
      apply Slice.ext
      simp [selected,nativeSlice,List.slice,Nat.mul_comm]
    rw [hget,bind_ok] at h
    change (do let z ← r1_wire.validated_values 28#usize selected; Result.ok (core.result.Result.Ok z : core.result.Result _ r1_wire.Error)) = Result.ok (core.result.Result.Ok out) at h
    rw [hd,bind_ok] at h
    have e : decoded = out := core.result.Result.Ok.inj (Result.ok_injective h)
    subst out
    exact ed

#print axioms decode_k_low28
end AspisRefine.Messages
end
