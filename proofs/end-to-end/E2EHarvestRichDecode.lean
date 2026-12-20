import AspisSemanticSumcheckInitial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

theorem decode_k_returns (N : Usize) (self : r1_wire.ValidatedRecord) (n : Nat) (hn : n ≤ 116)
    (hlen : self.framed.val.length = 5+32*n)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n
      (codecModelBytes (nativeSlice self.framed 5 (32*n))) = some xs)
    (off : Usize) (hoff : off.val+N.val ≤ n)
    (row : 14 ≤ self.row.val) :
    ∃ out, r1_wire.ValidatedRecord.decode_k N self off = .ok (.Ok out) ∧
      ∀ j, CanonQM31 (Relation.arrayAt out j) := by
  let body := nativeSlice self.framed 5 (32*n)
  let selected := nativeSlice body (32*off.val) (32*N.val)
  have hs : SelectedFieldSequenceCodec.decodeLow N.val (codecModelBytes selected) =
      some (fun j => xs ⟨off.val+j.val,by have := j.isLt; omega⟩) := by
    rw [nativeSlice_bytes]
    exact low_sequence_window _ n off.val N.val xs hx hoff
  obtain ⟨decoded,hd,ed⟩ := validated_values_low N (by scalar_tac) selected _ hs
  refine ⟨decoded,?_,fun j => (ed j).1⟩
  unfold r1_wire.ValidatedRecord.decode_k
  split
  · rename_i impossible
    scalar_tac
  · rw [checked_mul_small off 32#usize (by scalar_tac),checked_mul_small N 32#usize (by scalar_tac)]
    simp only [lift,bind_ok]
    rw [checked_add_small _ _ (by scalar_tac)]
    simp only [lift,bind_ok]
    have hb : r1_wire.ValidatedRecord.payload self = .ok body := by
      simp only [r1_wire.ValidatedRecord.payload,core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,UScalar.le_equiv]
      simp only [show (5#usize).val = 5 from rfl,show 5 ≤ self.framed.val.length by omega,ite_true]
      congr 1
      apply Slice.ext
      simp [body,nativeSlice,hlen]
    rw [hb,bind_ok]
    have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) body
        {start := Usize.ofNat (off.val*(32#usize).val) (by scalar_tac),
         «end» := Usize.ofNat ((Usize.ofNat (off.val*(32#usize).val) (by scalar_tac)).val+(Usize.ofNat ((N).val*(32#usize).val) (by scalar_tac)).val) (by scalar_tac)} =
          .ok (some selected) := by
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,
        UScalar.ofNat, UScalar.ofNatCore_val_eq,show (32#usize).val = 32 from rfl,
        Slice.length,UScalar.le_equiv]
      have bl : body.val.length = 32*n := by simp [body,nativeSlice,hlen]
      simp only [show off.val*32 ≤ off.val*32+N.val*32 by omega,
        show off.val*32+N.val*32 ≤ body.val.length by omega,true_and,ite_true]
      congr 2
      apply Slice.ext
      simp [selected,nativeSlice,List.slice,Nat.mul_comm]
    rw [hget,bind_ok]
    change (do let z ← r1_wire.validated_values N selected; Result.ok (core.result.Result.Ok z : core.result.Result _ r1_wire.Error)) = Result.ok (core.result.Result.Ok decoded)
    rw [hd,bind_ok]


#print axioms decode_k_returns
end AspisRefine.Messages
