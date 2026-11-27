import AspisSemanticSumcheckRecord
import AspisSemanticSumcheckEquations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 theorem decode_k_low1 (self : r1_wire.ValidatedRecord) (n : Nat) (hn : n ≤ 116)
    (hlen : self.framed.val.length = 5+32*n)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n
      (codecModelBytes (nativeSlice self.framed 5 (32*n))) = some xs)
    (off : Usize) (hoff : off.val+1 ≤ n)
    (out : Array aspis_core.field.QM31 1#usize)
    (h : r1_wire.ValidatedRecord.decode_k 1#usize self off = .ok (.Ok out)) :
    ∀ j : Fin 1, CanonQM31 (Relation.arrayAt out j) ∧
      algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 (Relation.arrayAt out j)) = (xs ⟨off.val+j.val,by have := j.isLt; omega⟩).val := by
  let body := nativeSlice self.framed 5 (32*n)
  let selected := nativeSlice body (32*off.val) 32
  have hs : SelectedFieldSequenceCodec.decodeLow 1 (codecModelBytes selected) =
      some (fun j => xs ⟨off.val+j.val,by have := j.isLt; omega⟩) := by
    rw [nativeSlice_bytes]
    exact low_sequence_window _ n off.val 1 xs hx hoff
  obtain ⟨decoded,hd,ed⟩ := validated_values_low 1#usize (by scalar_tac) selected _ hs
  unfold r1_wire.ValidatedRecord.decode_k at h
  split at h
  · have e := Result.ok_injective h; cases e
  · rw [checked_mul_small off 32#usize (by scalar_tac),checked_mul_small 1#usize 32#usize (by scalar_tac)] at h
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
         «end» := Usize.ofNat ((Usize.ofNat (off.val*(32#usize).val) (by scalar_tac)).val+(Usize.ofNat ((1#usize).val*(32#usize).val) (by scalar_tac)).val) (by scalar_tac)} =
          .ok (some selected) := by
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,
        UScalar.ofNat, UScalar.ofNatCore_val_eq,show (32#usize).val = 32 from rfl,show (1#usize).val = 1 from rfl,
        Slice.length,UScalar.le_equiv]
      have bl : body.val.length = 32*n := by simp [body,nativeSlice,hlen]
      simp only [show off.val*32 ≤ off.val*32+1*32 by omega,
        show off.val*32+1*32 ≤ body.val.length by omega,true_and,ite_true]
      congr 2
      apply Slice.ext
      simp [selected,nativeSlice,List.slice,Nat.mul_comm]
    rw [hget,bind_ok] at h
    change (do let z ← r1_wire.validated_values 1#usize selected; Result.ok (core.result.Result.Ok z : core.result.Result _ r1_wire.Error)) = Result.ok (core.result.Result.Ok out) at h
    rw [hd,bind_ok] at h
    have e : decoded = out := core.result.Result.Ok.inj (Result.ok_injective h)
    subst out
    exact ed


 theorem semantic_maskSum_low_sequence (s : Slice U8) (x : SemanticCoefficientCodec.LowWide)
    (h : SemanticRecordCodec.decode 14 (codecModelBytes s)=
      some ⟨.maskSum x,by simp [SemanticRecordCodec.validRow]⟩) :
    s.val.length=5+32 ∧
      SelectedFieldSequenceCodec.decodeLow 1 (codecModelBytes (nativeSlice s 5 32))=
        some (fun _ : Fin 1 => x) := by
  have hb := (SemanticRecordCodec.encode_of_decode 14 _ _ h).symm
  change codecModelBytes s=RecordFrameCodec.frame 3 (SemanticCoefficientCodec.encodeLow x) at hb
  have hl := congrArg List.length hb
  refine ⟨?_,?_⟩
  · simpa only [codecModelBytes,List.length_map,RecordFrameCodec.frame,RecordFrameCodec.header,
      List.length_append,List.length_cons,List.length_nil,PublicInitFrame.lengthBytes_length,
      SemanticCoefficientCodec.encodeLow_length] using hl
  · rw [nativeSlice_bytes,hb]
    have hs : slice (RecordFrameCodec.frame 3 (SemanticCoefficientCodec.encodeLow x)) 5 32=
        SemanticCoefficientCodec.encodeLow x := by
      simp [RecordFrameCodec.frame,RecordFrameCodec.header,slice,PublicInitFrame.lengthBytes_length,
        SemanticCoefficientCodec.encodeLow_length]
    have he : SelectedFieldSequenceCodec.encodeLow (fun _ : Fin 1 => x)=SemanticCoefficientCodec.encodeLow x := by
      simp [SelectedFieldSequenceCodec.encodeLow,FixedWidthDecoder.encode,List.ofFn_succ,List.ofFn_zero]
    rw [hs,← he]
    exact SelectedFieldSequenceCodec.decodeLow_encode _

/-- Exact row-14 native claim abstraction, from the reached source decode and
the unchanged strict mask-sum reader. -/
theorem semantic_initial_claim_values (p : r1_wire.Prefix) (vr : r1_wire.ValidatedRecord)
    (a : Array aspis_core.field.QM31 1#usize) (claim : aspis_core.field.QM31)
    (x : SemanticCoefficientCodec.LowWide)
    (hvr : r1_wire.Prefix.validated_record p 14#u8=.ok (.Ok vr))
    (hd : r1_wire.ValidatedRecord.decode_k 1#usize vr 0#usize=.ok (.Ok a))
    (hi : Array.index_usize a 0#usize=.ok claim)
    (hread : SemanticRecordCodec.decode 14 (codecModelBytes (SemanticTranscript.recordAt p 14#u8))=
      some ⟨.maskSum x,by simp [SemanticRecordCodec.validRow]⟩) :
    CanonQM31 claim ∧ Semantic.maskEmbed (absQM31 claim)=x.val := by
  have evr := SemanticTranscript.validated_record_success p 14#u8 vr hvr
  rw [evr] at hd
  obtain ⟨hl,hx⟩ := semantic_maskSum_low_sequence _ x hread
  have decoded := decode_k_low1 ⟨14#u8,SemanticTranscript.recordAt p 14#u8⟩ 1 (by omega)
    hl (fun _ => x) hx 0#usize (by scalar_tac) a hd
  have ha : Relation.arrayAt a ⟨0,by scalar_tac⟩=claim := by
    have hidx := Semantic.array_index_at a 0#usize (by scalar_tac)
    exact Result.ok_injective (hidx.symm.trans hi)
  have value := decoded ⟨0,by scalar_tac⟩
  rw [ha] at value
  exact value

#print axioms decode_k_low1
#print axioms semantic_maskSum_low_sequence
#print axioms semantic_initial_claim_values
end AspisRefine.Messages
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic

/-- All source sumcheck equations now use the strict model initial claim.
The remaining terminal join is precisely the masked terminal at matching Y. -/
theorem semantic_rounds_model_equations (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize)
    (claim : SemanticCoefficientCodec.LowWide) (xs : Fin 10 → SemanticCoefficientCodec.Coefficients)
    (hc : SemanticRecordCodec.decode 14 (codecModelBytes (recordAt p 14#u8))=
      some ⟨.maskSum claim,by simp [SemanticRecordCodec.validRow]⟩)
    (hread : ∀ j : Fin 10, SemanticRecordCodec.decode ⟨15+j.val,by have := j.isLt; omega⟩
      (codecModelBytes (recordAt p (byteRow (15+j.val))))=
      some ⟨.polynomial (xs j),by simp only [SemanticRecordCodec.validRow]; omega⟩)
    (h : r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,out))) :
    CanonQM31 running ∧ (∀ j, CanonQM31 (arrayAt alpha j)) ∧
      R3SemanticEquationCore.Equations claim.val (maskEmbed (absQM31 running))
        (fun j => maskEmbed (absQM31 (arrayAt alpha j)))
        (fun j => SemanticCoefficientCodec.polynomial (xs j)) := by
  obtain ⟨vr,init,native,hvr,hd,hi,_,cr,ca,eqs⟩ :=
    semantic_rounds_strict_equations H p t out running alpha xs hread h
  have ec := (Messages.semantic_initial_claim_values p vr init native claim hvr hd hi hc).2
  rw [ec] at eqs
  exact ⟨cr,ca,eqs⟩

#print axioms semantic_rounds_model_equations
end AspisRefine.SemanticTranscript

end
