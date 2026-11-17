import AspisSemanticSumcheckRound
import AspisSemanticSumcheckDecode
import AspisSemanticMaskModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic AspisV8R15.ExactTowerBase AspisR1

/-- One actual successful semantic round, against the unchanged strict wide
coefficient polynomial. The frame/codec domain is explicit; canonicality of
both running values and the updated challenge is proved internally. -/
theorem semantic_round_wide_equations (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (vr : r1_wire.ValidatedRecord) (xs : SemanticCoefficientCodec.Coefficients)
    (hvr : r1_wire.Prefix.validated_record p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) = .ok (.Ok vr))
    (hlen : vr.framed.val.length = 5+32*28)
    (hxs : SelectedFieldSequenceCodec.decodeLow 28
      (codecModelBytes (Messages.nativeSlice vr.framed 5 (32*28))) = some xs)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round = .ok (.Ok (running',alpha',out))) :
    CanonQM31 running ∧ CanonQM31 running' ∧
    CanonQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩) ∧
    (SemanticCoefficientCodec.polynomial xs).eval 0 +
        (SemanticCoefficientCodec.polynomial xs).eval 1 = maskEmbed (absQM31 running) ∧
    (SemanticCoefficientCodec.polynomial xs).eval
      (maskEmbed (absQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩))) =
        maskEmbed (absQM31 running') := by
  obtain ⟨vr',a,q,hvr',ha,hboundary,cq,hu,hvalue⟩ :=
    semantic_round_arithmetic_source H p t out alpha alpha' running running' round h
  have er : vr'=vr := core.result.Result.Ok.inj (Result.ok_injective (hvr'.symm.trans hvr))
  subst vr'
  have decoded := Messages.decode_k_low28 vr 28 (by omega) hlen xs hxs 0#usize (by scalar_tac) a ha
  have ca : ∀ j, CanonQM31 (arrayAt a j) := fun j => (decoded j).1
  have em := semanticPolynomial_map a xs (fun j => by
    have d := (decoded j).2
    have ei : (⟨(0#usize).val+j.val,by have := j.isLt; scalar_tac⟩ : Fin 28) = j := by
      apply Fin.ext
      scalar_tac
    rw [ei] at d
    exact d)
  obtain ⟨updated,he,ee⟩ := state_array_update alpha round q (by scalar_tac)
  have eu : updated=alpha' := Result.ok_injective (he.symm.trans hu)
  subst updated
  have eq : arrayAt alpha' ⟨round.val,by scalar_tac⟩ = q := by rw [ee]; simp
  have ct : CanonQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩) := by rw [eq]; exact cq
  obtain ⟨b,hb,cb,eb⟩ := semantic_boundary_polynomial a
  have ebr : b=running := Result.ok_injective (hb.symm.trans hboundary)
  subst b
  obtain ⟨v,hv,cv,ev⟩ := semantic_value_polynomial a alpha' round hr ca ct
  have evr : v=running' := Result.ok_injective (hv.symm.trans hvalue)
  subst v
  refine ⟨cb,cv,ct,?_,?_⟩
  · rw [eb,map_add,← em]
    simp only [Polynomial.eval_map]
    rw [← map_zero maskEmbed,← map_one maskEmbed,Polynomial.eval₂_at_apply,Polynomial.eval₂_at_apply]
  · rw [← em,Polynomial.eval_map,Polynomial.eval₂_at_apply,ev]

#print axioms semantic_round_wide_equations
end AspisRefine.SemanticTranscript
end
