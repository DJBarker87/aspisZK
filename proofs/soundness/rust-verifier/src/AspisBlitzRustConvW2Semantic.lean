import AspisSemanticSumcheckRound
import AspisRelationEquality

/-! Constructive semantic-row converse. This file separates byte-reader
admission from arithmetic and sampling; it never assumes semantic_round success. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW2
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Semantic AspisRefine.SemanticTranscript
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Total semantic sampling on an admitted, ordered row, with exact state and value. -/
theorem semantic_sample_converse (H : Oracle) (t : T) (vr : r1_wire.ValidatedRecord)
    (valid : vr.row.val < 25) (ordered : vr.row = t.next_row) :
    ∃ q, r1_wire.SemanticTranscript.semantic_validated (dig H) t vr =
      .ok (.Ok q, next H t vr.row vr.framed) ∧ CanonQM31 q ∧
      absQM31 q = R0P.SemSource.qm31Sample
        (step H (H (AspisR1.RawTranscriptFrameBytes.absorb
          (FinalRows.stateOfBytes t.state) vr.row.val (codecModelBytes vr.framed)))).1 := by
  have hb := sample_block_behavior_of_state H (FinalRows.stateOfBytes t.state)
    t (bytes_stateOfBytes t.state).symm vr.row vr.framed
  simp only [ite_eq_left ordered] at hb
  obtain ⟨q,hq,cq,eq⟩ := SamplerValues.qm31_sample_refines
    (step H (H (AspisR1.RawTranscriptFrameBytes.absorb
      (FinalRows.stateOfBytes t.state) vr.row.val (codecModelBytes vr.framed)))).1
  refine ⟨q,?_,cq,eq⟩
  unfold r1_wire.SemanticTranscript.semantic_validated
  simp only [r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,
    bind_tc_eq,bind_ok]
  split
  · rename_i bad
    have : False := by scalar_tac
    exact this.elim
  · rw [hb.1]
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok]
    change (do let v ← sampler.qm31_sample (bytesOf _); Result.ok ((core.result.Result.Ok v : core.result.Result _ r1_wire.Error), next H t vr.row vr.framed)) = _
    have bytes_eq : codecModelBytes vr.framed = vr.framed.val.map AspisRefine.byteOf := rfl
    rw [bytes_eq] at hq
    simp only [hq,bind_tc_eq,bind_ok]

/-- The model boundary equation constructs a native round on its byte-reader
and row-order domain. Canonicality, the updated coordinate, value and state
are conclusions; neither round success nor the source comparison is assumed. -/
theorem semantic_round_converse (H : Oracle) (p : r1_wire.Prefix) (t : T)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (running : aspis_core.field.QM31) (cr : CanonQM31 running)
    (round : Usize) (hr : round.val < 10)
    (vr : r1_wire.ValidatedRecord) (a : Array aspis_core.field.QM31 28#usize)
    (hvr : r1_wire.Prefix.validated_record p
      (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) = .ok (.Ok vr))
    (ha : r1_wire.ValidatedRecord.decode_k 28#usize vr 0#usize = .ok (.Ok a))
    (ca : ∀ j, CanonQM31 (arrayAt a j))
    (valid : vr.row.val < 25) (ordered : vr.row = t.next_row)
    (boundary : (semanticPolynomial a).eval 0 + (semanticPolynomial a).eval 1 = absQM31 running) :
    ∃ running' alpha' q,
      r1_semantic.semantic_round (dig H) p t alpha running round =
        .ok (.Ok (running',alpha',next H t vr.row vr.framed)) ∧
      CanonQM31 running' ∧ CanonQM31 q ∧
      Array.update alpha round q = .ok alpha' ∧
      arrayAt alpha' ⟨round.val,by scalar_tac⟩ = q ∧
      absQM31 running' = (semanticPolynomial a).eval (absQM31 q) ∧
      absQM31 q = R0P.SemSource.qm31Sample
        (step H (H (AspisR1.RawTranscriptFrameBytes.absorb
          (FinalRows.stateOfBytes t.state) vr.row.val (codecModelBytes vr.framed)))).1 := by
  obtain ⟨b,hb,cb,eb⟩ := semantic_boundary_polynomial a
  have be : b = running := Relation.absQM31_injective_on b running cb cr (eb.trans boundary)
  subst b
  obtain ⟨q,hq,cq,eq⟩ := semantic_sample_converse H t vr valid ordered
  obtain ⟨alpha',hu,eu⟩ := state_array_update alpha round q (by scalar_tac)
  have eat : arrayAt alpha' ⟨round.val,by scalar_tac⟩ = q := by rw [eu]; simp
  obtain ⟨v,hv,cv,ev⟩ := semantic_value_polynomial a alpha' round hr ca (by rw [eat]; exact cq)
  refine ⟨v,alpha',q,?_,cv,cq,hu,eat,by simpa only [eat] using ev,eq⟩
  unfold r1_semantic.semantic_round
  simp only [lift,bind_tc_eq,bind_ok,hvr,ha,core.result.Result.Insts.CoreOpsTry.branch]
  rw [hb,bind_ok,Parser.qm31_ne_result]
  simp only [ne_eq,not_true_eq_false,decide_false,bind_ok,Bool.false_eq_true,ite_false]
  simp only [hq,uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok,hu,hv]

#check semantic_sample_converse
#print axioms semantic_sample_converse
#check semantic_round_converse
#print axioms semantic_round_converse
end AspisBlitzRustConvW2
