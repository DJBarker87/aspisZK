import AspisDigSemanticSampleValues
import AspisSemanticSumcheckPolynomial
import AspisParserFieldValidation

/-! Successful-source sample and array-update projection for a semantic round.
The emitted arithmetic and boundary checks stay in the success antecedent. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Successful source-round cut retains the decoded coefficients, the checked
native boundary, and the actual evaluation at the updated challenge array. -/
theorem semantic_round_arithmetic_source (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round =
      .ok (.Ok (running',alpha',out))) :
    ∃ vr a q,
      r1_wire.Prefix.validated_record p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) = .ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 28#usize vr 0#usize = .ok (.Ok a) ∧
      r1_semantic.semantic_boundary a = .ok running ∧
      CanonQM31 q ∧
      Array.update alpha round q = .ok alpha' ∧
      r1_semantic.semantic_value a alpha' round = .ok running'  := by
  classical
  unfold r1_semantic.semantic_round at h
  simp only [lift,bind_tc_eq,bind_ok] at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    obtain ⟨r1,hdecode,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
      obtain ⟨boundary,hboundary,h⟩ := Relation.bind_ok_inv _ _ _ h
      obtain ⟨b,hne,h⟩ := Relation.bind_ok_inv _ _ _ h
      rw [Parser.qm31_ne_result] at hne
      have eb := Result.ok_injective hne
      subst b
      split at h
      · have he := Result.ok_injective h
        cases he
      · obtain ⟨⟨r2,t1⟩,hs,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r2 with
        | Err e =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
        | Ok q =>
          simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
          obtain ⟨a1,ha,h⟩ := Relation.bind_ok_inv _ _ _ h
          obtain ⟨value,hvalue,h⟩ := Relation.bind_ok_inv _ _ _ h
          have he := Result.ok_injective h
          have eq : (value,a1,t1)=(running',alpha',out) := core.result.Result.Ok.inj he
          cases eq
          have neq : ¬ boundary ≠ running := by simpa only [Bool.not_eq_true,decide_eq_false_iff_not] using ‹¬ decide (boundary ≠ running) = true›
          have equal : boundary=running := Classical.not_not.mp neq
          obtain ⟨hc,_⟩ := semantic_success_value H t out vr q hs
          exact ⟨vr,val,q,hr,hdecode,by simpa only [equal] using hboundary,hc,ha,hvalue⟩

#print axioms semantic_round_arithmetic_source
end AspisRefine.SemanticTranscript
end
